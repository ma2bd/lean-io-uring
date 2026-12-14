import Uring.Core
import Uring.FFI
import Uring.Daemon.WalEngine

/-!
# Reusable Linux `io_uring` WAL Driver (`Uring/Daemon/LinuxWal.lean`)

Layer 4 Linux WAL runtime built on `Uring.Daemon.WalEngine` (`Uring.Core` + `Uring.FFI` only;
zero `Uring.Async`, `Uring.Spec.*`, or application-specific dependencies):
- Opens `LinuxRing` with `IORING_SETUP_SINGLE_ISSUER | IORING_SETUP_DEFER_TASKRUN` (fallback `0`).
- Maintains strict Perceus `RC = 1` ownership of `UringWalState` via `IO.Ref.swap`.
- When supplied a `DirectPadSpec` (4 KiB sector padding callback) on a block filesystem supporting
  `O_DIRECT | O_DSYNC` + `fallocate(2)`, automatically pre-allocates 64 MiB extents and issues a
  single-SQE `IORING_OP_WRITE_FIXED` (eliminating Linux's `io-wq` worker-thread punt).
- Transparently falls back to kernel-linked `WRITE_FIXED (IOSQE_IO_LINK) → FSYNC (FsyncFlags.datasync)`
  on `tmpfs` or filesystems without `O_DIRECT`.
-/

namespace Uring.Daemon.LinuxWal

open Uring Uring.Daemon.WalEngine

/-- Default pinned DMA slot size (64 KiB, 4 slots = 256 KiB registered arena). -/
def defaultSlotSize : UInt32 := 65536

/-- Default number of registered fixed-buffer DMA slots per WAL handle. -/
def defaultSlotCount : UInt32 := 4

/-- Default pre-allocation extent chunk size (`fallocate(2)`): 64 MiB. -/
def defaultPreallocChunkBytes : UInt64 := 64 * 1024 * 1024

/-- Application-supplied 4 KiB sector-alignment padding specification for `O_DIRECT` WAL files.
Given payload length `n`, `padTotal n` returns `0` or the total padding byte length so that
`(n + padTotal n) % blockSize == 0`; `padHeader (padTotal n)` produces the leading skip-frame
header written at offset `n` (any remaining padding bytes are zeroed in-place via `RawRegion.zeroBytes`). -/
structure DirectPadSpec where
  /-- Alignment granularity in bytes (4096 for Linux `O_DIRECT`). -/
  blockSize : Nat := 4096
  /-- Total padding bytes (`0` or `≥ headerSize`) to pad `dataLen` to a multiple of `blockSize`. -/
  padTotal  : Nat → Nat
  /-- Leading header bytes for a padding frame of length `padTotal > 0`. -/
  padHeader : Nat → ByteArray

/-- Open a `LinuxRing` preferring `SINGLE_ISSUER | DEFER_TASKRUN` (Linux ≥ 6.1) with fallback to `0`. -/
def openRingFast (entries : UInt32) : IO LinuxRing := do
  let fastFlags := SetupFlags.singleIssuer ||| SetupFlags.deferTaskrun
  try LinuxRing.openRing entries fastFlags
  catch _ => LinuxRing.openRing entries 0

/-- Probe `O_DIRECT | O_DSYNC` + `fallocate(2)` support on `path` when `initSize` is block-aligned. -/
def tryOpenDirectPair (path : System.FilePath) (initSize : UInt64)
    (blockSize : Nat := 4096) (preallocBytes : UInt64 := defaultPreallocChunkBytes) :
    IO (Option (Int32 × Int32 × UInt64)) := do
  if blockSize == 0 || initSize % blockSize.toUInt64 != 0 then
    return none
  let dsyncFlags := Posix.OpenFlags.rdwr ||| Posix.OpenFlags.creat ||| Posix.OpenFlags.direct ||| Posix.OpenFlags.dsync
  let directFlags := Posix.OpenFlags.rdwr ||| Posix.OpenFlags.creat ||| Posix.OpenFlags.direct
  let dfd? : Option Int32 ←
    try some <$> Posix.openFile path.toString dsyncFlags 0o600
    catch _ => pure none
  let some dfd := dfd? | return none
  let dnfd? : Option Int32 ←
    try some <$> Posix.openFile path.toString directFlags 0o600
    catch _ => pure none
  let some dnfd := dnfd?
    | do
      try Posix.closeFd dfd catch _ => pure ()
      return none
  let allocOk : Bool ←
    try
      Posix.fallocate dfd initSize preallocBytes
      pure true
    catch _ => pure false
  if !allocOk then
    try Posix.closeFd dnfd catch _ => pure ()
    try Posix.closeFd dfd catch _ => pure ()
    return none
  return some (dfd, dnfd, initSize + preallocBytes)

/-- Reusable Linux `io_uring` WAL handle. -/
structure LinuxWalHandle where
  private mk ::
  private ring            : LinuxRing
  private raw             : RawRegion
  private stateRef        : IO.Ref UringWalState
  private offsetRef       : IO.Ref UInt64
  private allocEndRef     : IO.Ref UInt64
  private fd              : Int32
  private directDsyncFd?  : Option Int32
  private directNoSyncFd? : Option Int32
  private directPad?      : Option DirectPadSpec
  private preallocBytes   : UInt64
  private slotSize        : UInt32

private def cleanupPartial (ring : LinuxRing) (raw : RawRegion)
    (fd? dfd? dnfd? : Option Int32) : IO Unit := do
  if let some d := dnfd? then try Posix.closeFd d catch _ => pure ()
  if let some d := dfd? then try Posix.closeFd d catch _ => pure ()
  if let some fd := fd? then try Posix.closeFd fd catch _ => pure ()
  try ring.unregisterBuffers catch _ => pure ()
  ring.close
  RawRegion.free raw

private def finishOpen (path : System.FilePath) (ring : LinuxRing) (raw : RawRegion)
    (slotCount slotSize : UInt32) (directPad? : Option DirectPadSpec)
    (preallocBytes : UInt64) : IO LinuxWalHandle := do
  let openFlags := Posix.OpenFlags.rdwr ||| Posix.OpenFlags.creat
  let fd ← try Posix.openFile path.toString openFlags 0o600 catch e =>
    cleanupPartial ring raw none none none; throw e
  let mut directDsyncFd? : Option Int32 := none
  let mut directNoSyncFd? : Option Int32 := none
  try
    let initSize ← Posix.fileSize fd
    let mut allocEnd := initSize
    if let some pad := directPad? then
      if let some (d, dn, endSz) ← tryOpenDirectPair path initSize pad.blockSize preallocBytes then
        directDsyncFd? := some d
        directNoSyncFd? := some dn
        allocEnd := endSz
    let initState ← LinuxM.exec ring (UringWalState.init slotCount.toNat slotSize true)
    return {
      ring, raw,
      stateRef := ← IO.mkRef initState,
      offsetRef := ← IO.mkRef initSize,
      allocEndRef := ← IO.mkRef allocEnd,
      fd, directDsyncFd?, directNoSyncFd?, directPad?, preallocBytes, slotSize
    }
  catch e =>
    cleanupPartial ring raw (some fd) directDsyncFd? directNoSyncFd?
    throw e

/-- Strictly open a `LinuxWalHandle` for `path`, throwing an `IO.Error` if `io_uring` is unavailable. -/
def openStrict (path : System.FilePath) (directPad? : Option DirectPadSpec := none)
    (slotSize : UInt32 := defaultSlotSize) (slotCount : UInt32 := defaultSlotCount)
    (preallocBytes : UInt64 := defaultPreallocChunkBytes) : IO LinuxWalHandle := do
  let ring ← openRingFast 64
  let raw ← try RawRegion.alloc slotCount slotSize catch e =>
    ring.close; throw e
  try ring.registerBuffers raw catch e =>
    RawRegion.free raw; ring.close; throw e
  finishOpen path ring raw slotCount slotSize directPad? preallocBytes

/-- Best-effort open returning `none` if `io_uring` or `IORING_REGISTER_BUFFERS` is unavailable
(while still propagating genuine filesystem errors on `path`). -/
def tryOpen (path : System.FilePath) (directPad? : Option DirectPadSpec := none)
    (slotSize : UInt32 := defaultSlotSize) (slotCount : UInt32 := defaultSlotCount)
    (preallocBytes : UInt64 := defaultPreallocChunkBytes) : IO (Option LinuxWalHandle) := do
  let ring? : Option LinuxRing ← try some <$> openRingFast 64 catch _ => pure none
  let some ring := ring? | return none
  let raw? : Option RawRegion ← try some <$> RawRegion.alloc slotCount slotSize catch _ => pure none
  let some raw := raw? | do ring.close; return none
  let regOk : Bool ← try ring.registerBuffers raw; pure true catch _ => pure false
  if !regOk then
    RawRegion.free raw; ring.close; return none
  let h ← finishOpen path ring raw slotCount slotSize directPad? preallocBytes
  return some h

private def copyChunksIntoSlot (raw : RawRegion) (slotIdx : UInt32) (chunks : Array ByteArray)
    (idx off : Nat) : IO Unit := do
  if h : idx < chunks.size then
    let c := chunks[idx]
    if c.size > 0 then
      RawRegion.writeBytes raw slotIdx off.toUInt32 c
    copyChunksIntoSlot raw slotIdx chunks (idx + 1) (off + c.size)
termination_by chunks.size - idx

namespace LinuxWalHandle

/-- Whether this handle is currently running on the pre-allocated `O_DIRECT | O_DSYNC` fast path. -/
def isDirectMode (u : LinuxWalHandle) : Bool := u.directDsyncFd?.isSome

/-- Linearly check out `UringWalState` via `IO.Ref.swap` (`RC = 1`), run `f`, and always restore
the returned `UringWalState` before propagating any error (never leaving `emptyDummy`). -/
@[inline] private def withState {α : Type} (u : LinuxWalHandle)
    (f : UringWalState → IO (Except IO.Error α × UringWalState)) : IO α := do
  let st ← u.stateRef.swap UringWalState.emptyDummy
  let (res, st') ← f st
  u.stateRef.set st'
  match res with
  | .ok a => return a
  | .error e => throw e

private def ensurePrealloc (u : LinuxWalHandle) (dfd : Int32) (writeOff needLen : UInt64) : IO Unit := do
  let allocEnd ← u.allocEndRef.get
  if writeOff + needLen > allocEnd then
    let extendStart := max allocEnd writeOff
    Posix.fallocate dfd extendStart u.preallocBytes
    u.allocEndRef.set (extendStart + u.preallocBytes)

/-- Standalone full `IORING_OP_FSYNC` (`flags = 0`, data + metadata). -/
def fsyncAll (u : LinuxWalHandle) : IO Unit := do
  u.withState fun st => do
    let (res, st') ← LinuxM.exec u.ring (st.submitAndReapFsyncAllState u.fd)
    match res with
    | .ok () => return (.ok (), st')
    | .error e => return (.error (IO.userError e), st')

/-- Resynchronize tracked offset from `fstat(2)` after an external oversized fallback write. -/
def resyncOffset (u : LinuxWalHandle) : IO Unit := do
  let newSz ← Posix.fileSize u.fd
  u.offsetRef.set newSz

/-- Write `chunks` to the WAL (`≤ slotSize`). Uses pre-allocated `O_DIRECT | O_DSYNC` single-SQE
`WRITE_FIXED` when enabled and aligned, or linked `WRITE_FIXED → FSYNC (FsyncFlags.datasync)`
otherwise. Returns `.error "oversized"` only if `total > slotSize` and no `oversizedFallback`
is provided (if provided, invokes `oversizedFallback chunks sync` and resynchronizes offset). -/
def writeChunks (u : LinuxWalHandle) (chunks : Array ByteArray) (sync : Bool)
    (oversizedFallback? : Option (Array ByteArray → Bool → IO Unit) := none) : IO Nat := do
  let total : Nat := chunks.foldl (fun acc c => acc + c.size) 0
  if total == 0 then
    if sync then u.fsyncAll
    return 0

  let writeOff ← u.offsetRef.get
  -- Fast path: pre-allocated O_DIRECT | O_DSYNC single-SQE WRITE_FIXED
  match u.directPad?, u.directDsyncFd?, u.directNoSyncFd? with
  | some pad, some dfd, some dnfd =>
    let padTotal := pad.padTotal total
    let alignedTotal := total + padTotal
    if pad.blockSize > 0 && writeOff % pad.blockSize.toUInt64 == 0 && alignedTotal ≤ u.slotSize.toNat then
      let targetFd := if sync then dfd else dnfd
      u.ensurePrealloc targetFd writeOff alignedTotal.toUInt64
      let written ← u.withState fun st0 => do
        match st0.allocSlot with
        | .error e => return (.error (IO.userError e), st0)
        | .ok (slot, st1) =>
          let copyRes : Except IO.Error Unit ←
            try
              copyChunksIntoSlot u.raw slot.index chunks 0 0
              if padTotal > 0 then
                let hdr := pad.padHeader padTotal
                if hdr.size > 0 then
                  RawRegion.writeBytes u.raw slot.index total.toUInt32 hdr
                if padTotal > hdr.size then
                  RawRegion.zeroBytes u.raw slot.index (total + hdr.size).toUInt32 (padTotal - hdr.size).toUInt32
              pure (.ok ())
            catch e => pure (.error e)
          match copyRes with
          | .error e =>
            let stRel := match st1.releaseSlot slot with | .ok s => s | .error _ => st1
            return (.error e, stRel)
          | .ok () =>
            let slotAddr ← RawRegion.slotAddr u.raw slot.index
            match ← LinuxM.exec u.ring (st1.submitLinkedWrite targetFd slot slotAddr alignedTotal.toUInt32 writeOff false) with
            | .error e =>
              let stRel := match st1.releaseSlot slot with | .ok s => s | .error _ => st1
              return (.error (IO.userError e), stRel)
            | .ok (pending, st2) =>
              let (reapRes, st3) ← LinuxM.exec u.ring (st2.reapLinkedCommitState pending)
              match reapRes with
              | .error e => return (.error (IO.userError e), st3)
              | .ok w => return (.ok w, st3)
      u.offsetRef.set (writeOff + written.toUInt64)
      return total
  | _, _, _ => pure ()

  if total > u.slotSize.toNat then
    match oversizedFallback? with
    | some fb =>
      fb chunks sync
      u.resyncOffset
      return total
    | none =>
      throw (IO.userError s!"Uring.Daemon.LinuxWal: frame size {total} exceeds slotSize {u.slotSize}")

  -- Buffered linked WRITE_FIXED (IOSQE_IO_LINK) -> FSYNC (FsyncFlags.datasync) path
  let written ← u.withState fun st0 => do
    match st0.allocSlot with
    | .error e => return (.error (IO.userError e), st0)
    | .ok (slot, st1) =>
      let copyRes : Except IO.Error Unit ←
        try
          copyChunksIntoSlot u.raw slot.index chunks 0 0
          pure (.ok ())
        catch e => pure (.error e)
      match copyRes with
      | .error e =>
        let stRel := match st1.releaseSlot slot with | .ok s => s | .error _ => st1
        return (.error e, stRel)
      | .ok () =>
        let slotAddr ← RawRegion.slotAddr u.raw slot.index
        match ← LinuxM.exec u.ring (st1.submitLinkedWrite u.fd slot slotAddr total.toUInt32 writeOff sync) with
        | .error e =>
          let stRel := match st1.releaseSlot slot with | .ok s => s | .error _ => st1
          return (.error (IO.userError e), stRel)
        | .ok (pending, st2) =>
          let (reapRes, st3) ← LinuxM.exec u.ring (st2.reapLinkedCommitState pending)
          match reapRes with
          | .error e => return (.error (IO.userError e), st3)
          | .ok w => return (.ok w, st3)
  u.offsetRef.set (writeOff + written.toUInt64)
  return written.toNat

/-- Write a single contiguous WAL frame byte array via `writeChunks`. -/
def writeBytes (u : LinuxWalHandle) (frame : ByteArray) (sync : Bool)
    (oversizedFallback? : Option (Array ByteArray → Bool → IO Unit) := none) : IO Nat :=
  u.writeChunks #[frame] sync oversizedFallback?

/-- Truncate the WAL file to `len` bytes (`ftruncate(2)`), re-preallocating extents if in
`O_DIRECT` mode and optionally flushing full data + metadata via `IORING_OP_FSYNC`. -/
def truncate (u : LinuxWalHandle) (len : UInt64) (sync : Bool := true) : IO Unit := do
  Posix.ftruncate u.fd len
  u.offsetRef.set len
  u.allocEndRef.set len
  match u.directPad?, u.directDsyncFd? with
  | some pad, some dfd =>
    if pad.blockSize > 0 && len % pad.blockSize.toUInt64 == 0 then
      try
        Posix.fallocate dfd len u.preallocBytes
        u.allocEndRef.set (len + u.preallocBytes)
      catch _ => pure ()
  | _, _ => pure ()
  if sync then u.fsyncAll

/-- Release all kernel resources (`IORING_UNREGISTER_BUFFERS`, `close` ring before `munmap`
so the kernel completes all ring teardown prior to unmapping DMA memory, then close fds). -/
def close (u : LinuxWalHandle) : IO Unit := do
  let st ← u.stateRef.get
  if st.isCleanForTeardown then
    try u.ring.unregisterBuffers catch _ => pure ()
  u.ring.close
  RawRegion.free u.raw
  if let some d := u.directNoSyncFd? then try Posix.closeFd d catch _ => pure ()
  if let some d := u.directDsyncFd? then try Posix.closeFd d catch _ => pure ()
  try Posix.closeFd u.fd catch _ => pure ()

end LinuxWalHandle

end Uring.Daemon.LinuxWal
