import Uring.Core
import Uring.FFI
import Uring.Daemon.Reactor
import Uring.Daemon.LinuxWal

/-!
# Reusable Unified Single-Ring Linux `io_uring` Daemon Reactor (`Uring/Daemon/LinuxReactor.lean`)

Layer 4 unified single-ring network + WAL reactor built directly on `Uring.Daemon.Reactor`
(`Uring.Core` + `Uring.FFI` only; zero `Uring.Async`, `Uring.Spec.*`, OpenSSL, or nghttp2):
- Drives **one** `LinuxRing` (`entries := 1024`, `cqCap = 2048`, `SINGLE_ISSUER | DEFER_TASKRUN`)
  with strictly linear `IO.Ref.swap` (`Perceus RC = 1`, zero `InFlightTable.slots` copying).
- Isolates peer (`bgid = 0`) vs. client (`bgid = 1`) `RawBufferRing`s and WAL (`walRaw`,
  registered via `IORING_REGISTER_BUFFERS`) vs. TX (`txRaw`, unregistered) DMA slabs.
- Plugs into any sans-I/O protocol engine via `SansIoTransport` (e.g. `nghttp2` + OpenSSL BIO
  in `lean-etcd`, or custom gRPC/RPC framing in sibling daemons) and any WAL sector-padding
  format via `DirectPadSpec`.
-/

namespace Uring.Daemon.LinuxReactor

open Uring Uring.Daemon.Reactor Uring.Daemon.LinuxWal

/-- Callback interface bridging any sans-I/O protocol codec (HTTP/1.1, HTTP/2, gRPC, TLS memory BIO,
or binary RPC) into `LinuxReactorDriver` without coupling `lean-io-uring` to protocol libraries. -/
structure SansIoTransport where
  /-- Register a newly accepted client fd; returns an opaque connection ID. -/
  onConnOpen      : Int32 → IO UInt64
  /-- Feed raw wire bytes received from the socket (empty `ByteArray` signals EOF / close). -/
  onConnFeed      : UInt64 → ByteArray → IO Unit
  /-- Drain up to `maxBytes` of outbound wire bytes ready to `IORING_OP_SEND`. -/
  takeConnOut     : UInt64 → UInt32 → IO ByteArray
  /-- Return `true` once the protocol layer has finished flushing and wants the fd closed. -/
  connShouldClose : UInt64 → IO Bool
  /-- Notify the protocol layer that the connection is being torn down. -/
  onConnClose     : UInt64 → IO Unit
  /-- Pop the next decoded application event code (`0` = none, app-defined non-zero otherwise). -/
  popEvent        : IO UInt8
  /-- Optional cleanup hook invoked when `LinuxReactorDriver.close` runs. -/
  stop            : IO Unit := pure ()

/-- Sizing configuration for `LinuxReactorDriver`. -/
structure ReactorConfig where
  ringEntries      : UInt32 := 1024
  walSlotCount     : UInt32 := 4
  walSlotSize      : UInt32 := 65536
  txSlotCount      : UInt32 := 32
  txSlotSize       : UInt32 := 65536
  peerBufEntries   : UInt32 := 64
  clientBufEntries : UInt32 := 128
  recvBufSize      : UInt32 := 16384
  preallocBytes    : UInt64 := defaultPreallocChunkBytes

private structure ConnEntry where
  connId : UInt64
  fd : Int32
  bp : ConnBackpressure := {}
  txInFlight : Nat := 0
  closing : Bool := false

/-- Encode a relative timeout in milliseconds as a 16-byte Linux `struct __kernel_timespec`. -/
def encodeKernelTimespecMs (ms : UInt32) : ByteArray := Id.run do
  let sec : UInt64 := (ms / 1000).toUInt64
  let nsec : UInt64 := (ms % 1000).toUInt64 * 1000000
  let mut out := ByteArray.emptyWithCapacity 16
  for i in [:8] do
    out := out.push ((sec >>> (i * 8).toUInt64).toUInt8)
  for i in [:8] do
    out := out.push ((nsec >>> (i * 8).toUInt64).toUInt8)
  return out

private def concatChunks (chunks : Array ByteArray) : ByteArray :=
  if chunks.size == 1 then chunks[0]!
  else
    let total := chunks.foldl (fun acc c => acc + c.size) 0
    chunks.foldl (fun acc c => acc ++ c) (ByteArray.emptyWithCapacity total)

/-- Unified Linux `lean-io-uring` `CoreEngine` network + WAL reactor driver. -/
structure LinuxReactorDriver where
  cfg                : ReactorConfig
  ring               : LinuxRing
  walRaw             : RawRegion
  txRaw              : RawRegion
  peerBufRing        : RawBufferRing
  clientBufRing      : RawBufferRing
  transport          : SansIoTransport
  listenFd           : Int32
  boundPort          : UInt16
  sigFd              : Int32
  walFd              : Int32
  walDirectDsyncFd?  : Option Int32
  walDirectNoSyncFd? : Option Int32
  directPad?         : Option DirectPadSpec
  stateRef           : IO.Ref UringReactorState
  connsRef           : IO.Ref (Array ConnEntry)
  walOffsetRef       : IO.Ref UInt64
  walAllocEndRef     : IO.Ref UInt64
  timeoutArmedRef    : IO.Ref Bool
  acceptArmedRef     : IO.Ref Bool
  shutdownRef        : IO.Ref Bool
  closedRef          : IO.Ref Bool

/-- Linearly check out `UringReactorState` via `IO.Ref.swap` (`RC = 1`, zero `slots` copy). -/
@[inline] private def withState {α : Type} (drv : LinuxReactorDriver)
    (f : UringReactorState → IO (α × UringReactorState)) : IO α := do
  let st ← drv.stateRef.swap UringReactorState.emptyDummy
  let (res, st') ← f st
  drv.stateRef.set st'
  return res

private def findConnIdx (conns : Array ConnEntry) (connId : UInt64) : Option Nat :=
  let rec go (i : Nat) : Option Nat :=
    if h : i < conns.size then
      if conns[i].connId == connId then some i else go (i + 1)
    else none
  go 0

private def removeConnAt (conns : Array ConnEntry) (idx : Nat) : Array ConnEntry :=
  if h : idx < conns.size then conns.eraseIdx idx h else conns

private def armClientAccept (drv : LinuxReactorDriver) : IO Unit := do
  if ← drv.acceptArmedRef.get then return
  let ok ← withState drv fun st => do
    match ← LinuxM.exec drv.ring (st.submitAcceptMultishot drv.listenFd false) with
    | .ok (_, st') => return (Except.ok (), st')
    | .error e => return (Except.error e, st)
  match ok with
  | .ok () => drv.acceptArmedRef.set true
  | .error e => throw (IO.userError s!"LinuxReactor: submitAcceptMultishot failed: {e}")

private def armSignalRead (drv : LinuxReactorDriver) : IO Unit := do
  let res ← withState drv fun st => do
    match st.allocTxSlot with
    | .error e => return (Except.error e, st)
    | .ok (slot, st1) =>
      let addr ← drv.txRaw.slotAddr slot.index
      match ← LinuxM.exec drv.ring (st1.submitSignalRead drv.sigFd slot addr) with
      | .ok (_, st2) => return (Except.ok (), st2)
      | .error e =>
        let stRel := match st1.releaseTxSlot slot with | .ok s => s | .error _ => st1
        return (Except.error e, stRel)
  match res with
  | .ok () => pure ()
  | .error e => throw (IO.userError s!"LinuxReactor: submitSignalRead failed: {e}")

private def armTickTimeout (drv : LinuxReactorDriver) (timeoutMs : UInt32) : IO Unit := do
  if ← drv.timeoutArmedRef.get then return
  let armed ← withState drv fun st => do
    match st.allocTxSlot with
    | .error _ => return (false, st)
    | .ok (slot, st1) =>
      drv.txRaw.writeBytes slot.index 0 (encodeKernelTimespecMs timeoutMs)
      let addr ← drv.txRaw.slotAddr slot.index
      match ← LinuxM.exec drv.ring (st1.submitTickTimeout slot addr) with
      | .ok (_, st2) => return (true, st2)
      | .error _ =>
        let stRel := match st1.releaseTxSlot slot with | .ok s => s | .error _ => st1
        return (false, stRel)
  if armed then drv.timeoutArmedRef.set true

private def finishCloseConn (drv : LinuxReactorDriver) (connId : UInt64) (fd : Int32) : IO Unit := do
  drv.transport.onConnClose connId
  let conns ← drv.connsRef.get
  if let some idx := findConnIdx conns connId then
    drv.connsRef.set (removeConnAt conns idx)
  let ok ← withState drv fun st => do
    match ← LinuxM.exec drv.ring (st.submitCloseFd fd) with
    | .ok (_, st') => return (true, st')
    | .error _ => return (false, st)
  if !ok then
    try Posix.closeFd fd catch _ => pure ()

/-- Drain outbound protocol bytes across active connections into `CoreOp.send (MSG_NOSIGNAL)`
using `txRegion`, re-arm backpressured `recvMultishot` sockets, and close drained sockets. -/
def LinuxReactorDriver.flushOutbound (drv : LinuxReactorDriver) : IO Unit := do
  let conns ← drv.connsRef.get
  let mut toClose : Array (UInt64 × Int32) := #[]
  let mut updated := conns
  for i in [:updated.size] do
    if h : i < updated.size then
      let mut ce := updated[i]
      let mut keepSending := true
      while keepSending do
        let out ← drv.transport.takeConnOut ce.connId drv.cfg.txSlotSize
        if out.size == 0 then
          keepSending := false
        else
          let sent ← withState drv fun st => do
            match st.allocTxSlot with
            | .error _ => return (false, st)
            | .ok (slot, st1) =>
              drv.txRaw.writeBytes slot.index 0 out
              let addr ← drv.txRaw.slotAddr slot.index
              match ← LinuxM.exec drv.ring (st1.submitSendNoSignal false ce.connId ce.fd slot addr out.size.toUInt32) with
              | .ok (_, st2) => return (true, st2)
              | .error _ =>
                let stRel := match st1.releaseTxSlot slot with | .ok s => s | .error _ => st1
                return (false, stRel)
          if sent then
            ce := { ce with txInFlight := ce.txInFlight + 1, bp := ce.bp.onDrain out.size }
          else
            keepSending := false
      if !ce.closing && ce.bp.needsRearm then
        let armed ← withState drv fun st => do
          match ← LinuxM.exec drv.ring (st.submitRecvMultishot false ce.connId ce.fd) with
          | .ok (_, st') => return (true, st')
          | .error _ => return (false, st)
        if armed then ce := { ce with bp := ce.bp.markArmed }
      let shouldClose ← drv.transport.connShouldClose ce.connId
      if (shouldClose || ce.closing) && ce.txInFlight == 0 then
        toClose := toClose.push (ce.connId, ce.fd)
      updated := updated.set i ce h
  drv.connsRef.set updated
  for (cid, fd) in toClose do
    finishCloseConn drv cid fd

private def handleCompleted (drv : LinuxReactorDriver) (comp : CompletedOp ReactorOpTag) : IO Unit := do
  match comp.entry.payload with
  | .acceptClient =>
    let hasMore := comp.cqe.hasMore
    if !hasMore then drv.acceptArmedRef.set false
    if comp.cqe.res ≥ 0 then
      let cfd : Int32 := comp.cqe.res
      try Posix.setTcpNoDelay cfd true catch _ => pure ()
      let openRes : Except IO.Error Unit ←
        try
          let cid ← drv.transport.onConnOpen cfd
          let armed ← withState drv fun st => do
            match ← LinuxM.exec drv.ring (st.submitRecvMultishot false cid cfd) with
            | .ok (_, st') => return (true, st')
            | .error _ => return (false, st)
          if armed then
            let ce : ConnEntry := { connId := cid, fd := cfd, bp := { recvArmed := true } }
            drv.connsRef.modify (fun arr => arr.push ce)
          else
            drv.transport.onConnClose cid
            try Posix.closeFd cfd catch _ => pure ()
          pure (.ok ())
        catch e =>
          pure (.error e)
      if let .error _ := openRes then
        try Posix.closeFd cfd catch _ => pure ()
    if !hasMore then
      try armClientAccept drv catch _ => pure ()
  | .recvClient connId _fd =>
    let hasMore := comp.cqe.hasMore
    let bid? := comp.cqe.bufferId?
    if comp.cqe.res > 0 then
      let n : UInt32 := comp.cqe.res.toUInt32
      let data ← match bid? with
        | some bid =>
          let bytes ← drv.clientBufRing.readBytes bid n
          drv.clientBufRing.recycle bid
          pure bytes
        | none => pure ByteArray.empty
      if data.size > 0 then
        drv.transport.onConnFeed connId data
      let conns ← drv.connsRef.get
      if let some idx := findConnIdx conns connId then
        if h : idx < conns.size then
          let ce := conns[idx]
          let bp' := ce.bp.onRecv data.size hasMore
          let mut ce' := { ce with bp := bp' }
          if !hasMore && bp'.needsRearm then
            let armed ← withState drv fun st => do
              match ← LinuxM.exec drv.ring (st.submitRecvMultishot false connId ce.fd) with
              | .ok (_, st') => return (true, st')
              | .error _ => return (false, st)
            if armed then ce' := { ce' with bp := bp'.markArmed }
          drv.connsRef.set (conns.set idx ce' h)
    else
      if let some bid := bid? then drv.clientBufRing.recycle bid
      let isEnobufs := comp.cqe.errno? == some Errno.enobufs
      let conns ← drv.connsRef.get
      if let some idx := findConnIdx conns connId then
        if h : idx < conns.size then
          let ce := conns[idx]
          if isEnobufs then
            let ce' := { ce with bp := { ce.bp with recvArmed := false } }
            drv.connsRef.set (conns.set idx ce' h)
          else
            drv.transport.onConnFeed connId ByteArray.empty
            let ce' := { ce with closing := true, bp := { ce.bp with recvArmed := false } }
            drv.connsRef.set (conns.set idx ce' h)
  | .sendSock _isPeer connId _fd _slot =>
    let conns ← drv.connsRef.get
    if let some idx := findConnIdx conns connId then
      if h : idx < conns.size then
        let ce := conns[idx]
        let ce' := {
          ce with
          txInFlight := ce.txInFlight - 1
          closing := ce.closing || comp.cqe.res < 0
        }
        drv.connsRef.set (conns.set idx ce' h)
  | .tickTimeout _slot =>
    drv.timeoutArmedRef.set false
  | .signalRead _slot =>
    if comp.cqe.res > 0 then
      drv.shutdownRef.set true
    else
      try armSignalRead drv catch _ => pure ()
  | .acceptPeer | .recvPeer _ _ | .connectPeer _ _ _ | .closeFd _ | .walWrite _ _ | .walFsync _ =>
    pure ()

private def reapReady (drv : LinuxReactorDriver) : IO (Array WalBatchEvent) := do
  let res ← withState drv fun st => do
    match ← LinuxM.exec drv.ring (UringReactorState.reapTickLoop 256 st []) with
    | .error e => return (Except.error e, st)
    | .ok (events, st') => return (Except.ok events, st')
  match res with
  | .error e => throw (IO.userError s!"LinuxReactor: reapTickLoop failed: {e}")
  | .ok events =>
    let mut wevs : Array WalBatchEvent := #[]
    for (comp, wev?) in events do
      handleCompleted drv comp
      if let some wev := wev? then
        wevs := wevs.push wev
    return wevs

private def ensureWalPrealloc (drv : LinuxReactorDriver) (dfd : Int32) (off needLen : UInt64) : IO Unit := do
  let allocEnd ← drv.walAllocEndRef.get
  if off + needLen > allocEnd then
    let start := max allocEnd off
    Posix.fallocate dfd start drv.cfg.preallocBytes
    drv.walAllocEndRef.set (start + drv.cfg.preallocBytes)

private def commitWalSlice (drv : LinuxReactorDriver) (slice : ByteArray) (sync : Bool) : IO Unit := do
  if slice.size == 0 then return
  if slice.size > drv.cfg.walSlotSize.toNat then
    throw (IO.userError s!"LinuxReactor: WAL slice {slice.size} exceeds slot size {drv.cfg.walSlotSize}")
  let off ← drv.walOffsetRef.get
  let (useDirect, padTotal, padHdr, targetFd, writeLen, linkFsync) :=
    match drv.directPad?, drv.walDirectDsyncFd?, drv.walDirectNoSyncFd? with
    | some pad, some dfd, some dnfd =>
      let pt := pad.padTotal slice.size
      let al := slice.size + pt
      if pad.blockSize > 0 && off % pad.blockSize.toUInt64 == 0 && al ≤ drv.cfg.walSlotSize.toNat then
        let fd := if sync then dfd else dnfd
        (true, pt, if pt > 0 then pad.padHeader pt else ByteArray.empty, fd, al, false)
      else
        (false, 0, ByteArray.empty, drv.walFd, slice.size, sync)
    | _, _, _ =>
      (false, 0, ByteArray.empty, drv.walFd, slice.size, sync)

  if useDirect then
    ensureWalPrealloc drv targetFd off writeLen.toUInt64

  let bidRes ← withState drv fun st0 => do
    match st0.allocWalSlot with
    | .error e => return (Except.error e, st0)
    | .ok (slot, st1) =>
      drv.walRaw.writeBytes slot.index 0 slice
      if useDirect && padTotal > 0 then
        if padHdr.size > 0 then
          drv.walRaw.writeBytes slot.index slice.size.toUInt32 padHdr
        if padTotal > padHdr.size then
          RawRegion.zeroBytes drv.walRaw slot.index (slice.size + padHdr.size).toUInt32 (padTotal - padHdr.size).toUInt32
      let addr ← drv.walRaw.slotAddr slot.index
      match ← LinuxM.exec drv.ring (st1.submitLinkedWalBatch targetFd slot addr writeLen.toUInt32 off [0] linkFsync) with
      | .error e =>
        let stRel := match st1.releaseWalSlot slot with | .ok s => s | .error _ => st1
        return (Except.error e, stRel)
      | .ok (bid, st2) =>
        let minC : UInt32 := if linkFsync then 2 else 1
        match ← LinuxM.exec drv.ring (st2.flushTick minC) with
        | .error e => return (Except.error e, st2)
        | .ok (_, st3) => return (Except.ok bid, st3)

  let bid ← match bidRes with
    | .ok b => pure b
    | .error e => throw (IO.userError s!"LinuxReactor: WAL submit/flush failed: {e}")

  let mut done := false
  let mut failReason? : Option String := none
  while !done do
    let wevs ← reapReady drv
    for wev in wevs do
      match wev with
      | .committed bid' _ _ => if bid' == bid then done := true
      | .ioFailed bid' reason =>
        if bid' == bid then
          done := true
          failReason? := some reason
      | .stillPending => pure ()
    if !done then
      let fRes ← withState drv fun stW => do
        match ← LinuxM.exec drv.ring (stW.flushTick 1) with
        | .error e => return (Except.error e, stW)
        | .ok (_, stW') => return (Except.ok (), stW')
      if let .error e := fRes then
        throw (IO.userError s!"LinuxReactor: WAL wait flushTick failed: {e}")
  match failReason? with
  | some reason => throw (IO.userError s!"LinuxReactor WAL I/O failure: {reason}")
  | none => drv.walOffsetRef.set (off + writeLen.toUInt64)

/-- Commit arbitrarily large WAL chunks through the unified ring's registered WAL DMA slab. -/
def LinuxReactorDriver.commitWalChunks (drv : LinuxReactorDriver) (chunks : Array ByteArray)
    (sync : Bool) : IO Nat := do
  let flat := concatChunks chunks
  if flat.size == 0 then return 0
  let padReserve := match drv.directPad? with | some p => p.blockSize | none => 0
  let maxChunk :=
    if drv.cfg.walSlotSize.toNat > padReserve then drv.cfg.walSlotSize.toNat - padReserve
    else drv.cfg.walSlotSize.toNat
  let mut off : Nat := 0
  while off < flat.size do
    let nextOff := min (off + maxChunk) flat.size
    let slice := flat.extract off nextOff
    let isLast := nextOff == flat.size
    commitWalSlice drv slice (sync && isLast)
    off := nextOff
  return flat.size

/-- Truncate the WAL file and re-preallocate extents when in `O_DIRECT` mode. -/
def LinuxReactorDriver.truncateWal (drv : LinuxReactorDriver) (len : UInt64) : IO Unit := do
  Posix.ftruncate drv.walFd len
  drv.walOffsetRef.set len
  drv.walAllocEndRef.set len
  match drv.directPad?, drv.walDirectDsyncFd? with
  | some pad, some dfd =>
    if pad.blockSize > 0 && len % pad.blockSize.toUInt64 == 0 then
      try
        Posix.fallocate dfd len drv.cfg.preallocBytes
        drv.walAllocEndRef.set (len + drv.cfg.preallocBytes)
      catch _ => pure ()
  | _, _ => pure ()

/-- Whether the unified reactor's WAL is running in pre-allocated `O_DIRECT | O_DSYNC` mode. -/
def LinuxReactorDriver.isDirectWal (drv : LinuxReactorDriver) : Bool :=
  drv.walDirectDsyncFd?.isSome

/-- Run one unified event-loop tick on the single `CoreEngine` ring.
Returns `shutdownEventCode` (default `5`) on `SIGINT`/`SIGTERM` via `signalfd(2)`, `0` on
timeout/idle, or the non-zero event code returned by `transport.popEvent`. -/
def LinuxReactorDriver.pollEvent (drv : LinuxReactorDriver) (timeoutMs : UInt32)
    (shutdownEventCode : UInt8 := 5) : IO UInt8 := do
  if ← drv.shutdownRef.get then return shutdownEventCode
  drv.flushOutbound
  let queued ← drv.transport.popEvent
  if queued != 0 then
    let _ ← withState drv fun st => do
      match ← LinuxM.exec drv.ring (st.flushTick 0) with
      | .ok (_, st') => return ((), st')
      | .error _ => return ((), st)
    return queued

  armTickTimeout drv timeoutMs
  let _ ← withState drv fun st => do
    match ← LinuxM.exec drv.ring (st.flushTick 1) with
    | .ok (_, st') => return ((), st')
    | .error _ => return ((), st)

  let _ ← reapReady drv
  if ← drv.shutdownRef.get then return shutdownEventCode
  drv.flushOutbound
  let _ ← withState drv fun st2 => do
    match ← LinuxM.exec drv.ring (st2.flushTick 0) with
    | .ok (_, st2') => return ((), st2')
    | .error _ => return ((), st2)
  drv.transport.popEvent

/-- Cleanly close the unified `io_uring` reactor, releasing all buffer rings, DMA slabs, fds,
protocol state, and the `LinuxRing` itself. -/
def LinuxReactorDriver.close (drv : LinuxReactorDriver) : IO Unit := do
  if ← drv.closedRef.get then return
  drv.closedRef.set true
  try drv.flushOutbound catch _ => pure ()
  let conns ← drv.connsRef.get
  for ce in conns do
    try Posix.closeFd ce.fd catch _ => pure ()
  drv.connsRef.set #[]
  try drv.transport.stop catch _ => pure ()
  try drv.ring.unregisterBuffers catch _ => pure ()
  try RawBufferRing.destroy drv.ring.raw drv.clientBufRing catch _ => pure ()
  try RawBufferRing.destroy drv.ring.raw drv.peerBufRing catch _ => pure ()
  drv.walRaw.free
  drv.txRaw.free
  try Posix.closeFd drv.listenFd catch _ => pure ()
  try Posix.closeFd drv.sigFd catch _ => pure ()
  if let some fd := drv.walDirectNoSyncFd? then try Posix.closeFd fd catch _ => pure ()
  if let some fd := drv.walDirectDsyncFd? then try Posix.closeFd fd catch _ => pure ()
  try Posix.closeFd drv.walFd catch _ => pure ()
  drv.ring.close

/-- Open a unified Linux `lean-io-uring` `CoreEngine` network + WAL reactor listening on
`host:port` (`port = 0` picks an ephemeral port, exposed in `drv.boundPort`) and persisting WAL
frames to `walPath` on the **exact same `LinuxRing`**. -/
def openStrict (host : String) (port : UInt16) (walPath : System.FilePath)
    (mkTransport : IO SansIoTransport) (directPad? : Option DirectPadSpec := none)
    (cfg : ReactorConfig := {}) : IO LinuxReactorDriver := do
  Posix.ignoreSigpipe
  let ring ← openRingFast cfg.ringEntries
  let mut walRaw? : Option RawRegion := none
  let mut walRegistered := false
  let mut txRaw? : Option RawRegion := none
  let mut peerBr? : Option RawBufferRing := none
  let mut clientBr? : Option RawBufferRing := none
  let mut listenFd? : Option Int32 := none
  let mut sigFd? : Option Int32 := none
  let mut walFd? : Option Int32 := none
  let mut walDirectDsyncFd? : Option Int32 := none
  let mut walDirectNoSyncFd? : Option Int32 := none
  let mut transport? : Option SansIoTransport := none
  try
    let walRaw ← RawRegion.alloc cfg.walSlotCount cfg.walSlotSize
    walRaw? := some walRaw
    ring.registerBuffers walRaw
    walRegistered := true
    let txRaw ← RawRegion.alloc cfg.txSlotCount cfg.txSlotSize
    txRaw? := some txRaw
    let peerBufRing ← RawBufferRing.create ring.raw cfg.peerBufEntries cfg.recvBufSize peerBgid
    peerBr? := some peerBufRing
    let clientBufRing ← RawBufferRing.create ring.raw cfg.clientBufEntries cfg.recvBufSize clientBgid
    clientBr? := some clientBufRing
    let (listenFd, boundPort) ← Posix.tcpListenAddr host port 256
    listenFd? := some listenFd
    let sigFd ← Posix.signalfdTermInt
    sigFd? := some sigFd
    let openFlags := Posix.OpenFlags.rdwr ||| Posix.OpenFlags.creat
    let walFd ← Posix.openFile walPath.toString openFlags 0o600
    walFd? := some walFd
    let initOffset ← Posix.fileSize walFd
    let mut allocEnd := initOffset
    if let some pad := directPad? then
      if let some (d, dn, endSz) ← tryOpenDirectPair walPath initOffset pad.blockSize cfg.preallocBytes then
        walDirectDsyncFd? := some d
        walDirectNoSyncFd? := some dn
        allocEnd := endSz
    let transport ← mkTransport
    transport? := some transport
    let initState ← LinuxM.exec ring
      (UringReactorState.init cfg.walSlotCount.toNat cfg.txSlotCount.toNat cfg.walSlotSize cfg.txSlotSize true)
    let drv : LinuxReactorDriver := {
      cfg, ring, walRaw, txRaw, peerBufRing, clientBufRing,
      transport, listenFd, boundPort, sigFd, walFd,
      walDirectDsyncFd?, walDirectNoSyncFd?, directPad?,
      stateRef := ← IO.mkRef initState,
      connsRef := ← IO.mkRef #[],
      walOffsetRef := ← IO.mkRef initOffset,
      walAllocEndRef := ← IO.mkRef allocEnd,
      timeoutArmedRef := ← IO.mkRef false,
      acceptArmedRef := ← IO.mkRef false,
      shutdownRef := ← IO.mkRef false,
      closedRef := ← IO.mkRef false
    }
    armClientAccept drv
    armSignalRead drv
    let flRes ← withState drv fun stA => do
      match ← LinuxM.exec ring (stA.flushTick 0) with
      | .ok (_, stA') => return (Except.ok (), stA')
      | .error e => return (Except.error e, stA)
    if let .error e := flRes then
      throw (IO.userError s!"LinuxReactor: initial flushTick failed: {e}")
    return drv
  catch e =>
    if let some t := transport? then try t.stop catch _ => pure ()
    if let some fd := walDirectNoSyncFd? then try Posix.closeFd fd catch _ => pure ()
    if let some fd := walDirectDsyncFd? then try Posix.closeFd fd catch _ => pure ()
    if let some fd := walFd? then try Posix.closeFd fd catch _ => pure ()
    if let some fd := sigFd? then try Posix.closeFd fd catch _ => pure ()
    if let some fd := listenFd? then try Posix.closeFd fd catch _ => pure ()
    if let some br := clientBr? then try RawBufferRing.destroy ring.raw br catch _ => pure ()
    if let some br := peerBr? then try RawBufferRing.destroy ring.raw br catch _ => pure ()
    if let some r := txRaw? then r.free
    if walRegistered then try ring.unregisterBuffers catch _ => pure ()
    if let some r := walRaw? then r.free
    ring.close
    throw e

/-- Best-effort open returning `none` if `io_uring` is unavailable on this OS/container. -/
def tryOpen (host : String) (port : UInt16) (walPath : System.FilePath)
    (mkTransport : IO SansIoTransport) (directPad? : Option DirectPadSpec := none)
    (cfg : ReactorConfig := {}) : IO (Option LinuxReactorDriver) := do
  try some <$> openStrict host port walPath mkTransport directPad? cfg
  catch _ => pure none

end Uring.Daemon.LinuxReactor
