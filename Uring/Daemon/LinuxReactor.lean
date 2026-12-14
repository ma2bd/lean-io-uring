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
- Enforces at most 1 in-flight `IORING_OP_SEND` (`MSG_NOSIGNAL`) per connection with lossless
  short-write retry and pre-allocated TX slots (zero dropped outbound bytes on TX slab or SQ
  pressure).
- Supports both synchronous (`commitWalChunks`) and non-blocking overlapped group-commit WAL
  pipelining (`enqueueWalFrame` → `dispatchStagedWal` → `takeWalCompletions`) on the same ring.
- Plugs into any sans-I/O protocol engine via `SansIoTransport` and any WAL sector-padding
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
  connId    : UInt64
  fd        : Int32
  bp        : ConnBackpressure := {}
  /-- Single in-flight `IORING_OP_SEND` buffer (max 1 per connection prevents stream reordering
  and enables exact short-write tail recovery). -/
  txActive  : Option ByteArray := none
  /-- Unsent outbound bytes buffered from short TCP sends or transient SQ/TX-slab pressure. -/
  txPending : ByteArray := ByteArray.empty
  closing   : Bool := false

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

private def copyChunksIntoWalSlot (raw : RawRegion) (slotIdx : UInt32) (chunks : Array ByteArray)
    (idx off : Nat) : IO Unit := do
  if h : idx < chunks.size then
    let c := chunks[idx]
    if c.size > 0 then
      RawRegion.writeBytes raw slotIdx off.toUInt32 c
    copyChunksIntoWalSlot raw slotIdx chunks (idx + 1) (off + c.size)
termination_by chunks.size - idx

/-- Unified Linux `lean-io-uring` `CoreEngine` network + WAL reactor driver. -/
structure LinuxReactorDriver where
  private mk ::
  /-- Active sizing configuration. -/
  cfg                        : ReactorConfig
  /-- Bound local TCP port number (`port = 0` resolves to the OS-assigned ephemeral port). -/
  boundPort                  : UInt16
  private ring               : LinuxRing
  private walRaw             : RawRegion
  private txRaw              : RawRegion
  private peerBufRing        : RawBufferRing
  private clientBufRing      : RawBufferRing
  private transport          : SansIoTransport
  private listenFd           : Int32
  private sigFd              : Int32
  private wakeFd?            : Option Int32
  private walFd              : Int32
  private walDirectDsyncFd?  : Option Int32
  private walDirectNoSyncFd? : Option Int32
  private directPad?         : Option DirectPadSpec
  private stateRef           : IO.Ref UringReactorState
  private connsRef           : IO.Ref (Array ConnEntry)
  private walOffsetRef       : IO.Ref UInt64
  private walAllocEndRef     : IO.Ref UInt64
  private walPendingBatchRef : IO.Ref (Option (UInt64 × UInt64))
  private walDoneRef         : IO.Ref (Array WalBatchEvent)
  private timeoutArmedRef    : IO.Ref Bool
  private acceptArmedRef     : IO.Ref Bool
  private wakeFiredRef       : IO.Ref Bool
  private shutdownRef        : IO.Ref Bool
  private closedRef          : IO.Ref Bool

/-- Linearly check out `UringReactorState` via `IO.Ref.swap` (`RC = 1`, zero `slots` copy),
always restoring the returned `UringReactorState` before propagating any error (never leaving
`emptyDummy` behind). -/
@[inline] private def withState {α : Type} (drv : LinuxReactorDriver)
    (f : UringReactorState → IO (Except IO.Error α × UringReactorState)) : IO α := do
  let st ← drv.stateRef.swap UringReactorState.emptyDummy
  let (res, st') ← f st
  drv.stateRef.set st'
  match res with
  | .ok a => return a
  | .error e => throw e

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
  withState drv fun st => do
    match ← LinuxM.exec drv.ring (st.submitAcceptMultishot drv.listenFd false) with
    | .ok (_, st') => return (.ok (), st')
    | .error e => return (.error (IO.userError s!"LinuxReactor: submitAcceptMultishot failed: {e}"), st)
  drv.acceptArmedRef.set true

private def armSignalRead (drv : LinuxReactorDriver) : IO Unit := do
  withState drv fun st => do
    match st.allocTxSlot with
    | .error e => return (.error (IO.userError s!"LinuxReactor: submitSignalRead alloc failed: {e}"), st)
    | .ok (slot, st1) =>
      let addr ← drv.txRaw.slotAddr slot.index
      match ← LinuxM.exec drv.ring (st1.submitSignalRead drv.sigFd slot addr) with
      | .ok (_, st2) => return (.ok (), st2)
      | .error e =>
        let stRel := match st1.releaseTxSlot slot with | .ok s => s | .error _ => st1
        return (.error (IO.userError s!"LinuxReactor: submitSignalRead failed: {e}"), stRel)

private def armWakeRead (drv : LinuxReactorDriver) (wakeFd : Int32) : IO Unit := do
  withState drv fun st => do
    match st.allocTxSlot with
    | .error e => return (.error (IO.userError s!"LinuxReactor: submitWakeRead alloc failed: {e}"), st)
    | .ok (slot, st1) =>
      let addr ← drv.txRaw.slotAddr slot.index
      match ← LinuxM.exec drv.ring (st1.submitWakeRead wakeFd slot addr) with
      | .ok (_, st2) => return (.ok (), st2)
      | .error e =>
        let stRel := match st1.releaseTxSlot slot with | .ok s => s | .error _ => st1
        return (.error (IO.userError s!"LinuxReactor: submitWakeRead failed: {e}"), stRel)

/-- Flush queued SQEs with `minComplete = 0` ONLY when `pendingSubmit > 0` (avoids redundant
`io_uring_enter(2)` syscalls on hot 1-client RPC paths). -/
private def flushIfPending (drv : LinuxReactorDriver) : IO Unit := do
  withState drv fun st => do
    if st.engine.ring.pendingSubmit == 0 then
      return (.ok (), st)
    match ← LinuxM.exec drv.ring (st.flushTick 0) with
    | .ok (_, st') => return (.ok (), st')
    | .error e => return (.error (IO.userError s!"LinuxReactor: flushIfPending failed: {e}"), st)

private def armTickTimeout (drv : LinuxReactorDriver) (timeoutMs : UInt32) : IO Unit := do
  if ← drv.timeoutArmedRef.get then return
  let armed ← withState drv fun st => do
    match st.allocTxSlot with
    | .error _ => return (.ok false, st)
    | .ok (slot, st1) =>
      let writeRes : Except IO.Error Unit ←
        try
          drv.txRaw.writeBytes slot.index 0 (encodeKernelTimespecMs timeoutMs)
          pure (.ok ())
        catch e => pure (.error e)
      match writeRes with
      | .error _ =>
        let stRel := match st1.releaseTxSlot slot with | .ok s => s | .error _ => st1
        return (.ok false, stRel)
      | .ok () =>
        let addr ← drv.txRaw.slotAddr slot.index
        match ← LinuxM.exec drv.ring (st1.submitTickTimeout slot addr) with
        | .ok (_, st2) => return (.ok true, st2)
        | .error _ =>
          let stRel := match st1.releaseTxSlot slot with | .ok s => s | .error _ => st1
          return (.ok false, stRel)
  if armed then drv.timeoutArmedRef.set true

private def finishCloseConn (drv : LinuxReactorDriver) (connId : UInt64) (fd : Int32) : IO Unit := do
  try drv.transport.onConnClose connId catch _ => pure ()
  let conns ← drv.connsRef.get
  if let some idx := findConnIdx conns connId then
    drv.connsRef.set (removeConnAt conns idx)
  let ok ← withState drv fun st => do
    match ← LinuxM.exec drv.ring (st.submitCloseFd fd) with
    | .ok (_, st') => return (.ok true, st')
    | .error _ => return (.ok false, st)
  if !ok then
    try Posix.closeFd fd catch _ => pure ()

/-- Drain outbound protocol bytes across active connections into `CoreOp.send (MSG_NOSIGNAL)`
using `txRegion` (at most 1 in-flight send per connection, allocating the TX slot before calling
`takeConnOut` so outbound bytes are never dropped), re-arm backpressured `recvMultishot` sockets,
and close drained sockets. -/
def LinuxReactorDriver.flushOutbound (drv : LinuxReactorDriver) : IO Unit := do
  let conns ← drv.connsRef.get
  let mut toClose : Array (UInt64 × Int32) := #[]
  let mut updated := conns
  let maxTx := drv.cfg.txSlotSize.toNat
  for i in [:updated.size] do
    if h : i < updated.size then
      let mut ce := updated[i]
      if ce.txActive.isNone then
        -- Allocate a TX slot BEFORE pulling from `transport.takeConnOut` so TX slab exhaustion
        -- never drops outbound bytes!
        let (nextActive?, nextPending, failedSend) ← withState drv fun st => do
          match st.allocTxSlot with
          | .error _ => return (.ok (none, ce.txPending, false), st)
          | .ok (slot, st1) =>
            let takeRes : Except IO.Error (ByteArray × ByteArray) ←
              try
                if ce.txPending.size > 0 then
                  let n := min ce.txPending.size maxTx
                  pure (.ok (ce.txPending.extract 0 n, ce.txPending.extract n ce.txPending.size))
                else
                  let out ← drv.transport.takeConnOut ce.connId drv.cfg.txSlotSize
                  if out.size ≤ maxTx then
                    pure (.ok (out, ByteArray.empty))
                  else
                    pure (.ok (out.extract 0 maxTx, out.extract maxTx out.size))
              catch e => pure (.error e)
            match takeRes with
            | .error _ =>
              let stRel := match st1.releaseTxSlot slot with | .ok s => s | .error _ => st1
              return (.ok (none, ce.txPending, true), stRel)
            | .ok (out, restPending) =>
              if out.size == 0 then
                let stRel := match st1.releaseTxSlot slot with | .ok s => s | .error _ => st1
                return (.ok (none, restPending, false), stRel)
              else
                let writeRes : Except IO.Error Unit ←
                  try
                    drv.txRaw.writeBytes slot.index 0 out
                    pure (.ok ())
                  catch e => pure (.error e)
                match writeRes with
                | .error _ =>
                  let stRel := match st1.releaseTxSlot slot with | .ok s => s | .error _ => st1
                  return (.ok (none, out ++ restPending, true), stRel)
                | .ok () =>
                  let addr ← drv.txRaw.slotAddr slot.index
                  match ← LinuxM.exec drv.ring (st1.submitSendNoSignal false ce.connId ce.fd slot addr out.size.toUInt32) with
                  | .ok (_, st2) => return (.ok (some out, restPending, false), st2)
                  | .error _ =>
                    let stRel := match st1.releaseTxSlot slot with | .ok s => s | .error _ => st1
                    -- Preserve `out` at the front of `txPending` so zero bytes are lost on SQ full
                    return (.ok (none, out ++ restPending, false), stRel)
        ce := {
          ce with
          txActive := nextActive?
          txPending := nextPending
          closing := ce.closing || failedSend
          bp := { ce.bp with paused := if nextPending.size ≤ ce.bp.lowWater then false else ce.bp.paused }
        }
      if !ce.closing && ce.bp.needsRearm && ce.txPending.size ≤ ce.bp.lowWater then
        let armed ← withState drv fun st => do
          match ← LinuxM.exec drv.ring (st.submitRecvMultishot false ce.connId ce.fd) with
          | .ok (_, st') => return (.ok true, st')
          | .error _ => return (.ok false, st)
        if armed then ce := { ce with bp := ce.bp.markArmed }
      let shouldClose ←
        try drv.transport.connShouldClose ce.connId
        catch _ => pure true
      if (shouldClose || ce.closing) && ce.txActive.isNone && ce.txPending.isEmpty then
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
            | .ok (_, st') => return (.ok true, st')
            | .error _ => return (.ok false, st)
          if armed then
            let ce : ConnEntry := { connId := cid, fd := cfd, bp := { recvArmed := true } }
            drv.connsRef.modify (fun arr => arr.push ce)
          else
            try drv.transport.onConnClose cid catch _ => pure ()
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
      let feedOk : Bool ←
        if data.size > 0 then
          try
            drv.transport.onConnFeed connId data
            pure true
          catch _ => pure false
        else
          pure true
      let conns ← drv.connsRef.get
      if let some idx := findConnIdx conns connId then
        if h : idx < conns.size then
          let ce := conns[idx]
          if !feedOk then
            let ce' := { ce with closing := true, bp := { ce.bp with recvArmed := hasMore } }
            drv.connsRef.set (conns.set idx ce' h)
          else
            -- `onConnFeed` consumed `data` synchronously into the sans-I/O codec; drain `data.size`
            -- from inbound backlog while keeping `paused = true` if outbound `txPending` is backed up.
            let bp1 := (ce.bp.onRecv data.size hasMore).onDrain data.size
            let bp2 := if ce.txPending.size ≥ bp1.highWater then { bp1 with paused := true } else bp1
            let mut ce' := { ce with bp := bp2 }
            if !hasMore && bp2.needsRearm && !ce.closing then
              let armed ← withState drv fun st => do
                match ← LinuxM.exec drv.ring (st.submitRecvMultishot false connId ce.fd) with
                | .ok (_, st') => return (.ok true, st')
                | .error _ => return (.ok false, st)
              if armed then ce' := { ce' with bp := bp2.markArmed }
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
            try drv.transport.onConnFeed connId ByteArray.empty catch _ => pure ()
            let ce' := { ce with closing := true, bp := { ce.bp with recvArmed := false } }
            drv.connsRef.set (conns.set idx ce' h)
  | .recvPeer _peerId _fd =>
    if let some bid := comp.cqe.bufferId? then
      drv.peerBufRing.recycle bid
  | .sendSock _isPeer connId _fd _slot =>
    let conns ← drv.connsRef.get
    if let some idx := findConnIdx conns connId then
      if h : idx < conns.size then
        let ce := conns[idx]
        let (nextPending, failed) :=
          if comp.cqe.res ≤ 0 then
            (ce.txPending, true)
          else
            match ce.txActive with
            | none => (ce.txPending, false)
            | some buf =>
              let sent := comp.cqe.res.toNatClampNeg
              if sent < buf.size then
                -- Short TCP write: requeue the exact unsent suffix at the front of `txPending`
                (buf.extract sent buf.size ++ ce.txPending, false)
              else
                (ce.txPending, false)
        let bp' := {
          ce.bp with
          paused := if nextPending.size ≤ ce.bp.lowWater then false else ce.bp.paused
        }
        let ce' := {
          ce with
          txActive := none
          txPending := nextPending
          closing := ce.closing || failed
          bp := bp'
        }
        drv.connsRef.set (conns.set idx ce' h)
  | .tickTimeout _slot =>
    drv.timeoutArmedRef.set false
  | .signalRead _slot =>
    if comp.cqe.res > 0 then
      drv.shutdownRef.set true
    else
      try armSignalRead drv catch _ => pure ()
  | .wakeRead _slot =>
    if comp.cqe.res > 0 then
      drv.wakeFiredRef.set true
    if !(← drv.closedRef.get) then
      if let some wfd := drv.wakeFd? then
        try armWakeRead drv wfd catch _ => pure ()
  | .acceptPeer | .connectPeer _ _ _ | .closeFd _ | .walWrite _ _ | .walFsync _ =>
    pure ()

private def reapReady (drv : LinuxReactorDriver) : IO (Array WalBatchEvent) := do
  let events ← withState drv fun st => do
    match ← LinuxM.exec drv.ring (UringReactorState.reapTickLoop 256 st []) with
    | .error e => return (.error (IO.userError s!"LinuxReactor: reapTickLoop failed: {e}"), st)
    | .ok (evs, st') => return (.ok evs, st')
  let mut wevs : Array WalBatchEvent := #[]
  for (comp, wev?) in events do
    handleCompleted drv comp
    if let some wev := wev? then
      match wev with
      | .committed bid _ _ =>
        if let some (pBid, pWriteLen) ← drv.walPendingBatchRef.get then
          if pBid == bid then
            drv.walOffsetRef.modify (· + pWriteLen)
            drv.walPendingBatchRef.set none
        drv.walDoneRef.modify (·.push wev)
      | .ioFailed bid _ =>
        if let some (pBid, _) ← drv.walPendingBatchRef.get then
          if pBid == bid then
            drv.walPendingBatchRef.set none
        drv.walDoneRef.modify (·.push wev)
      | .stillPending => pure ()
      wevs := wevs.push wev
  return wevs

private def ensureWalPrealloc (drv : LinuxReactorDriver) (dfd : Int32) (off needLen : UInt64) : IO Unit := do
  let allocEnd ← drv.walAllocEndRef.get
  if off + needLen > allocEnd then
    let start := max allocEnd off
    Posix.fallocate dfd start drv.cfg.preallocBytes
    drv.walAllocEndRef.set (start + drv.cfg.preallocBytes)

private def maxWalSliceBytes (drv : LinuxReactorDriver) : Nat :=
  match drv.directPad? with
  | some p =>
    let slotSz := drv.cfg.walSlotSize.toNat
    if p.blockSize > 0 && slotSz > p.blockSize then
      -- Round down to an exact multiple of `blockSize` so non-final slices in multi-slice
      -- commits never require mid-frame skip-pad headers!
      ((slotSz - p.blockSize) / p.blockSize) * p.blockSize
    else
      slotSz
  | none => drv.cfg.walSlotSize.toNat

/-- Maximum byte size of a single asynchronous WAL frame/batch accepted by `enqueueWalFrame`
and `enqueueWalChunks` (reserves `blockSize` headroom for `O_DIRECT` skip-pad alignment so
staged frames never stall `WalPipelineState.takeFitBatch`). -/
def LinuxReactorDriver.maxAsyncWalBytes (drv : LinuxReactorDriver) : Nat :=
  maxWalSliceBytes drv

/-- Submit an array of WAL byte chunks directly into a registered `walRaw` slot (zero
intermediate flat-buffer concatenation copy).
`flushMode`: `0` = enqueue only (0 syscalls; flushed by next `pollEvent`/`waitWalCompletions`),
`1` = enqueue + `flushTick 0`, `2` = enqueue + `flushTick (if linkFsync then 2 else 1)`. -/
private def submitWalChunksAsync (drv : LinuxReactorDriver) (chunks : Array ByteArray)
    (total : Nat) (reqIds : List UInt64) (sync : Bool) (flushMode : UInt32) : IO (UInt64 × UInt64) := do
  if total > drv.cfg.walSlotSize.toNat then
    throw (IO.userError s!"LinuxReactor: WAL slice {total} exceeds slot size {drv.cfg.walSlotSize}")
  let off ← drv.walOffsetRef.get
  let (useDirect, padTotal, padHdr, targetFd, writeLen, linkFsync) :=
    match drv.directPad?, drv.walDirectDsyncFd?, drv.walDirectNoSyncFd? with
    | some pad, some dfd, some dnfd =>
      let pt := pad.padTotal total
      let al := total + pt
      if pad.blockSize > 0 && off % pad.blockSize.toUInt64 == 0 && al ≤ drv.cfg.walSlotSize.toNat then
        let fd := if sync then dfd else dnfd
        (true, pt, if pt > 0 then pad.padHeader pt else ByteArray.empty, fd, al, false)
      else
        (false, 0, ByteArray.empty, drv.walFd, total, sync)
    | _, _, _ =>
      (false, 0, ByteArray.empty, drv.walFd, total, sync)

  if useDirect then
    ensureWalPrealloc drv targetFd off writeLen.toUInt64

  let bid ← withState drv fun st0 => do
    match st0.allocWalSlot with
    | .error e => return (.error (IO.userError s!"LinuxReactor: WAL slot alloc failed: {e}"), st0)
    | .ok (slot, st1) =>
      let copyRes : Except IO.Error Unit ←
        try
          copyChunksIntoWalSlot drv.walRaw slot.index chunks 0 0
          if useDirect && padTotal > 0 then
            if padHdr.size > 0 then
              drv.walRaw.writeBytes slot.index total.toUInt32 padHdr
            if padTotal > padHdr.size then
              RawRegion.zeroBytes drv.walRaw slot.index (total + padHdr.size).toUInt32 (padTotal - padHdr.size).toUInt32
          pure (.ok ())
        catch e => pure (.error e)
      match copyRes with
      | .error e =>
        let stRel := match st1.releaseWalSlot slot with | .ok s => s | .error _ => st1
        return (.error e, stRel)
      | .ok () =>
        let addr ← drv.walRaw.slotAddr slot.index
        match ← LinuxM.exec drv.ring (st1.submitLinkedWalBatch targetFd slot addr writeLen.toUInt32 off reqIds linkFsync) with
        | .error e =>
          let stRel := match st1.releaseWalSlot slot with | .ok s => s | .error _ => st1
          return (.error (IO.userError s!"LinuxReactor: WAL submit failed: {e}"), stRel)
        | .ok (bid, st2) =>
          if flushMode == 0 then
            return (.ok bid, st2)
          else
            let minC : UInt32 := if flushMode == 1 then 0 else if linkFsync then 2 else 1
            match ← LinuxM.exec drv.ring (st2.flushTick minC) with
            | .error e => return (.error (IO.userError s!"LinuxReactor: WAL flushTick failed: {e}"), st2)
            | .ok (_, st3) => return (.ok bid, st3)
  drv.walPendingBatchRef.set (some (bid, writeLen.toUInt64))
  return (bid, writeLen.toUInt64)

/-- Stage a WAL frame into the unified reactor's non-blocking group-commit accumulator
(`WalPipelineState.staged`). Rejects frames exceeding `drv.maxAsyncWalBytes` immediately so
an oversized frame can never stall `WalPipelineState.takeFitBatch`. -/
def LinuxReactorDriver.enqueueWalFrame (drv : LinuxReactorDriver) (reqId : UInt64)
    (frame : ByteArray) : IO Unit := do
  let maxBytes := drv.maxAsyncWalBytes
  if frame.size > maxBytes then
    throw (IO.userError s!"LinuxReactor: async WAL frame size {frame.size} exceeds maxAsyncWalBytes {maxBytes}")
  withState drv fun st =>
    return (.ok (), { st with wal := st.wal.enqueue reqId frame })

/-- Stage an array of byte chunks as one WAL frame into `WalPipelineState.staged`, rejecting
frames whose total length exceeds `drv.maxAsyncWalBytes`. -/
def LinuxReactorDriver.enqueueWalChunks (drv : LinuxReactorDriver) (reqId : UInt64)
    (chunks : Array ByteArray) : IO Unit := do
  let total := chunks.foldl (fun acc c => acc + c.size) 0
  let maxBytes := drv.maxAsyncWalBytes
  if total > maxBytes then
    throw (IO.userError s!"LinuxReactor: async WAL chunks size {total} exceeds maxAsyncWalBytes {maxBytes}")
  drv.enqueueWalFrame reqId (concatChunks chunks)

/-- Non-blocking dispatch of the next staged WAL group-commit batch (`≤ 1` chain in flight),
copying staged frames directly into `walRaw` without intermediate flat-buffer concatenation.
By default (`flushNow := false`), enqueues SQEs with **0 syscalls** so the subsequent
`pollEvent` or `waitWalCompletions` submits and awaits them in a single `io_uring_enter(2)`.
Pass `flushNow := true` to issue `flushTick 0` immediately. -/
def LinuxReactorDriver.dispatchStagedWal (drv : LinuxReactorDriver) (sync : Bool := true)
    (flushNow : Bool := false) : IO (Option UInt64) := do
  let maxBytes := maxWalSliceBytes drv
  let popped? ← withState drv fun st => do
    if !st.wal.canDispatch then
      return (.ok none, st)
    let (batch, rem) := WalPipelineState.takeFitBatch st.wal.staged maxBytes
    if batch.isEmpty then
      return (.ok none, st)
    return (.ok (some batch), { st with wal := { st.wal with staged := rem } })
  let some batch := popped? | return none
  let chunks := batch.toArray.map (·.frame)
  let totalBytes := chunks.foldl (fun acc c => acc + c.size) 0
  let reqIds := batch.map (·.reqId)
  let (bid, _) ← submitWalChunksAsync drv chunks totalBytes reqIds sync (if flushNow then 1 else 0)
  return some bid

/-- Drain all completed `WalBatchEvent`s harvested asynchronously during `pollEvent` ticks. -/
def LinuxReactorDriver.takeWalCompletions (drv : LinuxReactorDriver) : IO (Array WalBatchEvent) :=
  drv.walDoneRef.swap #[]

/-- Wait until at least one in-flight asynchronous WAL batch completes (or return immediately
if completions are already queued or no WAL batch is in flight), **without** calling
`transport.popEvent` so callers can execute clean drain barriers without replaying deferred
protocol events. -/
def LinuxReactorDriver.waitWalCompletions (drv : LinuxReactorDriver) : IO (Array WalBatchEvent) := do
  let mut ready ← drv.walDoneRef.get
  while ready.isEmpty do
    let hasWork ← withState drv fun st =>
      return (.ok (st.wal.inFlight?.isSome || st.engine.ring.pendingSubmit > 0), st)
    if !hasWork then
      break
    withState drv fun stW => do
      match ← LinuxM.exec drv.ring (stW.flushTick 1) with
      | .error e => return (.error (IO.userError s!"LinuxReactor: waitWalCompletions flushTick failed: {e}"), stW)
      | .ok (_, stW') => return (.ok (), stW')
    let _ ← reapReady drv
    ready ← drv.walDoneRef.get
  drv.takeWalCompletions

/-- Return `true` (and reset the flag) if the optional external `wakeFd?` fired since the last check. -/
def LinuxReactorDriver.takeWakeFired (drv : LinuxReactorDriver) : IO Bool :=
  drv.wakeFiredRef.swap false

private def commitWalSliceChunks (drv : LinuxReactorDriver) (chunks : Array ByteArray)
    (total : Nat) (sync : Bool) : IO Unit := do
  if total == 0 then return
  let (bid, _) ← submitWalChunksAsync drv chunks total [0] sync 2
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
      withState drv fun stW => do
        match ← LinuxM.exec drv.ring (stW.flushTick 1) with
        | .error e => return (.error (IO.userError s!"LinuxReactor: WAL wait flushTick failed: {e}"), stW)
        | .ok (_, stW') => return (.ok (), stW')
  -- Remove the synchronous batch completion from `walDoneRef` so async consumers never see duplicates
  drv.walDoneRef.modify fun arr => arr.filter fun ev =>
    match ev with
    | .committed bid' _ _ | .ioFailed bid' _ => bid' != bid
    | .stillPending => false
  match failReason? with
  | some reason => throw (IO.userError s!"LinuxReactor WAL I/O failure: {reason}")
  | none => pure ()

/-- Commit arbitrarily large WAL chunks through the unified ring's registered WAL DMA slab.
Copies chunks directly into `walRaw` without flat-buffer concatenation when `total ≤ maxAsyncWalBytes`.
In `O_DIRECT | O_DSYNC` mode, non-final slices are aligned to `blockSize` and every slice uses
`O_DSYNC` when `sync = true` so multi-slice writes are fully durable without mid-frame padding. -/
def LinuxReactorDriver.commitWalChunks (drv : LinuxReactorDriver) (chunks : Array ByteArray)
    (sync : Bool) : IO Nat := do
  let total := chunks.foldl (fun acc c => acc + c.size) 0
  if total == 0 then return 0
  let maxChunk := maxWalSliceBytes drv
  if total ≤ maxChunk then
    commitWalSliceChunks drv chunks total sync
    return total
  let flat := concatChunks chunks
  let directMode := drv.walDirectDsyncFd?.isSome
  let mut off : Nat := 0
  while off < flat.size do
    let nextOff := min (off + maxChunk) flat.size
    let slice := flat.extract off nextOff
    let isLast := nextOff == flat.size
    -- On O_DIRECT|O_DSYNC, O_DSYNC only guarantees durability for THAT write's byte range,
    -- so sync every slice; on buffered linked WRITE_FIXED -> FSYNC, a final fdatasync covers all slices.
    let sliceSync := if directMode then sync else (sync && isLast)
    commitWalSliceChunks drv #[slice] slice.size sliceSync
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
Returns `shutdownEventCode` (default `5`) on `SIGINT`/`SIGTERM`, `0` on timeout/wakeup/ready-WAL,
or the non-zero event code returned by `transport.popEvent`.
Avoids redundant `io_uring_enter(2)` syscalls when `pendingSubmit == 0` and returns immediately
if asynchronous WAL completions or an external `wakeFd?` wakeup are already pending. -/
def LinuxReactorDriver.pollEvent (drv : LinuxReactorDriver) (timeoutMs : UInt32)
    (shutdownEventCode : UInt8 := 5) : IO UInt8 := do
  if ← drv.shutdownRef.get then return shutdownEventCode
  drv.flushOutbound
  let queued ← drv.transport.popEvent
  if queued != 0 then
    flushIfPending drv
    return queued
  if !(← drv.walDoneRef.get).isEmpty || (← drv.wakeFiredRef.get) then
    flushIfPending drv
    return 0

  armTickTimeout drv timeoutMs
  withState drv fun st => do
    match ← LinuxM.exec drv.ring (st.flushTick 1) with
    | .ok (_, st') => return (.ok (), st')
    | .error e => return (.error (IO.userError s!"LinuxReactor: pollEvent flushTick(1) failed: {e}"), st)

  let _ ← reapReady drv
  if ← drv.shutdownRef.get then return shutdownEventCode
  drv.flushOutbound
  flushIfPending drv
  drv.transport.popEvent

/-- Cleanly close the unified `io_uring` reactor, closing the kernel `LinuxRing` **before**
unmapping `walRaw`, `txRaw`, and provided buffer rings so the kernel cancels and completes all
in-flight requests prior to DMA `munmap`. -/
def LinuxReactorDriver.close (drv : LinuxReactorDriver) : IO Unit := do
  if ← drv.closedRef.get then return
  drv.closedRef.set true
  let conns ← drv.connsRef.get
  for ce in conns do
    try Posix.closeFd ce.fd catch _ => pure ()
  drv.connsRef.set #[]
  try drv.transport.stop catch _ => pure ()
  try Posix.closeFd drv.listenFd catch _ => pure ()
  try Posix.closeFd drv.sigFd catch _ => pure ()
  let st ← drv.stateRef.get
  if st.isCleanForTeardown then
    try drv.ring.unregisterBuffers catch _ => pure ()
  -- Close the ring fd BEFORE unmapping DMA slabs / buffer rings so kernel tears down
  -- any armed `signalRead` / `acceptMultishot` / `tickTimeout` ops before `munmap`.
  drv.ring.close
  try RawBufferRing.destroy drv.ring.raw drv.clientBufRing catch _ => pure ()
  try RawBufferRing.destroy drv.ring.raw drv.peerBufRing catch _ => pure ()
  drv.walRaw.free
  drv.txRaw.free
  if let some fd := drv.walDirectNoSyncFd? then try Posix.closeFd fd catch _ => pure ()
  if let some fd := drv.walDirectDsyncFd? then try Posix.closeFd fd catch _ => pure ()
  try Posix.closeFd drv.walFd catch _ => pure ()

private def finishOpenReactor (host : String) (port : UInt16) (walPath : System.FilePath)
    (mkTransport : IO SansIoTransport) (directPad? : Option DirectPadSpec)
    (cfg : ReactorConfig) (wakeFd? : Option Int32) (ring : LinuxRing) (walRaw txRaw : RawRegion)
    (peerBufRing clientBufRing : RawBufferRing) : IO LinuxReactorDriver := do
  let mut listenFd? : Option Int32 := none
  let mut sigFd? : Option Int32 := none
  let mut walFd? : Option Int32 := none
  let mut walDirectDsyncFd? : Option Int32 := none
  let mut walDirectNoSyncFd? : Option Int32 := none
  let mut transport? : Option SansIoTransport := none
  try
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
      cfg, boundPort, ring, walRaw, txRaw, peerBufRing, clientBufRing,
      transport, listenFd, sigFd, wakeFd?, walFd,
      walDirectDsyncFd?, walDirectNoSyncFd?, directPad?,
      stateRef := ← IO.mkRef initState,
      connsRef := ← IO.mkRef #[],
      walOffsetRef := ← IO.mkRef initOffset,
      walAllocEndRef := ← IO.mkRef allocEnd,
      walPendingBatchRef := ← IO.mkRef none,
      walDoneRef := ← IO.mkRef #[],
      timeoutArmedRef := ← IO.mkRef false,
      acceptArmedRef := ← IO.mkRef false,
      wakeFiredRef := ← IO.mkRef false,
      shutdownRef := ← IO.mkRef false,
      closedRef := ← IO.mkRef false
    }
    armClientAccept drv
    armSignalRead drv
    if let some wfd := wakeFd? then
      armWakeRead drv wfd
    withState drv fun stA => do
      match ← LinuxM.exec ring (stA.flushTick 0) with
      | .ok (_, stA') => return (.ok (), stA')
      | .error e => return (.error (IO.userError s!"LinuxReactor: initial flushTick failed: {e}"), stA)
    return drv
  catch e =>
    if let some t := transport? then try t.stop catch _ => pure ()
    if let some fd := listenFd? then try Posix.closeFd fd catch _ => pure ()
    if let some fd := sigFd? then try Posix.closeFd fd catch _ => pure ()
    -- Close ring BEFORE unmapping DMA slabs / buffer rings
    ring.close
    try RawBufferRing.destroy ring.raw clientBufRing catch _ => pure ()
    try RawBufferRing.destroy ring.raw peerBufRing catch _ => pure ()
    txRaw.free
    walRaw.free
    if let some fd := walDirectNoSyncFd? then try Posix.closeFd fd catch _ => pure ()
    if let some fd := walDirectDsyncFd? then try Posix.closeFd fd catch _ => pure ()
    if let some fd := walFd? then try Posix.closeFd fd catch _ => pure ()
    throw e

/-- Open a unified Linux `lean-io-uring` `CoreEngine` network + WAL reactor listening on
`host:port` (`port = 0` picks an ephemeral port, exposed in `drv.boundPort`) and persisting WAL
frames to `walPath` on the **exact same `LinuxRing`**.
Pass `wakeFd? := some efd` to arm an `IORING_OP_READ` (8 bytes) on a caller-owned `eventfd`
so external peer/worker threads wake `pollEvent` immediately with zero poll-timeout latency. -/
def openStrict (host : String) (port : UInt16) (walPath : System.FilePath)
    (mkTransport : IO SansIoTransport) (directPad? : Option DirectPadSpec := none)
    (cfg : ReactorConfig := {}) (wakeFd? : Option Int32 := none) : IO LinuxReactorDriver := do
  Posix.ignoreSigpipe
  let ring ← openRingFast cfg.ringEntries
  let walRaw ← try RawRegion.alloc cfg.walSlotCount cfg.walSlotSize catch e =>
    ring.close; throw e
  try ring.registerBuffers walRaw catch e =>
    ring.close; walRaw.free; throw e
  let txRaw ← try RawRegion.alloc cfg.txSlotCount cfg.txSlotSize catch e =>
    try ring.unregisterBuffers catch _ => pure ()
    ring.close; walRaw.free; throw e
  let peerBufRing ← try RawBufferRing.create ring.raw cfg.peerBufEntries cfg.recvBufSize peerBgid catch e =>
    try ring.unregisterBuffers catch _ => pure ()
    ring.close; txRaw.free; walRaw.free; throw e
  let clientBufRing ← try RawBufferRing.create ring.raw cfg.clientBufEntries cfg.recvBufSize clientBgid catch e =>
    try ring.unregisterBuffers catch _ => pure ()
    ring.close
    try RawBufferRing.destroy ring.raw peerBufRing catch _ => pure ()
    txRaw.free; walRaw.free; throw e
  finishOpenReactor host port walPath mkTransport directPad? cfg wakeFd? ring walRaw txRaw peerBufRing clientBufRing

/-- Best-effort open returning `none` if `io_uring`, `IORING_REGISTER_BUFFERS`, or
`IORING_REGISTER_PBUF_RING` is unavailable on this OS/container (while still propagating genuine
bind, filesystem, or transport initialization errors). -/
def tryOpen (host : String) (port : UInt16) (walPath : System.FilePath)
    (mkTransport : IO SansIoTransport) (directPad? : Option DirectPadSpec := none)
    (cfg : ReactorConfig := {}) (wakeFd? : Option Int32 := none) : IO (Option LinuxReactorDriver) := do
  try Posix.ignoreSigpipe catch _ => return none
  let ring? : Option LinuxRing ← try some <$> openRingFast cfg.ringEntries catch _ => pure none
  let some ring := ring? | return none
  let walRaw? : Option RawRegion ← try some <$> RawRegion.alloc cfg.walSlotCount cfg.walSlotSize catch _ => pure none
  let some walRaw := walRaw? | do ring.close; return none
  let regOk : Bool ← try ring.registerBuffers walRaw; pure true catch _ => pure false
  if !regOk then
    ring.close; walRaw.free; return none
  let txRaw? : Option RawRegion ← try some <$> RawRegion.alloc cfg.txSlotCount cfg.txSlotSize catch _ => pure none
  let some txRaw := txRaw? | do
    try ring.unregisterBuffers catch _ => pure ()
    ring.close; walRaw.free; return none
  let peerBr? : Option RawBufferRing ←
    try some <$> RawBufferRing.create ring.raw cfg.peerBufEntries cfg.recvBufSize peerBgid catch _ => pure none
  let some peerBufRing := peerBr? | do
    try ring.unregisterBuffers catch _ => pure ()
    ring.close; txRaw.free; walRaw.free; return none
  let clientBr? : Option RawBufferRing ←
    try some <$> RawBufferRing.create ring.raw cfg.clientBufEntries cfg.recvBufSize clientBgid catch _ => pure none
  let some clientBufRing := clientBr? | do
    try ring.unregisterBuffers catch _ => pure ()
    ring.close
    try RawBufferRing.destroy ring.raw peerBufRing catch _ => pure ()
    txRaw.free; walRaw.free; return none
  some <$> finishOpenReactor host port walPath mkTransport directPad? cfg wakeFd? ring walRaw txRaw peerBufRing clientBufRing

end Uring.Daemon.LinuxReactor
