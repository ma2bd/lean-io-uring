import Uring.Core
import Uring.RegionState

/-!
# Pure Sans-I/O Unified `io_uring` Daemon Network + WAL Reactor (`Uring/Daemon/Reactor.lean`)

Layer 2 pure, zero-`IO`, zero-FFI unified reactor driving `Uring.CoreEngine` + `Uring.RegionState`
directly (Layer 1 of `lean-io-uring`, no CPS fibers) over any `[Monad m] [Uring.RingMem m]`.

Implements all five production daemon invariants directly in the verified Layer 2 state machine:
1. **Isolated peer vs. client buffer groups (`peerBgid = 0`, `clientBgid = 1`) & two isolated
   DMA slabs (`walRegion` registered via `IORING_REGISTER_BUFFERS` exclusively for WAL
   `WRITE_FIXED`, and `txRegion` for socket TX / connect / timeout / signalfd):** external client
   traffic bursts can *never* exhaust peer recv buffers or starve WAL DMA slots.
2. **`MSG_NOSIGNAL` (`Uring.MsgFlags.nosignal`) on every `CoreOp.send`** and
   **`IORING_FSYNC_DATASYNC` (`Uring.FsyncFlags.datasync`)** on every WAL linked `fsync`.
3. **Bounded per-connection `recvMultishot` backpressure (`ConnBackpressure`):** tracks buffered
   inbound bytes per connection with explicit high/low watermarks (`256 KiB` / `64 KiB`).
4. **Single-ring ticks (`IORING_OP_TIMEOUT`) + graceful shutdown (`signalfd` read) +
   client/peer networking + WAL commits** harvested and flushed in one `CoreEngine` tick.
5. **Overlapped group-commit WAL pipelining (`WalPipelineState`):** allows at most **1**
   WAL chain in flight while newly decoded writes accumulate in `staged`, with FIFO + adversarial
   LIFO CQE handling and sticky `-EIO` fail-closed poisoning.
-/

namespace Uring.Daemon.Reactor

open Uring

/-! ### 1. Isolation Constants & Operation Tags -/

/-- Dedicated provided buffer-ring group ID for consensus/peer traffic (isolated from clients). -/
def peerBgid : UInt16 := 0

/-- Dedicated provided buffer-ring group ID for external client traffic. -/
def clientBgid : UInt16 := 1

/-- Default high watermark (256 KiB) pausing per-connection `recvMultishot` re-arm. -/
def defaultRecvHighWater : Nat := 262144

/-- Default low watermark (64 KiB) resuming per-connection `recvMultishot`. -/
def defaultRecvLowWater : Nat := 65536

/-- Tag classifying every in-flight SQE tracked by the unified `CoreEngine`. -/
inductive ReactorOpTag where
  /-- Multishot `IORING_OP_ACCEPT` on the client listener. -/
  | acceptClient
  /-- Multishot `IORING_OP_ACCEPT` on the peer listener. -/
  | acceptPeer
  /-- Multishot `IORING_OP_RECV` (`IOSQE_BUFFER_SELECT`, `bgid = clientBgid`) on client `connId`. -/
  | recvClient (connId : UInt64) (fd : Int32)
  /-- Multishot `IORING_OP_RECV` (`IOSQE_BUFFER_SELECT`, `bgid = peerBgid`) on peer `peerId`. -/
  | recvPeer (peerId : UInt64) (fd : Int32)
  /-- `IORING_OP_SEND` (`MsgFlags.nosignal`) flushing TX slab `slot` to `fd`. -/
  | sendSock (isPeer : Bool) (connId : UInt64) (fd : Int32) (slot : SlotId)
  /-- Async `IORING_OP_CONNECT` to a peer address stored in `slot`. -/
  | connectPeer (peerId : UInt64) (fd : Int32) (slot : SlotId)
  /-- `IORING_OP_TIMEOUT` driving periodic consensus/heartbeat/lease ticks. -/
  | tickTimeout (slot : SlotId)
  /-- `IORING_OP_READ` on shutdown eventfd/signalfd for graceful `SIGINT`/`SIGTERM` shutdown. -/
  | signalRead (slot : SlotId)
  /-- `IORING_OP_READ` (8 bytes) on an optional caller-supplied external wakeup `eventfd`. -/
  | wakeRead (slot : SlotId)
  /-- `IORING_OP_WRITE_FIXED` (`IOSQE_IO_LINK` or single-SQE `O_DIRECT|O_DSYNC`) for batch `batchId`. -/
  | walWrite (batchId : UInt64) (slot : SlotId)
  /-- Linked `IORING_OP_FSYNC` (`FsyncFlags.datasync`) for group-commit batch `batchId`. -/
  | walFsync (batchId : UInt64)
  /-- `IORING_OP_CLOSE` asynchronously retiring a closed socket descriptor. -/
  | closeFd (fd : Int32)
  deriving DecidableEq, Inhabited

/-! ### 2. Bounded Per-Connection `recvMultishot` Backpressure -/

/-- Bounded inbound backpressure tracker for one TCP connection (`client` or `peer`). -/
structure ConnBackpressure where
  /-- Current unconsumed inbound byte backlog buffered for this connection. -/
  bufferedBytes : Nat := 0
  /-- High watermark at which `recvMultishot` is paused on termination. -/
  highWater     : Nat := defaultRecvHighWater
  /-- Low watermark at which a paused connection becomes eligible to re-arm `recvMultishot`. -/
  lowWater      : Nat := defaultRecvLowWater
  /-- True while a `recvMultishot` SQE is actively armed in the kernel. -/
  recvArmed     : Bool := false
  /-- True once paused due to `bufferedBytes ≥ highWater` or transient `-ENOBUFS`. -/
  paused        : Bool := false
  deriving DecidableEq

namespace ConnBackpressure

/-- Record `n` newly received bytes; if `hasMore = false` (multishot ended or `-ENOBUFS`),
mark `recvArmed := false` and pause if `bufferedBytes ≥ highWater`. -/
def onRecv (bp : ConnBackpressure) (n : Nat) (hasMore : Bool) : ConnBackpressure :=
  let nextBuf := bp.bufferedBytes + n
  let overHigh := nextBuf ≥ bp.highWater
  { bp with
    bufferedBytes := nextBuf
    recvArmed := hasMore
    paused := bp.paused || overHigh }

/-- Record `n` bytes consumed/drained; clears `paused` once `bufferedBytes ≤ lowWater`. -/
def onDrain (bp : ConnBackpressure) (n : Nat) : ConnBackpressure :=
  let nextBuf := bp.bufferedBytes - n
  { bp with
    bufferedBytes := nextBuf
    paused := if nextBuf ≤ bp.lowWater then false else bp.paused }

/-- Whether the reactor should re-arm `recvMultishot` for this connection right now. -/
@[inline] def needsRearm (bp : ConnBackpressure) : Bool :=
  !bp.recvArmed && !bp.paused && bp.bufferedBytes ≤ bp.lowWater

/-- Mark `recvMultishot` armed in the kernel. -/
@[inline] def markArmed (bp : ConnBackpressure) : ConnBackpressure :=
  { bp with recvArmed := true, paused := false }

end ConnBackpressure

/-! ### 3. Overlapped Group-Commit WAL Pipeline (≤ 1 In-Flight Chain) -/

/-- One staged WAL frame waiting for the next group-commit `WRITE_FIXED` batch. -/
structure StagedWalItem where
  /-- Caller correlation ID (e.g. client stream ID or consensus log index). -/
  reqId : UInt64
  /-- Encoded WAL frame bytes. -/
  frame : ByteArray
  deriving DecidableEq

/-- Tracking state for the single currently in-flight WAL `WRITE_FIXED [→ FSYNC]` chain. -/
structure InFlightWalBatch where
  /-- Monotonic group-commit batch sequence ID. -/
  batchId       : UInt64
  /-- Pinned WAL slot `< walSlotCount` loaned to kernel DMA. -/
  slot          : SlotId
  /-- Generational `user_data` token for the `WRITE_FIXED` SQE. -/
  writeTok      : UInt64
  /-- Optional generational `user_data` token for the linked `FSYNC` SQE (`some` iff `sync = true`). -/
  fsyncTok?     : Option UInt64
  /-- Exact byte count expected from `writeFixed`'s CQE `res`. -/
  expectedBytes : UInt32
  /-- Correlation IDs committed when this batch finishes cleanly. -/
  reqIds        : List UInt64
  /-- Result observed for `writeFixed` CQE (`none` until reaped). -/
  writeRes?     : Option Int32 := none
  /-- Result observed for linked `fsync` CQE (`none` until reaped). -/
  fsyncRes?     : Option Int32 := none
  deriving DecidableEq

/-- Outcome when a WAL CQE lands on the unified `CoreEngine`. -/
inductive WalBatchEvent where
  /-- Still waiting for the second CQE of the linked `WRITE_FIXED → FSYNC` pair. -/
  | stillPending
  /-- All expected CQEs completed cleanly (`written == expectedBytes`, `fsync ≥ 0`); `reqIds` are durable! -/
  | committed (batchId : UInt64) (written : UInt32) (reqIds : List UInt64)
  /-- Kernel reported negative `errno` (`-EIO`, `-ENOSPC`, `-ECANCELED`) or short write: poison fail-closed! -/
  | ioFailed (batchId : UInt64) (reason : String)
  deriving DecidableEq

/-- Pure WAL group-commit pipeline state enforcing **at most 1** WAL chain in flight while
accumulating newly arriving writes in `staged`. -/
structure WalPipelineState where
  /-- Next monotonic group-commit batch ID. -/
  nextBatchId : UInt64 := 1
  /-- Single in-flight WAL batch (`none` = ready to launch next staged batch immediately). -/
  inFlight?   : Option InFlightWalBatch := none
  /-- Newly decoded writes accumulated while `inFlight?.isSome` (FIFO order). -/
  staged      : List StagedWalItem := []
  /-- Sticky fail-closed poisoning reason if any WAL CQE ever failed. -/
  poisoned?   : Option String := none
  deriving DecidableEq

namespace WalPipelineState

/-- Stage a new WAL write request into the group-commit accumulator (no-op if poisoned). -/
def enqueue (wp : WalPipelineState) (reqId : UInt64) (frame : ByteArray) : WalPipelineState :=
  if wp.poisoned?.isSome then wp
  else { wp with staged := wp.staged ++ [{ reqId, frame }] }

/-- Whether a new group-commit batch can be dispatched right now (healthy, idle, non-empty). -/
@[inline] def canDispatch (wp : WalPipelineState) : Bool :=
  wp.poisoned?.isNone && wp.inFlight?.isNone && !wp.staged.isEmpty

/-- Pop the maximal prefix of `staged` whose combined byte length fits in `maxBytes`. -/
def takeFitBatch (items : List StagedWalItem) (maxBytes : Nat) :
    List StagedWalItem × List StagedWalItem :=
  let rec go (rem : List StagedWalItem) (acc : List StagedWalItem) (accBytes : Nat) :
      List StagedWalItem × List StagedWalItem :=
    match rem with
    | [] => (acc.reverse, [])
    | x :: xs =>
      if accBytes + x.frame.size ≤ maxBytes then
        go xs (x :: acc) (accBytes + x.frame.size)
      else
        (acc.reverse, x :: xs)
  go items [] 0

/-- Record a `writeFixed` or `fsync` CQE result for the in-flight batch (handles both FIFO and
adversarial LIFO CQE arrival order!), returning `(event, updatedPipeline)`.
Rejects unrecognized tokens and preserves sticky poisoning fail-closed. -/
def onWalCqe (wp : WalPipelineState) (tok : UInt64) (res : Int32) :
    WalBatchEvent × WalPipelineState :=
  match wp.inFlight? with
  | none => (.ioFailed 0 s!"unexpected WAL CQE with no in-flight batch (tok={tok})",
             { wp with poisoned? := wp.poisoned?.orElse fun _ => some "unexpected WAL CQE with no in-flight batch" })
  | some b =>
    if tok != b.writeTok && b.fsyncTok? != some tok then
      let msg := s!"WAL batch {b.batchId}: unexpected CQE token={tok}"
      (.ioFailed b.batchId msg, { wp with poisoned? := wp.poisoned?.orElse fun _ => some msg })
    else
      let b1 :=
        if tok == b.writeTok then { b with writeRes? := some res }
        else { b with fsyncRes? := some res }
      let bothDone : Bool :=
        b1.writeRes?.isSome && (b1.fsyncTok?.isNone || b1.fsyncRes?.isSome)
      if !bothDone then
        (.stillPending, { wp with inFlight? := some b1 })
      else
        match wp.poisoned? with
        | some prevReason =>
          (.ioFailed b1.batchId prevReason, { wp with inFlight? := none })
        | none =>
          match b1.writeRes? with
          | none =>
            let msg := s!"WAL batch {b1.batchId}: missing writeFixed CQE"
            (.ioFailed b1.batchId msg, { wp with inFlight? := none, poisoned? := some msg })
          | some wRes =>
            if wRes < 0 then
              let msg := s!"WAL batch {b1.batchId} writeFixed errno={wRes}"
              (.ioFailed b1.batchId msg, { wp with inFlight? := none, poisoned? := some msg })
            else if wRes != b1.expectedBytes.toInt32 then
              let msg := s!"WAL batch {b1.batchId} short write {wRes}/{b1.expectedBytes}"
              (.ioFailed b1.batchId msg, { wp with inFlight? := none, poisoned? := some msg })
            else
              match b1.fsyncTok? with
              | none =>
                (.committed b1.batchId b1.expectedBytes b1.reqIds, { wp with inFlight? := none })
              | some _ =>
                match b1.fsyncRes? with
                | none =>
                  let msg := s!"WAL batch {b1.batchId}: missing linked fsync CQE"
                  (.ioFailed b1.batchId msg, { wp with inFlight? := none, poisoned? := some msg })
                | some fRes =>
                  if fRes < 0 then
                    let msg := s!"WAL batch {b1.batchId} fsync errno={fRes}"
                    (.ioFailed b1.batchId msg, { wp with inFlight? := none, poisoned? := some msg })
                  else
                    (.committed b1.batchId b1.expectedBytes b1.reqIds, { wp with inFlight? := none })

end WalPipelineState

/-! ### 4. Isolated WAL + TX DMA Slabs & Unified `CoreEngine` Reactor State -/

/-- Pure userspace state of the unified Linux `io_uring` network + WAL reactor.

**Structural anti-starvation DMA isolation:**
- `walRegion` (registered via `IORING_REGISTER_BUFFERS`) is reserved **exclusively** for WAL
  `IORING_OP_WRITE_FIXED` chains.
- `txRegion` (page-aligned pinned arena, no `RLIMIT_MEMLOCK` pressure) is used for socket TX
  (`IORING_OP_SEND`), `IORING_OP_CONNECT`, `IORING_OP_TIMEOUT` timespecs, and `signalfd` reads. -/
structure UringReactorState where
  /-- Single unified verified SPSC ring engine (`CoreEngine`) for all network + WAL + timer ops. -/
  engine        : CoreEngine ReactorOpTag
  /-- Registered fixed-buffer DMA slab (`IORING_REGISTER_BUFFERS`) reserved exclusively for WAL. -/
  walRegion     : RegionState
  /-- Separate pinned DMA slab for socket TX, peer connect, timeout timespec, and signalfd reads. -/
  txRegion      : RegionState
  /-- Overlapped WAL group-commit pipeline state (≤ 1 chain in flight). -/
  wal           : WalPipelineState := {}
  /-- Whether graceful shutdown was requested via `signalfd` (`SIGINT`/`SIGTERM`). -/
  shutdownReq   : Bool := false

namespace UringReactorState

/-- Initialize a unified `UringReactorState` on any `[RingMem m]` backend. -/
def init {m : Type → Type} [Monad m] [RingMem m]
    (walSlots txSlots : Nat) (walSlotSize txSlotSize : UInt32) (registered : Bool := true) :
    m UringReactorState := do
  let eng ← CoreEngine.init (α := ReactorOpTag)
  return {
    engine := eng
    walRegion := RegionState.init walSlots walSlotSize registered
    txRegion := RegionState.init txSlots txSlotSize false
  }

/-- Whether all kernel-owned WAL and TX DMA buffers and in-flight SQEs are drained. -/
@[inline] def isCleanForTeardown (st : UringReactorState) : Bool :=
  st.walRegion.inFlightCount == 0 && st.txRegion.inFlightCount == 0 && st.engine.inFlightCount == 0

/-- Allocate a WAL-reserved DMA slot from `walRegion` (`free → userOwned`). -/
def allocWalSlot (st : UringReactorState) : Except String (SlotId × UringReactorState) :=
  match st.walRegion.alloc with
  | none => .error "UringReactor: WAL DMA slab exhausted"
  | some (s, reg') => .ok (s, { st with walRegion := reg' })

/-- Release a `userOwned` WAL slot back to `walRegion`. -/
def releaseWalSlot (st : UringReactorState) (s : SlotId) : Except String UringReactorState :=
  (st.walRegion.release s).map fun reg' => { st with walRegion := reg' }

/-- Allocate a network/timer/signal DMA slot from `txRegion` (`free → userOwned`).
Never touches `walRegion`! -/
def allocTxSlot (st : UringReactorState) : Except String (SlotId × UringReactorState) :=
  match st.txRegion.alloc with
  | none => .error "UringReactor: TX DMA slab exhausted"
  | some (s, reg') => .ok (s, { st with txRegion := reg' })

/-- Release a `userOwned` TX slot back to `txRegion`. -/
def releaseTxSlot (st : UringReactorState) (s : SlotId) : Except String UringReactorState :=
  (st.txRegion.release s).map fun reg' => { st with txRegion := reg' }

/-! ### 5. Unified SQE Submission Helpers (All Zero-Syscall Until `flushTick`) -/

/-- Enqueue multishot `IORING_OP_ACCEPT` on the client or peer listening socket. -/
def submitAcceptMultishot {m : Type → Type} [Monad m] [RingMem m]
    (st : UringReactorState) (listenFd : Int32) (isPeer : Bool) :
    m (Except String (UInt64 × UringReactorState)) := do
  let tag := if isPeer then ReactorOpTag.acceptPeer else ReactorOpTag.acceptClient
  let op : CoreOp := .accept listenFd 0 AcceptFlags.multishot.toUInt16
  match ← st.engine.submitOp op tag none SqeFlags.none with
  | .error e => return .error e
  | .ok (tok, eng') => return .ok (tok, { st with engine := eng' })

/-- Enqueue multishot `IORING_OP_RECV` selecting buffers from the isolated peer (`bgid = 0`)
or client (`bgid = 1`) provided buffer ring. -/
def submitRecvMultishot {m : Type → Type} [Monad m] [RingMem m]
    (st : UringReactorState) (isPeer : Bool) (connId : UInt64) (fd : Int32) :
    m (Except String (UInt64 × UringReactorState)) := do
  let bgid := if isPeer then peerBgid else clientBgid
  let tag := if isPeer then ReactorOpTag.recvPeer connId fd else ReactorOpTag.recvClient connId fd
  let op : CoreOp := .recvMultishot fd bgid 0
  match ← st.engine.submitOp op tag none SqeFlags.none with
  | .error e => return .error e
  | .ok (tok, eng') => return .ok (tok, { st with engine := eng' })

/-- Enqueue `IORING_OP_SEND` with `MsgFlags.nosignal` (`MSG_NOSIGNAL`) from a `userOwned` TX
slot in `txRegion`, transitioning `slot` to `kernelInFlight`. -/
def submitSendNoSignal {m : Type → Type} [Monad m] [RingMem m]
    (st : UringReactorState) (isPeer : Bool) (connId : UInt64) (fd : Int32)
    (slot : SlotId) (slotAddr : UInt64) (len : UInt32) :
    m (Except String (UInt64 × UringReactorState)) := do
  let op : CoreOp := .send fd slotAddr len MsgFlags.nosignal
  let tag := ReactorOpTag.sendSock isPeer connId fd slot
  match ← st.engine.submitOp op tag (some slot) SqeFlags.none with
  | .error e => return .error e
  | .ok (tok, eng') =>
    match st.txRegion.markInFlight slot tok with
    | .error e => return .error e
    | .ok reg' => return .ok (tok, { st with engine := eng', txRegion := reg' })

/-- Enqueue `IORING_OP_CONNECT` to a peer `sockaddr` stored in `txRegion` `slot`. -/
def submitConnectPeer {m : Type → Type} [Monad m] [RingMem m]
    (st : UringReactorState) (peerId : UInt64) (fd : Int32)
    (slot : SlotId) (sockaddrAddr : UInt64) (sockaddrLen : UInt32) :
    m (Except String (UInt64 × UringReactorState)) := do
  let op : CoreOp := .connect fd sockaddrAddr sockaddrLen
  let tag := ReactorOpTag.connectPeer peerId fd slot
  match ← st.engine.submitOp op tag (some slot) SqeFlags.none with
  | .error e => return .error e
  | .ok (tok, eng') =>
    match st.txRegion.markInFlight slot tok with
    | .error e => return .error e
    | .ok reg' => return .ok (tok, { st with engine := eng', txRegion := reg' })

/-- Enqueue `IORING_OP_TIMEOUT` using a 16-byte `__kernel_timespec` written into `txRegion` `slot`. -/
def submitTickTimeout {m : Type → Type} [Monad m] [RingMem m]
    (st : UringReactorState) (slot : SlotId) (tsAddr : UInt64) :
    m (Except String (UInt64 × UringReactorState)) := do
  let op : CoreOp := .timeout tsAddr 0 0
  let tag := ReactorOpTag.tickTimeout slot
  match ← st.engine.submitOp op tag (some slot) SqeFlags.none with
  | .error e => return .error e
  | .ok (tok, eng') =>
    match st.txRegion.markInFlight slot tok with
    | .error e => return .error e
    | .ok reg' => return .ok (tok, { st with engine := eng', txRegion := reg' })

/-- Enqueue `IORING_OP_READ` (128 bytes; accepts both 8B `eventfd` and 128B `signalfd_siginfo`)
into `txRegion` `slot` for graceful `SIGINT`/`SIGTERM` shutdown on the same ring. -/
def submitSignalRead {m : Type → Type} [Monad m] [RingMem m]
    (st : UringReactorState) (sigFd : Int32) (slot : SlotId) (bufAddr : UInt64) :
    m (Except String (UInt64 × UringReactorState)) := do
  let op : CoreOp := .read sigFd bufAddr 128 0
  let tag := ReactorOpTag.signalRead slot
  match ← st.engine.submitOp op tag (some slot) SqeFlags.none with
  | .error e => return .error e
  | .ok (tok, eng') =>
    match st.txRegion.markInFlight slot tok with
    | .error e => return .error e
    | .ok reg' => return .ok (tok, { st with engine := eng', txRegion := reg' })

/-- Enqueue `IORING_OP_READ` (8 bytes) on an optional caller-supplied external wakeup `eventfd`
into `txRegion` `slot` so peer/worker threads wake the reactor immediately with zero poll delay. -/
def submitWakeRead {m : Type → Type} [Monad m] [RingMem m]
    (st : UringReactorState) (wakeFd : Int32) (slot : SlotId) (bufAddr : UInt64) :
    m (Except String (UInt64 × UringReactorState)) := do
  let op : CoreOp := .read wakeFd bufAddr 8 0
  let tag := ReactorOpTag.wakeRead slot
  match ← st.engine.submitOp op tag (some slot) SqeFlags.none with
  | .error e => return .error e
  | .ok (tok, eng') =>
    match st.txRegion.markInFlight slot tok with
    | .error e => return .error e
    | .ok reg' => return .ok (tok, { st with engine := eng', txRegion := reg' })

/-- Enqueue `IORING_OP_CLOSE` to close a socket asynchronously on the ring. -/
def submitCloseFd {m : Type → Type} [Monad m] [RingMem m]
    (st : UringReactorState) (fd : Int32) :
    m (Except String (UInt64 × UringReactorState)) := do
  match ← st.engine.submitOp (.close fd) (.closeFd fd) none SqeFlags.none with
  | .error e => return .error e
  | .ok (tok, eng') => return .ok (tok, { st with engine := eng' })

/-- Enqueue the next WAL group-commit batch (`IORING_OP_WRITE_FIXED [IOSQE_IO_LINK]` +
optional `IORING_OP_FSYNC [FsyncFlags.datasync]`) from `walRegion` WITHOUT blocking.
Enforces **at most 1 WAL chain in flight** (`st.wal.inFlight?.isNone`) and refuses if poisoned. -/
def submitLinkedWalBatch {m : Type → Type} [Monad m] [RingMem m]
    (st : UringReactorState) (walFd : Int32) (slot : SlotId) (slotAddr : UInt64)
    (batchBytes : UInt32) (offset : UInt64) (reqIds : List UInt64) (sync : Bool) :
    m (Except String (UInt64 × UringReactorState)) := do
  if st.wal.poisoned?.isSome then
    return .error "UringReactor: WAL pipeline is poisoned (fail-closed)"
  if st.wal.inFlight?.isSome then
    return .error "UringReactor: WAL linked chain already in flight (max 1)"
  let bid := st.wal.nextBatchId
  let writeFlags := if sync then SqeFlags.ioLink else SqeFlags.none
  let writeOp : CoreOp := .writeFixed walFd slot.index.toUInt16 slotAddr batchBytes offset
  match ← st.engine.submitOp writeOp (.walWrite bid slot) (some slot) writeFlags with
  | .error e => return .error e
  | .ok (wTok, eng1) =>
    match st.walRegion.markInFlight slot wTok with
    | .error e => return .error e
    | .ok reg1 =>
      let (fTok?, eng2) ←
        if sync then
          let fsyncOp : CoreOp := .fsync walFd FsyncFlags.datasync
          match ← eng1.submitOp fsyncOp (.walFsync bid) none SqeFlags.none with
          | .error e => return .error e
          | .ok (fTok, eng2) => pure (some fTok, eng2)
        else
          pure (none, eng1)
      let inflight : InFlightWalBatch := {
        batchId := bid
        slot := slot
        writeTok := wTok
        fsyncTok? := fTok?
        expectedBytes := batchBytes
        reqIds := reqIds
      }
      let wal' : WalPipelineState := {
        st.wal with
        nextBatchId := bid + 1
        inFlight? := some inflight
      }
      return .ok (bid, { st with engine := eng2, walRegion := reg1, wal := wal' })

/-- Flush ALL queued network, timer, signalfd, and WAL SQEs in a **single `io_uring_enter(2)`**. -/
def flushTick {m : Type → Type} [Monad m] [RingMem m]
    (st : UringReactorState) (minComplete : UInt32 := 1) :
    m (Except String (UInt32 × UringReactorState)) := do
  match ← st.engine.flush minComplete false with
  | .error e => return .error e
  | .ok (n, eng') => return .ok (n, { st with engine := eng' })

/-- Harvest one completion from the unified ring, reclaiming & releasing any pinned WAL or TX
DMA slot and updating `wal` / `shutdownReq` state. Returns `none` when the CQ is empty. -/
def reapOneEvent {m : Type → Type} [Monad m] [RingMem m]
    (st : UringReactorState) :
    m (Except String (Option (CompletedOp ReactorOpTag × Option WalBatchEvent × UringReactorState))) := do
  match ← st.engine.reapOne with
  | .error e => return .error e
  | .ok none => return .ok none
  | .ok (some (comp, eng')) =>
    let st1 := { st with engine := eng' }
    match comp.entry.payload with
    | .walWrite _ slot =>
      match st1.walRegion.reclaimFromKernel slot comp.token with
      | .error e => return .error e
      | .ok reg1 =>
        match reg1.release slot with
        | .error e => return .error e
        | .ok reg2 =>
          let (wev, wal') := st1.wal.onWalCqe comp.token comp.cqe.res
          return .ok (some (comp, some wev, { st1 with walRegion := reg2, wal := wal' }))
    | .walFsync _ =>
      let (wev, wal') := st1.wal.onWalCqe comp.token comp.cqe.res
      return .ok (some (comp, some wev, { st1 with wal := wal' }))
    | .signalRead slot =>
      match st1.txRegion.reclaimFromKernel slot comp.token with
      | .error e => return .error e
      | .ok reg1 =>
        match reg1.release slot with
        | .error e => return .error e
        | .ok reg2 =>
          let shut := st1.shutdownReq || comp.cqe.res ≥ 0
          return .ok (some (comp, none, { st1 with txRegion := reg2, shutdownReq := shut }))
    | .sendSock _ _ _ slot | .connectPeer _ _ slot | .tickTimeout slot | .wakeRead slot =>
      match st1.txRegion.reclaimFromKernel slot comp.token with
      | .error e => return .error e
      | .ok reg1 =>
        match reg1.release slot with
        | .error e => return .error e
        | .ok reg2 =>
          return .ok (some (comp, none, { st1 with txRegion := reg2 }))
    | _ =>
      return .ok (some (comp, none, st1))

/-- Linear-ownership variant of `reapOneEvent`: always returns the updated `UringReactorState`
(even when the CQ is empty) using `CoreEngine.reapOneLinear`, keeping Perceus `RC = 1` on
`engine.table.slots` with zero array copying in `reapTickLoop`. -/
def reapOneEventLinear {m : Type → Type} [Monad m] [RingMem m]
    (st : UringReactorState) :
    m (Except String (Option (CompletedOp ReactorOpTag × Option WalBatchEvent) × UringReactorState)) := do
  let ⟨engine, walRegion, txRegion, wal, shutdownReq⟩ := st
  match ← engine.reapOneLinear with
  | .error e => return .error e
  | .ok (none, eng') =>
    return .ok (none, { engine := eng', walRegion, txRegion, wal, shutdownReq })
  | .ok (some comp, eng') =>
    match comp.entry.payload with
    | .walWrite _ slot =>
      match walRegion.reclaimFromKernel slot comp.token with
      | .error e => return .error e
      | .ok reg1 =>
        match reg1.release slot with
        | .error e => return .error e
        | .ok reg2 =>
          let (wev, wal') := wal.onWalCqe comp.token comp.cqe.res
          return .ok (some (comp, some wev),
            { engine := eng', walRegion := reg2, txRegion, wal := wal', shutdownReq })
    | .walFsync _ =>
      let (wev, wal') := wal.onWalCqe comp.token comp.cqe.res
      return .ok (some (comp, some wev),
        { engine := eng', walRegion, txRegion, wal := wal', shutdownReq })
    | .signalRead slot =>
      match txRegion.reclaimFromKernel slot comp.token with
      | .error e => return .error e
      | .ok reg1 =>
        match reg1.release slot with
        | .error e => return .error e
        | .ok reg2 =>
          let shut := shutdownReq || comp.cqe.res ≥ 0
          return .ok (some (comp, none),
            { engine := eng', walRegion, txRegion := reg2, wal, shutdownReq := shut })
    | .sendSock _ _ _ slot | .connectPeer _ _ slot | .tickTimeout slot | .wakeRead slot =>
      match txRegion.reclaimFromKernel slot comp.token with
      | .error e => return .error e
      | .ok reg1 =>
        match reg1.release slot with
        | .error e => return .error e
        | .ok reg2 =>
          return .ok (some (comp, none),
            { engine := eng', walRegion, txRegion := reg2, wal, shutdownReq })
    | _ =>
      return .ok (some (comp, none),
        { engine := eng', walRegion, txRegion, wal, shutdownReq })

/-- Bounded drain of all currently ready CQEs in one reactor tick (Perceus-linear: zero `table.slots` copies). -/
def reapTickLoop {m : Type → Type} [Monad m] [RingMem m] :
    Nat → UringReactorState → List (CompletedOp ReactorOpTag × Option WalBatchEvent) →
    m (Except String (List (CompletedOp ReactorOpTag × Option WalBatchEvent) × UringReactorState))
  | 0, st, acc => return .ok (acc.reverse, st)
  | fuel + 1, st, acc => do
    match ← st.reapOneEventLinear with
    | .error e => return .error e
    | .ok (none, st') => return .ok (acc.reverse, st')
    | .ok (some (comp, wev?), st') =>
      reapTickLoop fuel st' ((comp, wev?) :: acc)

/-- Zero-size dummy reactor state used with `IO.Ref.swap` in Layer 4 so the `IO.Ref` never
retains a second reference (`RC = 2`) to `engine.table.slots` during mutations. -/
def emptyDummy : UringReactorState :=
  let g : RingGeometry := ⟨1, by omega, by omega⟩
  { engine := { ring := { sqGeometry := g, cqGeometry := g }, table := InFlightTable.init 0 }
    walRegion := RegionState.init 0 0 false
    txRegion := RegionState.init 0 0 false }

end UringReactorState

end Uring.Daemon.Reactor
