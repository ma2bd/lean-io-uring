/-
  Uring/Async.lean

  Interoperability bridge into Lean 4's native `IO.Promise` / `Task` scheduler
  (`Std.Internal.IO.Async` style).

  Architecture:
    - A single dedicated background `Task` (`IO.asTask .dedicated`) owns the `LinuxRing`
      exclusively, preserving strict SPSC ring discipline with zero locks on the ring itself.
    - Worker threads submit operations through a `Std.Mutex`-guarded MPSC inbox and wake the
      sleeping reactor immediately via a Linux `eventfd` registered with a persistent
      `IORING_OP_READ` on the ring (zero busy-polling!).
    - When a CQE completes, the reactor resolves the caller's `IO.Promise`, waking Lean's
      native `Task` scheduler seamlessly.
-/
import Std.Sync.Mutex
import Std.Async
import Std.Async.Select
import Uring.ABI
import Uring.FFI
import Uring.Region
import Uring.Core

namespace Uring

/-- Internal tagged request payload carried across threads to the dedicated `AsyncRing` thread. -/
private inductive AsyncReqKind where
  | raw     (op : CoreOp) (promise : IO.Promise (Except IO.Error RawCqe))
  | readFd  (fd : Int32) (maxLen : UInt32) (offset : UInt64)
            (promise : IO.Promise (Except IO.Error ByteArray))
  | writeFd (fd : Int32) (data : ByteArray) (offset : UInt64)
            (promise : IO.Promise (Except IO.Error Nat))
  | sleepMs (ms : UInt64) (promise : IO.Promise (Except IO.Error Unit))

private def AsyncReqKind.resolveCanceled : AsyncReqKind → IO Unit
  | .raw _ p     => p.resolve (.ok { userData := 0, res := -Int32.ofInt Errno.ecanceled.toNat, flags := 0 })
  | .readFd _ _ _ p => p.resolve (.error (IO.userError "io_uring AsyncRing read cancelled"))
  | .writeFd _ _ _ p => p.resolve (.error (IO.userError "io_uring AsyncRing write cancelled"))
  | .sleepMs _ p => p.resolve (.error (IO.userError "io_uring AsyncRing sleep cancelled"))

private def AsyncReqKind.resolveError (e : IO.Error) : AsyncReqKind → IO Unit
  | .raw _ p        => p.resolve (.error e)
  | .readFd _ _ _ p => p.resolve (.error e)
  | .writeFd _ _ _ p => p.resolve (.error e)
  | .sleepMs _ p    => p.resolve (.error e)

/-- Pending cross-thread request handed to the dedicated `AsyncRing` reactor thread. -/
private structure AsyncReq where
  reqId : UInt64
  kind  : AsyncReqKind

private structure AsyncInbox where
  nextId        : UInt64 := 1
  reqs          : Array AsyncReq := #[]
  cancelIds     : Array UInt64 := #[]
  shutdown      : Bool := false
  cancelOnClose : Bool := false

/--
  Thread-safe asynchronous `io_uring` handle bridging into Lean 4's `IO.Promise` / `Task`
  scheduler via a dedicated SPSC reactor thread + `eventfd` wakeup and an internal
  reactor-owned pinned `RegionPool` (zero raw pointers required for managed ops).
-/
structure AsyncRing where
  private mk ::
  private inbox      : Std.Mutex AsyncInbox
  private wakeFd     : Int32
  private workerTask : Task (Except IO.Error Unit)

namespace AsyncRing

private inductive EntryKind where
  | wakeup
  | cancelNoop
  | rawReq   (reqId : UInt64) (promise : IO.Promise (Except IO.Error RawCqe))
  | readReq  (reqId : UInt64) (slot : SlotId) (promise : IO.Promise (Except IO.Error ByteArray))
  | writeReq (reqId : UInt64) (slot : SlotId) (promise : IO.Promise (Except IO.Error Nat))
  | sleepReq (reqId : UInt64) (slot : SlotId) (promise : IO.Promise (Except IO.Error Unit))

private def encodeTimespecLE (nanos : UInt64) : ByteArray := Id.run do
  let sec := nanos / 1000000000
  let nsec := nanos % 1000000000
  let mut bs := ByteArray.emptyWithCapacity 16
  for i in [:8] do
    bs := bs.push (sec >>> UInt64.ofNat (i * 8)).toUInt8
  for i in [:8] do
    bs := bs.push (nsec >>> UInt64.ofNat (i * 8)).toUInt8
  return bs

/--
  Start a dedicated SPSC `io_uring` reactor thread bridged via `eventfd`, with an internal
  pinned buffer pool (`bufferSlots × bufferSize`) for safe buffer-owning async operations
  and cancellable `Std.Async.Selector`s.
-/
def start (entries : UInt32 := 64) (bufferSlots : UInt32 := 16) (bufferSize : UInt32 := 65536) :
    IO AsyncRing := do
  -- Guarantee at least 4 SQ entries (≥ 8 CQ entries) so wakeup + cancel slots never starve user ops.
  let ringEntries : UInt32 := if entries < 4 then 4 else entries
  let poolSlots : UInt32 := if bufferSlots < 1 then 1 else bufferSlots
  let poolSlotSz : UInt32 := if bufferSize < 64 then 64 else bufferSize
  let wakeFd ← Posix.eventfdCreate
  let inbox ← Std.Mutex.new ({} : AsyncInbox)

  let loopTask ← IO.asTask (prio := .dedicated) do
    let failInbox (e : IO.Error) : IO Unit := do
      let stranded ← inbox.atomically do
        let s ← get
        set { s with shutdown := true, reqs := #[], cancelIds := #[] }
        return s.reqs
      for req in stranded do
        req.kind.resolveError e

    let ring ← try
      LinuxRing.openRing ringEntries
    catch e =>
      failInbox e
      try Posix.closeFd wakeFd catch _ => pure ()
      throw e
    let wakePoolInit ← try
      RegionPool.create 1 64
    catch e =>
      failInbox e
      ring.close
      try Posix.closeFd wakeFd catch _ => pure ()
      throw e
    let some (wakeSlot, wakePool1) := wakePoolInit.alloc
      | do
        let err := IO.userError "AsyncRing: failed to allocate eventfd slot"
        failInbox err
        wakePoolInit.destroy
        ring.close
        try Posix.closeFd wakeFd catch _ => pure ()
        throw err
    let ioPoolInit ← try
      RegionPool.create poolSlots poolSlotSz
    catch e =>
      failInbox e
      if let .ok p' := wakePool1.release wakeSlot then p'.destroy
      ring.close
      try Posix.closeFd wakeFd catch _ => pure ()
      throw e
    let mut wakePool := wakePool1
    let mut ioPool := ioPoolInit
    let wakeAddr ← wakePool.slotAddr wakeSlot
    let pendingRef : IO.Ref (Array AsyncReq) ← IO.mkRef #[]
    let activeRef : IO.Ref (Array (UInt64 × UInt64 × (IO.Error → IO Unit))) ← IO.mkRef #[]

    try
      let mut eng ← LinuxM.exec ring (CoreEngine.init (α := EntryKind))
      -- Reserve 2 CQ admission slots for the persistent wakeup read and async cancels
      -- so user traffic can never deadlock cancellation or wakeup delivery.
      let userLimit : Nat := if eng.ring.cqGeometry.cap > 2 then eng.ring.cqGeometry.cap - 2 else 1
      let mut wakeArmed := false
      let mut shuttingDown := false
      let mut cancelOnClose := false
      let mut cancelIssuedOnClose := false
      let mut pendingCancels : Array UInt64 := #[]

      while !shuttingDown || !(← pendingRef.get).isEmpty || !pendingCancels.isEmpty || eng.inFlightCount > 0 do
        -- 1. Arm persistent eventfd read so we wake immediately on cross-thread submits/cancels
        if !shuttingDown && !wakeArmed && eng.inFlightCount < eng.ring.cqGeometry.cap then
          if eng.ring.cachedSqFree == 0 then
            match ← LinuxM.exec ring (eng.flush 0) with
            | .ok (_, eng') => eng := eng'
            | .error e => throw (IO.userError s!"AsyncRing wakeup flush failed: {e}")
          match ← LinuxM.exec ring (eng.submitOp (.read wakeFd wakeAddr 8 0) .wakeup (some wakeSlot)) with
          | .ok (tok, eng') =>
            eng := eng'
            match wakePool.markInFlight wakeSlot tok with
            | .ok p' => wakePool := p'
            | .error e => throw (IO.userError e)
            wakeArmed := true
          | .error e => throw (IO.userError s!"AsyncRing arm wakeup failed: {e}")

        -- 2. Drain MPSC inbox (requests, cancellations, shutdown flag) from Lean worker threads
        let (batch, cids, reqShutdown, reqCancelOnClose) ← inbox.atomically do
          let s ← get
          set { s with reqs := #[], cancelIds := #[] }
          return (s.reqs, s.cancelIds, s.shutdown, s.cancelOnClose)
        if reqShutdown then shuttingDown := true
        if reqCancelOnClose then cancelOnClose := true
        let mut pendingReqs ← pendingRef.get
        let mut activeById ← activeRef.get
        if !batch.isEmpty then
          pendingReqs := pendingReqs ++ batch

        -- Process explicit cancellation requests (e.g. from `Selectable.one` losers)
        for cid in cids do
          let mut foundPending := false
          let mut kept : Array AsyncReq := #[]
          for r in pendingReqs do
            if r.reqId == cid then
              foundPending := true
              r.kind.resolveCanceled
            else
              kept := kept.push r
          pendingReqs := kept
          if !foundPending then
            for (rid, tok, _) in activeById do
              if rid == cid && !pendingCancels.contains tok then
                pendingCancels := pendingCancels.push tok

        -- On forced cancel-shutdown, cancel all pending and active user ops immediately
        if shuttingDown && cancelOnClose && !cancelIssuedOnClose then
          cancelIssuedOnClose := true
          for r in pendingReqs do
            r.kind.resolveCanceled
          pendingReqs := #[]
          for (_, tok, _) in activeById do
            if !pendingCancels.contains tok then
              pendingCancels := pendingCancels.push tok

        -- 3. Issue pending `IORING_OP_ASYNC_CANCEL` SQEs while CQ capacity allows
        let mut remCancels : Array UInt64 := #[]
        for tok in pendingCancels do
          if eng.inFlightCount ≥ eng.ring.cqGeometry.cap then
            remCancels := remCancels.push tok
          else
            match eng.table.lookup tok with
            | none => pure () -- already completed
            | some entry =>
              if !entry.cancelling then
                if eng.ring.cachedSqFree == 0 then
                  match ← LinuxM.exec ring (eng.flush 0) with
                  | .ok (_, eng') => eng := eng'
                  | .error e => throw (IO.userError s!"AsyncRing cancel flush failed: {e}")
                match ← LinuxM.exec ring (eng.submitCancel tok .cancelNoop) with
                | .ok (_, eng') =>
                  eng := eng'
                  if let some bs := entry.bufferSlot then
                    if let .ok p' := ioPool.markCancelling bs tok then
                      ioPool := p'
                | .error _ => pure ()
        pendingCancels := remCancels

        -- 4. Drain `pendingReqs` into the SQ ring with CQ admission & buffer-pool backpressure
        let mut submittedIdx : Nat := 0
        while submittedIdx < pendingReqs.size &&
              activeById.size < userLimit &&
              eng.inFlightCount + 1 < eng.ring.cqGeometry.cap do
          let some req := pendingReqs[submittedIdx]?
            | break
          if eng.ring.cachedSqFree == 0 then
            match ← LinuxM.exec ring (eng.flush 0) with
            | .ok (_, eng') => eng := eng'
            | .error e =>
              req.kind.resolveError (IO.userError e)
              submittedIdx := submittedIdx + 1
              continue
          match req.kind with
          | .raw op prom =>
            match ← LinuxM.exec ring (eng.submitOp op (.rawReq req.reqId prom)) with
            | .ok (tok, eng') =>
              eng := eng'
              activeById := activeById.push (req.reqId, tok, fun e => prom.resolve (.error e))
            | .error e =>
              prom.resolve (.error (IO.userError e))
            submittedIdx := submittedIdx + 1
          | .readFd fd maxLen offset prom =>
            match ioPool.alloc with
            | none => break -- wait for a pinned buffer slot to free on CQE reap
            | some (slot, ioPool1) =>
              let addr ← ioPool1.slotAddr slot
              let reqLen := min maxLen poolSlotSz
              match ← LinuxM.exec ring (eng.submitOp (.read fd addr reqLen offset)
                  (.readReq req.reqId slot prom) (some slot)) with
              | .ok (tok, eng') =>
                match ioPool1.markInFlight slot tok with
                | .ok ioPool2 =>
                  ioPool := ioPool2
                  eng := eng'
                  activeById := activeById.push (req.reqId, tok, fun e => prom.resolve (.error e))
                | .error e =>
                  eng := eng'
                  prom.resolve (.error (IO.userError e))
              | .error e =>
                if let .ok pRel := ioPool1.release slot then ioPool := pRel
                prom.resolve (.error (IO.userError e))
              submittedIdx := submittedIdx + 1
          | .writeFd fd data offset prom =>
            if data.size > poolSlotSz.toNat then
              prom.resolve (.error (IO.userError s!"AsyncRing.writeAsync: payload {data.size}B exceeds slot size {poolSlotSz}B"))
              submittedIdx := submittedIdx + 1
            else
              match ioPool.alloc with
              | none => break
              | some (slot, ioPool1) =>
                match ← ioPool1.writeBytes slot data 0 with
                | .error e =>
                  if let .ok pRel := ioPool1.release slot then ioPool := pRel
                  prom.resolve (.error (IO.userError e))
                | .ok () =>
                  let addr ← ioPool1.slotAddr slot
                  match ← LinuxM.exec ring (eng.submitOp (.write fd addr data.size.toUInt32 offset)
                      (.writeReq req.reqId slot prom) (some slot)) with
                  | .ok (tok, eng') =>
                    match ioPool1.markInFlight slot tok with
                    | .ok ioPool2 =>
                      ioPool := ioPool2
                      eng := eng'
                      activeById := activeById.push (req.reqId, tok, fun e => prom.resolve (.error e))
                    | .error e =>
                      eng := eng'
                      prom.resolve (.error (IO.userError e))
                  | .error e =>
                    if let .ok pRel := ioPool1.release slot then ioPool := pRel
                    prom.resolve (.error (IO.userError e))
                submittedIdx := submittedIdx + 1
          | .sleepMs ms prom =>
            match ioPool.alloc with
            | none => break
            | some (slot, ioPool1) =>
              match ← ioPool1.writeBytes slot (encodeTimespecLE (ms * 1000000)) 0 with
              | .error e =>
                if let .ok pRel := ioPool1.release slot then ioPool := pRel
                prom.resolve (.error (IO.userError e))
              | .ok () =>
                let addr ← ioPool1.slotAddr slot
                match ← LinuxM.exec ring (eng.submitOp (.timeout addr 0 0)
                    (.sleepReq req.reqId slot prom) (some slot)) with
                | .ok (tok, eng') =>
                  match ioPool1.markInFlight slot tok with
                  | .ok ioPool2 =>
                    ioPool := ioPool2
                    eng := eng'
                    activeById := activeById.push (req.reqId, tok, fun e => prom.resolve (.error e))
                  | .error e =>
                    eng := eng'
                    prom.resolve (.error (IO.userError e))
                | .error e =>
                  if let .ok pRel := ioPool1.release slot then ioPool := pRel
                  prom.resolve (.error (IO.userError e))
              submittedIdx := submittedIdx + 1
        if submittedIdx > 0 then
          pendingReqs := pendingReqs.extract submittedIdx pendingReqs.size
        pendingRef.set pendingReqs
        activeRef.set activeById

        -- 5. If shutting down and only wakeup is left, signal eventfd so the read drains cleanly
        if shuttingDown && wakeArmed && pendingReqs.isEmpty && pendingCancels.isEmpty &&
           activeById.isEmpty && eng.inFlightCount == 1 then
          Posix.eventfdSignal wakeFd

        -- 6. Flush and wait for completions when work is pending or in flight
        if !shuttingDown || !pendingReqs.isEmpty || !pendingCancels.isEmpty || eng.inFlightCount > 0 then
          match ← LinuxM.exec ring (eng.flush 1) with
          | .error e => throw (IO.userError s!"AsyncRing flush failed: {e}")
          | .ok (_, eng1) =>
            match ← LinuxM.exec ring eng1.reapAll with
            | .error e => throw (IO.userError s!"AsyncRing reapAll failed: {e}")
            | .ok (comps, eng2) =>
              eng := eng2
              for c in comps do
                match c.entry.payload with
                | .wakeup =>
                  match wakePool.reclaimFromKernel wakeSlot c.token with
                  | .ok p' => wakePool := p'
                  | .error e => throw (IO.userError e)
                  wakeArmed := false
                | .cancelNoop => pure ()
                | .rawReq rid prom =>
                  if !c.cqe.hasMore then
                    activeById := activeById.filter (·.1 != rid)
                  prom.resolve (.ok c.cqe)
                | .readReq rid slot prom =>
                  activeById := activeById.filter (·.1 != rid)
                  match ioPool.reclaimFromKernel slot c.token with
                  | .error e => prom.resolve (.error (IO.userError e))
                  | .ok p1 =>
                    if c.cqe.isOk then
                      let n := c.cqe.res.toNatClampNeg
                      let bytesRes ←
                        if n == 0 then pure (.ok ByteArray.empty)
                        else p1.readBytes slot (UInt32.ofNat n) 0
                      if let .ok p2 := p1.release slot then ioPool := p2 else ioPool := p1
                      match bytesRes with
                      | .ok bs   => prom.resolve (.ok bs)
                      | .error e => prom.resolve (.error (IO.userError e))
                    else
                      if let .ok p2 := p1.release slot then ioPool := p2 else ioPool := p1
                      prom.resolve (.error (IO.userError s!"AsyncRing.read failed with res={c.cqe.res}"))
                | .writeReq rid slot prom =>
                  activeById := activeById.filter (·.1 != rid)
                  match ioPool.reclaimFromKernel slot c.token with
                  | .error e => prom.resolve (.error (IO.userError e))
                  | .ok p1 =>
                    if let .ok p2 := p1.release slot then ioPool := p2 else ioPool := p1
                    if c.cqe.isOk then
                      prom.resolve (.ok c.cqe.res.toNatClampNeg)
                    else
                      prom.resolve (.error (IO.userError s!"AsyncRing.write failed with res={c.cqe.res}"))
                | .sleepReq rid slot prom =>
                  activeById := activeById.filter (·.1 != rid)
                  match ioPool.reclaimFromKernel slot c.token with
                  | .error e => prom.resolve (.error (IO.userError e))
                  | .ok p1 =>
                    if let .ok p2 := p1.release slot then ioPool := p2 else ioPool := p1
                    if c.cqe.errno? == some Errno.etime || c.cqe.isOk then
                      prom.resolve (.ok ())
                    else
                      prom.resolve (.error (IO.userError s!"AsyncRing.sleep failed with res={c.cqe.res}"))
              activeRef.set activeById
    finally
      -- Mark inbox shut down and resolve any stranded promises so callers never hang on loop error
      let stopErr := IO.userError "AsyncRing reactor stopped"
      let strandedInbox ← inbox.atomically do
        let s ← get
        set { s with shutdown := true, reqs := #[], cancelIds := #[] }
        return s.reqs
      for req in strandedInbox do
        req.kind.resolveError stopErr
      for req in (← pendingRef.get) do
        req.kind.resolveError stopErr
      for (_, _, resolveErr) in (← activeRef.get) do
        resolveErr stopErr
      if ioPool.state.inFlightCount == 0 then
        try ioPool.destroy catch _ => pure ()
      if let .ok p' := wakePool.release wakeSlot then
        p'.destroy
      ring.close
      try Posix.closeFd wakeFd catch _ => pure ()

  return ⟨inbox, wakeFd, loopTask⟩

/-- Enqueue a tagged request into the MPSC inbox and wake the reactor thread. -/
private def enqueueReq (ar : AsyncRing) (kind : AsyncReqKind) : IO UInt64 := do
  let (rid, closed) ← ar.inbox.atomically do
    let s ← get
    if s.shutdown then
      return (0, true)
    else
      let rid := s.nextId
      set { s with nextId := rid + 1, reqs := s.reqs.push { reqId := rid, kind := kind } }
      return (rid, false)
  if closed then
    kind.resolveError (IO.userError "AsyncRing is shutting down")
  else
    Posix.eventfdSignal ar.wakeFd
  return rid

/-- Submit a `CoreOp` and return both its cancellation request ID and completion `IO.Promise`. -/
private def submitPromiseWithId (ar : AsyncRing) (op : CoreOp) :
    IO (UInt64 × IO.Promise (Except IO.Error RawCqe)) := do
  let prom ← IO.Promise.new
  let rid ← ar.enqueueReq (.raw op prom)
  return (rid, prom)

/-- Request asynchronous cancellation (`IORING_OP_ASYNC_CANCEL`) of a previously submitted request ID. -/
private def cancelRequest (ar : AsyncRing) (reqId : UInt64) : IO Unit := do
  if reqId == 0 then return
  ar.inbox.atomically do
    modify fun s => { s with cancelIds := s.cancelIds.push reqId }
  try Posix.eventfdSignal ar.wakeFd catch _ => pure ()

/--
  Submit any `CoreOp` from any Lean thread and receive an `IO.Promise` (convertible
  to a native `Task` via `prom.result!`) that resolves when the kernel CQE completes.
-/
def submitPromise (ar : AsyncRing) (op : CoreOp) : IO (IO.Promise (Except IO.Error RawCqe)) := do
  let (_, prom) ← ar.submitPromiseWithId op
  return prom

/-- Submit any `CoreOp` and return a Lean `Task (Except IO.Error RawCqe)`. -/
def submitTask (ar : AsyncRing) (op : CoreOp) : IO (Task (Except IO.Error RawCqe)) := do
  let prom ← ar.submitPromise op
  return prom.result?.map fun
    | some r => r
    | none   => .error (IO.userError "AsyncRing promise dropped before resolution")

/--
  Submit any `CoreOp` inside Lean 4's upstream `Std.Async.Async` monad, enabling full
  interoperability with `Std.Async.Async.concurrently`, `race`, `background`, and `await`.
-/
def submitAsync (ar : AsyncRing) (op : CoreOp) : Std.Async.Async RawCqe :=
  Std.Async.Async.ofPromise (ar.submitPromise op)

/--
  Submit any `CoreOp` inside `Std.Async.Async`, throwing an `IO.Error` if the kernel CQE
  reports a negative `-errno` result and returning the non-negative `res` otherwise.
-/
def submitCheckedAsync (ar : AsyncRing) (op : CoreOp) : Std.Async.Async Int32 := do
  let cqe ← ar.submitAsync op
  if cqe.isOk then
    return cqe.res
  else
    throw (IO.userError s!"io_uring AsyncRing op failed with res={cqe.res}")

/--
  Safe, buffer-owning asynchronous read (`IORING_OP_READ`) from `fd` inside `Std.Async.Async`.
  `AsyncRing` owns the pinned DMA buffer internally and reclaims it only after the kernel CQE
  completes—no raw memory addresses or manual `RegionPool` lifecycle required.
-/
def readAsync (ar : AsyncRing) (fd : Int32) (maxLen : UInt32) (offset : UInt64 := 0) :
    Std.Async.Async ByteArray :=
  Std.Async.Async.ofPromise do
    let prom ← IO.Promise.new
    let _ ← ar.enqueueReq (.readFd fd maxLen offset prom)
    return prom

/--
  Safe, buffer-owning asynchronous write (`IORING_OP_WRITE`) to `fd` inside `Std.Async.Async`.
  Returns the number of bytes written (up to the ring's configured `bufferSize`).
-/
def writeAsync (ar : AsyncRing) (fd : Int32) (data : ByteArray) (offset : UInt64 := 0) :
    Std.Async.Async Nat :=
  Std.Async.Async.ofPromise do
    let prom ← IO.Promise.new
    let _ ← ar.enqueueReq (.writeFd fd data offset prom)
    return prom

/--
  Safe, buffer-owning asynchronous sleep (`IORING_OP_TIMEOUT`) inside `Std.Async.Async`.
-/
def sleepAsync (ar : AsyncRing) (ms : UInt64) : Std.Async.Async Unit :=
  Std.Async.Async.ofPromise do
    let prom ← IO.Promise.new
    let _ ← ar.enqueueReq (.sleepMs ms prom)
    return prom

private inductive SelectorState where
  | idle
  | registered (reqId : UInt64)
  | unregistered

private def mkManagedSelector (ar : AsyncRing)
    (submit : IO (UInt64 × IO.Promise (Except IO.Error α))) : IO (Std.Async.Selector α) := do
  let stateRef : IO.Ref SelectorState ← IO.mkRef .idle
  return {
    tryFn := pure none
    registerFn := fun waiter => do
      let (rid, prom) ← submit
      let alreadyUnreg ← stateRef.modifyGet fun
        | .unregistered => (true, .unregistered)
        | _             => (false, .registered rid)
      if alreadyUnreg then
        ar.cancelRequest rid
      discard <| IO.mapTask (t := prom.result?) fun res? => do
        let res : Except IO.Error α :=
          match res? with
          | some r => r
          | none   => .error (IO.userError "AsyncRing selector promise dropped")
        waiter.race (pure ()) fun p => p.resolve res
    unregisterFn := do
      let rid? ← stateRef.modifyGet fun
        | .registered rid => (some rid, .unregistered)
        | _               => (none, .unregistered)
      if let some rid := rid? then
        ar.cancelRequest rid
  }

/--
  Create a cancellable `Std.Async.Selector RawCqe` for an `io_uring` operation, allowing
  `io_uring` completions to participate in `Std.Async.Selectable.one` alongside
  `Std.Async.TCP` and `Std.Async.Sleep` timers. If another branch wins the select,
  `unregisterFn` issues `IORING_OP_ASYNC_CANCEL` for the losing `io_uring` request.
  Note: For operations reading/writing memory buffers, prefer `readSelector` so `AsyncRing`
  owns the pinned DMA buffer safely across cancellation!
-/
def selector (ar : AsyncRing) (op : CoreOp) : IO (Std.Async.Selector RawCqe) :=
  ar.mkManagedSelector (ar.submitPromiseWithId op)

/--
  Create a safe, buffer-owning cancellable `Std.Async.Selector ByteArray` reading up to `maxLen`
  bytes from `fd`. If another branch of `Selectable.one` wins, `unregisterFn` issues
  `IORING_OP_ASYNC_CANCEL` while `AsyncRing` keeps the pinned DMA buffer safely locked until
  the kernel delivers the `-ECANCELED` CQE (zero UAF risk!).
-/
def readSelector (ar : AsyncRing) (fd : Int32) (maxLen : UInt32) (offset : UInt64 := 0) :
    IO (Std.Async.Selector ByteArray) :=
  ar.mkManagedSelector do
    let prom ← IO.Promise.new
    let rid ← ar.enqueueReq (.readFd fd maxLen offset prom)
    return (rid, prom)

/--
  Create a safe, buffer-owning cancellable `Std.Async.Selector Unit` backed by `IORING_OP_TIMEOUT`.
-/
def sleepSelector (ar : AsyncRing) (ms : UInt64) : IO (Std.Async.Selector Unit) :=
  ar.mkManagedSelector do
    let prom ← IO.Promise.new
    let rid ← ar.enqueueReq (.sleepMs ms prom)
    return (rid, prom)

/--
  Gracefully shut down the background reactor thread, draining all in-flight requests.
  Pass `cancelInFlight := true` to actively cancel any still-pending or blocking ops via
  `IORING_OP_ASYNC_CANCEL` before closing the ring.
-/
def shutdown (ar : AsyncRing) (cancelInFlight : Bool := false) : IO Unit := do
  ar.inbox.atomically do
    modify fun s =>
      { s with
        shutdown := true
        cancelOnClose := s.cancelOnClose || cancelInFlight }
  Posix.eventfdSignal ar.wakeFd
  match ar.workerTask.get with
  | .ok () => pure ()
  | .error e => throw e

end AsyncRing

end Uring
