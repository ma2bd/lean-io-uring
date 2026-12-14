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

/-- Pending cross-thread request handed to the dedicated `AsyncRing` reactor thread. -/
private structure AsyncReq where
  reqId   : UInt64
  op      : CoreOp
  promise : IO.Promise (Except IO.Error RawCqe)

private structure AsyncInbox where
  nextId        : UInt64 := 1
  reqs          : Array AsyncReq := #[]
  cancelIds     : Array UInt64 := #[]
  shutdown      : Bool := false
  cancelOnClose : Bool := false

/--
  Thread-safe asynchronous `io_uring` handle bridging into Lean 4's `IO.Promise` / `Task`
  scheduler via a dedicated SPSC reactor thread + `eventfd` wakeup.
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
  | userReq (reqId : UInt64) (promise : IO.Promise (Except IO.Error RawCqe))

private def canceledCqe : RawCqe :=
  { userData := 0, res := -Int32.ofInt Errno.ecanceled.toNat, flags := 0 }

/-- Start a dedicated SPSC `io_uring` reactor thread bridged via `eventfd`. -/
def start (entries : UInt32 := 64) : IO AsyncRing := do
  -- Guarantee at least 4 SQ entries (≥ 8 CQ entries) so wakeup + cancel slots never starve user ops.
  let ringEntries : UInt32 := if entries < 4 then 4 else entries
  let wakeFd ← Posix.eventfdCreate
  let inbox ← Std.Mutex.new ({} : AsyncInbox)

  let loopTask ← IO.asTask (prio := .dedicated) do
    let ring ← try
      LinuxRing.openRing ringEntries
    catch e =>
      let stranded ← inbox.atomically do
        let s ← get
        set { s with shutdown := true, reqs := #[] }
        return s.reqs
      for req in stranded do
        req.promise.resolve (.error e)
      try Posix.closeFd wakeFd catch _ => pure ()
      throw e
    let wakePoolInit ← try
      RegionPool.create 1 64
    catch e =>
      let stranded ← inbox.atomically do
        let s ← get
        set { s with shutdown := true, reqs := #[] }
        return s.reqs
      for req in stranded do
        req.promise.resolve (.error e)
      ring.close
      try Posix.closeFd wakeFd catch _ => pure ()
      throw e
    let some (wakeSlot, wakePool1) := wakePoolInit.alloc
      | do
        let err := IO.userError "AsyncRing: failed to allocate eventfd slot"
        let stranded ← inbox.atomically do
          let s ← get
          set { s with shutdown := true, reqs := #[] }
          return s.reqs
        for req in stranded do
          req.promise.resolve (.error err)
        wakePoolInit.destroy
        ring.close
        try Posix.closeFd wakeFd catch _ => pure ()
        throw err
    let mut wakePool := wakePool1
    let wakeAddr ← wakePool.slotAddr wakeSlot
    let pendingRef : IO.Ref (Array AsyncReq) ← IO.mkRef #[]
    let activeRef : IO.Ref (Array (UInt64 × UInt64 × IO.Promise (Except IO.Error RawCqe))) ← IO.mkRef #[]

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
              r.promise.resolve (.ok canceledCqe)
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
            r.promise.resolve (.ok canceledCqe)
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
                | .ok (_, eng') => eng := eng'
                | .error _ => pure ()
        pendingCancels := remCancels

        -- 4. Drain `pendingReqs` into the SQ ring with CQ admission backpressure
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
              req.promise.resolve (.error (IO.userError e))
              submittedIdx := submittedIdx + 1
              continue
          match ← LinuxM.exec ring (eng.submitOp req.op (.userReq req.reqId req.promise)) with
          | .ok (tok, eng') =>
            eng := eng'
            activeById := activeById.push (req.reqId, tok, req.promise)
          | .error e =>
            req.promise.resolve (.error (IO.userError e))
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
                | .userReq rid prom =>
                  if !c.cqe.hasMore then
                    activeById := activeById.filter (·.1 != rid)
                  prom.resolve (.ok c.cqe)
              activeRef.set activeById
    finally
      -- Mark inbox shut down and resolve any stranded promises so callers never hang on loop error
      let stopErr := IO.userError "AsyncRing reactor stopped"
      let strandedInbox ← inbox.atomically do
        let s ← get
        set { s with shutdown := true, reqs := #[], cancelIds := #[] }
        return s.reqs
      for req in strandedInbox do
        req.promise.resolve (.error stopErr)
      for req in (← pendingRef.get) do
        req.promise.resolve (.error stopErr)
      for (_, _, prom) in (← activeRef.get) do
        prom.resolve (.error stopErr)
      if let .ok p' := wakePool.release wakeSlot then
        p'.destroy
      ring.close
      try Posix.closeFd wakeFd catch _ => pure ()

  return ⟨inbox, wakeFd, loopTask⟩

/-- Submit a `CoreOp` and return both its cancellation request ID and completion `IO.Promise`. -/
private def submitPromiseWithId (ar : AsyncRing) (op : CoreOp) :
    IO (UInt64 × IO.Promise (Except IO.Error RawCqe)) := do
  let prom ← IO.Promise.new
  let (rid, closed) ← ar.inbox.atomically do
    let s ← get
    if s.shutdown then
      return (0, true)
    else
      let rid := s.nextId
      set { s with nextId := rid + 1, reqs := s.reqs.push { reqId := rid, op := op, promise := prom } }
      return (rid, false)
  if closed then
    prom.resolve (.error (IO.userError "AsyncRing is shutting down"))
  else
    Posix.eventfdSignal ar.wakeFd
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

private inductive SelectorState where
  | idle
  | registered (reqId : UInt64)
  | unregistered

/--
  Create a cancellable `Std.Async.Selector RawCqe` for an `io_uring` operation, allowing
  `io_uring` completions to participate in `Std.Async.Selectable.one` alongside
  `Std.Async.TCP` and `Std.Async.Sleep` timers. If another branch wins the select,
  `unregisterFn` issues `IORING_OP_ASYNC_CANCEL` for the losing `io_uring` request.
-/
def selector (ar : AsyncRing) (op : CoreOp) : IO (Std.Async.Selector RawCqe) := do
  let stateRef : IO.Ref SelectorState ← IO.mkRef .idle
  return {
    tryFn := pure none
    registerFn := fun waiter => do
      let (rid, prom) ← ar.submitPromiseWithId op
      let alreadyUnreg ← stateRef.modifyGet fun
        | .unregistered => (true, .unregistered)
        | _             => (false, .registered rid)
      if alreadyUnreg then
        ar.cancelRequest rid
      discard <| IO.mapTask (t := prom.result?) fun res? => do
        let res : Except IO.Error RawCqe :=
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
