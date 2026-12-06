/-
  Uring/Runtime.lean

  Single-Domain SPSC Cooperative Fiber Reactor (`Reactor`), CPS Fiber Monad (`UringM`),
  and Eio-inspired Structured Concurrency Scopes (`Switch`).

  Key properties:
    - Strictly single-threaded SPSC per `LinuxRing` (zero mutexes on the hot path).
    - Automatic submission batching: runnable fibers enqueue SQEs into the SQ ring;
      a single `io_uring_enter` flushes the entire batch when the ready queue drains.
    - Backpressure on pinned buffer slots: `withSlot` suspends if all `RegionPool`
      slots are checked out and resumes immediately when another fiber releases a slot.
    - Structured concurrency (`Switch.run`): on exit (normal or exception), cancels
      any in-flight ops registered on the switch via `IORING_OP_ASYNC_CANCEL`, waits
      for all forked fibers to finish, and runs resource release hooks (e.g., async close).
-/
import Uring.ABI
import Uring.RingMem
import Uring.FFI
import Uring.Region
import Uring.Core

namespace Uring

/-- Internal mutable state of a single-domain SPSC `io_uring` reactor. -/
structure ReactorState where
  eng            : CoreEngine (RawCqe → IO Unit)
  pool           : RegionPool
  readyQueue     : Array (IO Unit) := #[]
  slotWaiters    : Array (SlotId → IO Unit) := #[]
  submitWaiters  : Array (IO Unit) := #[]

/-- Handle to the single-domain SPSC reactor running on the current OS thread. -/
structure Reactor where
  ring  : LinuxRing
  state : IO.Ref ReactorState

/--
  Cooperative fiber monad running over a single-domain `Reactor`.
  Uses continuation-passing style with explicit `Except IO.Error` error handling:
  every `awaitOp` / `yield` returns to the reactor loop, bounding stack depth to O(1)
  across arbitrarily long I/O loops.
-/
structure UringM (α : Type) where
  runK : Reactor → (Except IO.Error α → IO Unit) → IO Unit

instance : Monad UringM where
  pure a := ⟨fun _ k => k (.ok a)⟩
  bind ma f := ⟨fun r k =>
    ma.runK r fun
      | .ok a    => (f a).runK r k
      | .error e => k (.error e)⟩

instance : MonadLift IO UringM where
  monadLift act := ⟨fun _ k => do
    try
      let a ← act
      k (.ok a)
    catch e =>
      k (.error e)⟩

instance : MonadExcept IO.Error UringM where
  throw e := ⟨fun _ k => k (.error e)⟩
  tryCatch ma handler := ⟨fun r k =>
    ma.runK r fun
      | .ok a    => k (.ok a)
      | .error e => (handler e).runK r k⟩

namespace Reactor

/-- Enqueue a runnable continuation on the reactor's ready queue. -/
def enqueueReady (r : Reactor) (act : IO Unit) : IO Unit :=
  r.state.modify fun st => { st with readyQueue := st.readyQueue.push act }

/-- Pop and run all currently runnable fiber steps (returning how many ran). -/
private def drainReady (r : Reactor) : IO Nat := do
  let mut total := 0
  let mut more := true
  while more do
    let batch ← r.state.modifyGet fun st =>
      (st.readyQueue, { st with readyQueue := #[] })
    if batch.isEmpty then
      more := false
    else
      for step in batch do
        step
        total := total + 1
  return total

/-- Allocate a pinned buffer slot immediately, or suspend until another fiber releases one. -/
def acquireSlot (r : Reactor) (k : SlotId → IO Unit) : IO Unit := do
  let allocated? ← r.state.modifyGet fun st =>
    match st.pool.alloc with
    | some (s, pool') => (some s, { st with pool := pool' })
    | none => (none, { st with slotWaiters := st.slotWaiters.push k })
  if let some s := allocated? then
    k s

/-- Release a `userOwned` pinned buffer slot, waking the oldest waiting fiber if any. -/
def releaseSlot (r : Reactor) (s : SlotId) : IO Unit := do
  let woken? ← r.state.modifyGet fun st =>
    if st.slotWaiters.size > 0 then
      -- Hand the already-`userOwned` slot directly to the next waiting fiber!
      let nextK := st.slotWaiters[0]!
      let rest := st.slotWaiters.extract 1 st.slotWaiters.size
      (some nextK, { st with slotWaiters := rest })
    else
      match st.pool.release s with
      | .ok pool' => (none, { st with pool := pool' })
      | .error _  => (none, st)
  if let some nextK := woken? then
    r.enqueueReady (nextK s)

/-- Get the pinned memory address of a slot in the reactor's registered `RegionPool`. -/
def slotAddr (r : Reactor) (s : SlotId) : IO UInt64 := do
  let st ← r.state.get
  st.pool.slotAddr s

/-- Slot size (in bytes) of the reactor's registered `RegionPool`. -/
def slotSize (r : Reactor) : IO UInt32 := do
  let st ← r.state.get
  return st.pool.state.slotSize

/-- Copy bytes into a `userOwned` pinned slot. -/
def writeSlotBytes (r : Reactor) (s : SlotId) (data : ByteArray) (offset : UInt32 := 0) : IO Unit := do
  let st ← r.state.get
  match ← st.pool.writeBytes s data offset with
  | .ok () => pure ()
  | .error e => throw (IO.userError e)

/-- Copy `len` bytes out of a `userOwned` pinned slot into an exclusive Lean `ByteArray`. -/
def readSlotBytes (r : Reactor) (s : SlotId) (len : UInt32) (offset : UInt32 := 0) : IO ByteArray := do
  let st ← r.state.get
  match ← st.pool.readBytes s len offset with
  | .ok bs => return bs
  | .error e => throw (IO.userError e)

/--
  Submit a `CoreOp` to the reactor's `CoreEngine`, flushing the SQ ring if needed
  or parking on `submitWaiters` when the CQ admission bound is temporarily full.
  Calls `onToken` once assigned a generational token, and invokes `onDone` with
  the matching `RawCqe` (after reclaiming `bufSlot` back to `userOwned`).
-/
partial def submitCoreOp (r : Reactor) (op : CoreOp) (bufSlot : Option SlotId)
    (onToken : UInt64 → IO Unit) (onDone : Except IO.Error RawCqe → IO Unit) : IO Unit := do
  let st ← r.state.get
  -- If SQ is locally full, flush without blocking first to make room
  let mut eng := st.eng
  if eng.ring.cachedSqFree == 0 then
    match ← LinuxM.exec r.ring (eng.flush 0) with
    | .ok (_, eng') => eng := eng'
    | .error e =>
      onDone (.error (IO.userError s!"Reactor flush failed: {e}"))
      return
  -- If CQ admission bound or table is full, park until a CQE is reaped
  if eng.inFlightCount ≥ eng.ring.cqGeom.cap || eng.ring.cachedSqFree == 0 then
    r.state.modify fun s =>
      { s with eng := eng, submitWaiters := s.submitWaiters.push (submitCoreOp r op bufSlot onToken onDone) }
    return
  -- Wrap completion callback to automatically reclaim pinned slot ownership
  let cb : RawCqe → IO Unit := fun cqe => do
    if let some slot := bufSlot then
      let reclaimRes : Except String Unit ← r.state.modifyGet fun s =>
        match s.pool.reclaimFromKernel slot cqe.userData with
        | .ok pool' => (.ok (), { s with pool := pool' })
        | .error e  => (.error e, s)
      match reclaimRes with
      | .error e => onDone (.error (IO.userError e)); return
      | .ok () => pure ()
    onDone (.ok cqe)
  match ← LinuxM.exec r.ring (eng.submitOp op cb bufSlot) with
  | .error e =>
    r.state.modify fun s => { s with eng := eng }
    onDone (.error (IO.userError s!"Reactor submitOp failed: {e}"))
  | .ok (tok, eng') =>
    let mut pool := st.pool
    if let some slot := bufSlot then
      match pool.markInFlight slot tok with
      | .ok pool' => pool := pool'
      | .error e =>
        r.state.modify fun s => { s with eng := eng' }
        onDone (.error (IO.userError e))
        return
    r.state.modify fun s => { s with eng := eng', pool := pool }
    onToken tok

/-- Issue an `IORING_OP_ASYNC_CANCEL` targeting an in-flight token `tok` (best-effort). -/
def cancelToken (r : Reactor) (tok : UInt64) : IO Unit := do
  let st ← r.state.get
  match st.eng.table.lookup tok with
  | none => pure () -- already completed
  | some entry =>
    if entry.cancelling then return
    let noopCb : RawCqe → IO Unit := fun _ => pure ()
    let mut eng := st.eng
    if eng.ring.cachedSqFree == 0 then
      match ← LinuxM.exec r.ring (eng.flush 0) with
      | .ok (_, eng') => eng := eng'
      | .error _ => return
    match ← LinuxM.exec r.ring (eng.submitCancel tok noopCb) with
    | .error _ => pure ()
    | .ok (_, eng') =>
      let mut pool := st.pool
      if let some slot := entry.bufSlot then
        if let .ok pool' := pool.markCancelling slot tok then
          pool := pool'
      r.state.modify fun s => { s with eng := eng', pool := pool }

/--
  Run a `UringM α` computation inside a fresh single-domain SPSC `Reactor`
  with a registered fixed-buffer `RegionPool`. Cleans up all resources on exit.
-/
def run (action : UringM α)
    (entries : UInt32 := 64)
    (bufSlots : UInt32 := 32)
    (bufSize : UInt32 := 65536) : IO α := do
  let ring ← LinuxRing.openRing entries
  let mut pool ← RegionPool.create bufSlots bufSize
  pool ← pool.register ring
  let eng0 ← LinuxM.exec ring (CoreEngine.init (α := RawCqe → IO Unit))
  let stRef ← IO.mkRef ({ eng := eng0, pool := pool } : ReactorState)
  let reactor : Reactor := { ring := ring, state := stRef }

  let resultRef : IO.Ref (Option (Except IO.Error α)) ← IO.mkRef none
  reactor.enqueueReady (action.runK reactor fun res => resultRef.set (some res))

  try
    let mut running := true
    while running do
      let _ ← reactor.drainReady
      let st ← stRef.get
      let done? ← resultRef.get
      if done?.isSome && st.eng.inFlightCount == 0 && st.readyQueue.isEmpty then
        running := false
      else if st.eng.inFlightCount == 0 && st.readyQueue.isEmpty then
        -- Deadlock / stall safety guard
        throw (IO.userError "Reactor stalled: root fiber did not complete and no I/O is in flight")
      else
        let minComplete : UInt32 := if st.readyQueue.isEmpty then 1 else 0
        match ← LinuxM.exec ring (st.eng.flush minComplete) with
        | .error e => throw (IO.userError s!"Reactor.run flush failed: {e}")
        | .ok (_, eng1) =>
          match ← LinuxM.exec ring eng1.reapAll with
          | .error e => throw (IO.userError s!"Reactor.run reapAll failed: {e}")
          | .ok (comps, eng2) =>
            let waiters ← stRef.modifyGet fun s =>
              let woken := s.submitWaiters
              (woken, { s with eng := eng2, submitWaiters := #[] })
            for c in comps do
              reactor.enqueueReady (c.entry.payload c.cqe)
            for w in waiters do
              reactor.enqueueReady w
  finally
    -- Drain any stray in-flight ops before unregistering buffers and closing the ring
    let stFinal ← stRef.get
    if stFinal.eng.inFlightCount == 0 then
      let poolUnreg ← stFinal.pool.unregister ring
      poolUnreg.destroy
    ring.close

  match ← resultRef.get with
  | some (.ok a)    => return a
  | some (.error e) => throw e
  | none            => throw (IO.userError "Reactor.run exited without a result")

end Reactor

namespace UringM

/-- Access the current thread-local `Reactor`. -/
def getReactor : UringM Reactor := ⟨fun r k => k (.ok r)⟩

/-- Yield control back to the reactor's ready queue (trampolines stack depth to 0). -/
def yield : UringM Unit := ⟨fun r k => r.enqueueReady (k (.ok ()))⟩

/-- Execute `f` with an exclusively-owned pinned buffer slot, releasing it on normal or error exit. -/
def withSlot (f : SlotId → UringM α) : UringM α := ⟨fun r k =>
  r.acquireSlot fun slot =>
    (f slot).runK r fun res => do
      r.releaseSlot slot
      k res⟩

/-- Submit a `CoreOp` and suspend the current fiber until its CQE arrives. -/
def submitOp (op : CoreOp) (bufSlot : Option SlotId := none) : UringM RawCqe := ⟨fun r k =>
  r.submitCoreOp op bufSlot (fun _ => pure ()) k⟩

/-- Submit a `CoreOp` and assert a non-negative CQE result (retrying `-EINTR` automatically). -/
partial def submitChecked (op : CoreOp) (bufSlot : Option SlotId := none) : UringM Int32 := do
  let cqe ← submitOp op bufSlot
  if cqe.isOk then
    return cqe.res
  else if cqe.errno? == some Errno.eintr then
    submitChecked op bufSlot
  else
    throw (IO.userError s!"io_uring op failed with errno={cqe.errno?.getD 0} (res={cqe.res})")

/-- Get the fixed slot size (bytes) of the reactor's registered buffer pool. -/
def bufSlotSize : UringM UInt32 := do
  let r ← getReactor
  r.slotSize

end UringM

/-! ### Structured Concurrency (`Switch`) -/

/-- Internal state of a structured concurrency & resource-lifetime scope (like OCaml `Eio.Switch`). -/
structure SwitchState where
  pendingFibers : Nat := 0
  firstError    : Option IO.Error := none
  cancelling    : Bool := false
  activeTokens  : Array UInt64 := #[]
  cleanups      : Array (UringM Unit) := #[]
  onAllDone     : Option (IO Unit) := none

/--
  Structured concurrency scope modeled on OCaml's `Eio.Switch`.
  Every fiber forked on a `Switch` and every resource (file, socket, listener) attached to it
  is guaranteed to finish/drain and close before `Switch.run` returns—whether normally or via error.
-/
structure Switch where
  reactor : Reactor
  state   : IO.Ref SwitchState

namespace Switch

/-- Register a deterministic async cleanup hook (run in LIFO order when the switch closes). -/
def onRelease (sw : Switch) (cleanup : UringM Unit) : UringM Unit := do
  sw.state.modify fun s => { s with cleanups := s.cleanups.push cleanup }

/-- Cancel all currently in-flight SQEs tracked on this switch via `IORING_OP_ASYNC_CANCEL`. -/
def cancelAll (sw : Switch) : IO Unit := do
  let toks ← sw.state.modifyGet fun s =>
    (s.activeTokens, { s with cancelling := true })
  for tok in toks do
    sw.reactor.cancelToken tok

/-- Submit a `CoreOp` bound to `sw`: automatically tracked for cancellation on switch abort. -/
def submitOp (sw : Switch) (op : CoreOp) (bufSlot : Option SlotId := none) : UringM RawCqe := ⟨fun r k => do
  let tokRef : IO.Ref (Option UInt64) ← IO.mkRef none
  let onToken : UInt64 → IO Unit := fun tok => do
    tokRef.set (some tok)
    let isCancelling ← sw.state.modifyGet fun s =>
      (s.cancelling, { s with activeTokens := s.activeTokens.push tok })
    if isCancelling then
      r.cancelToken tok
  let onDone : Except IO.Error RawCqe → IO Unit := fun res => do
    if let some tok ← tokRef.get then
      sw.state.modify fun s =>
        { s with activeTokens := s.activeTokens.filter (· != tok) }
    k res
  r.submitCoreOp op bufSlot onToken onDone⟩

/-- Submit a `CoreOp` bound to `sw`, retrying `-EINTR` and failing on negative errno. -/
partial def submitChecked (sw : Switch) (op : CoreOp) (bufSlot : Option SlotId := none) : UringM Int32 := do
  let cqe ← sw.submitOp op bufSlot
  if cqe.isOk then
    return cqe.res
  else if cqe.errno? == some Errno.eintr then
    sw.submitChecked op bufSlot
  else
    throw (IO.userError s!"io_uring op failed with errno={cqe.errno?.getD 0} (res={cqe.res})")

/--
  Fork a concurrent child fiber attached to `sw`.
  The fiber runs cooperatively on the same single-domain reactor; its SQEs batch automatically
  with sibling fibers. If the child throws an error, `sw` records the error and cancels siblings.
-/
def fork (sw : Switch) (child : UringM Unit) : UringM Unit := ⟨fun r k => do
  sw.state.modify fun s => { s with pendingFibers := s.pendingFibers + 1 }
  r.enqueueReady (child.runK r fun res => do
    let mut triggerCancel := false
    let wake? ← sw.state.modifyGet fun s =>
      let pend' := s.pendingFibers - 1
      let (err', needCancel) := match res, s.firstError with
        | .error e, none => (some e, true)
        | _, existing    => (existing, false)
      let wake := if pend' == 0 then s.onAllDone else none
      let s' := { s with
        pendingFibers := pend'
        firstError    := err'
        onAllDone     := if pend' == 0 then none else s.onAllDone }
      ((wake, needCancel), s')
    let (wakeOpt, needCancel) := wake?
    triggerCancel := needCancel
    if triggerCancel then
      sw.cancelAll
    if let some w := wakeOpt then
      r.enqueueReady w)
  k (.ok ())⟩

/-- Wait until all forked child fibers on `sw` have finished. -/
private def awaitChildren (sw : Switch) : UringM Unit := ⟨fun _ k => do
  let doneNow ← sw.state.modifyGet fun s =>
    if s.pendingFibers == 0 then
      (true, s)
    else
      (false, { s with onAllDone := some (k (.ok ())) })
  if doneNow then
    k (.ok ())⟩

/-- Run all registered cleanup hooks in LIFO order (continuing even if one fails). -/
private def runCleanups (sw : Switch) : UringM Unit := do
  let hooks ← sw.state.modifyGet fun s => (s.cleanups, { s with cleanups := #[] })
  for hook in hooks.reverse do
    try
      hook
    catch _ =>
      pure ()

/--
  Create a structured concurrency scope `sw`, execute `body sw`, wait for all forked
  fibers to complete (cancelling them if `body` throws), run all resource cleanups,
  and return the result or propagate the first error.
-/
def run (body : Switch → UringM α) : UringM α := do
  let r ← UringM.getReactor
  let stRef ← IO.mkRef ({} : SwitchState)
  let sw : Switch := { reactor := r, state := stRef }
  let bodyRes : Except IO.Error α ←
    try
      let a ← body sw
      pure (.ok a)
    catch e =>
      sw.cancelAll
      pure (.error e)
  sw.awaitChildren
  sw.runCleanups
  let st ← stRef.get
  match bodyRes, st.firstError with
  | .error e, _      => throw e
  | .ok _, some err  => throw err
  | .ok a, none      => return a

end Switch

end Uring
