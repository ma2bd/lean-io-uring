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
  /-- Core ring engine mapping in-flight tokens to completion callbacks. -/
  engine            : CoreEngine (RawCqe → IO Unit)
  /-- Registered page-aligned pinned fixed-buffer pool (`IORING_REGISTER_BUFFERS`). -/
  pool           : RegionPool
  /-- FIFO queue of runnable cooperative fiber continuations. -/
  readyQueue     : Array (IO Unit) := #[]
  /-- Fibers suspended waiting for a free pinned buffer slot in `pool`. -/
  slotWaiters    : Array (SlotId → IO Unit) := #[]
  /-- Fibers suspended waiting atomically for two free pinned buffer slots in `pool`. -/
  twoSlotWaiters : Array (SlotId → SlotId → IO Unit) := #[]
  /-- Fibers suspended due to SQ/CQ admission backpressure. -/
  submitWaiters  : Array (IO Unit) := #[]
  /-- Extra pinned slots loaned to the kernel for multi-buffer ops (e.g., `statx`, `renameat`). -/
  extraSlots     : Array (UInt64 × List SlotId) := #[]

/-- Handle to the single-domain SPSC reactor running on the current OS thread. -/
structure Reactor where
  private mk ::
  /-- Underlying `LinuxRing` owned exclusively by this reactor thread. -/
  private ring     : LinuxRing
  /-- Single-threaded mutable reference to `ReactorState` (zero mutexes). -/
  private state    : IO.Ref ReactorState
  /-- OS thread ID (`pthread_self()`) owning this SPSC reactor. -/
  private ownerTid : UInt64 := 0
  /-- True when the ring was opened with `IORING_SETUP_SQPOLL`. -/
  sqpoll : Bool := false

/--
  Cooperative fiber monad running over a single-domain `Reactor`.
  Uses continuation-passing style with explicit `Except IO.Error` error handling:
  every `awaitOp` / `yield` returns to the reactor loop, bounding stack depth to O(1)
  across arbitrarily long I/O loops.
-/
structure UringM (α : Type) where
  /-- CPS runner taking the active `Reactor` and a result/error continuation. -/
  runCont : Reactor → (Except IO.Error α → IO Unit) → IO Unit

instance : Monad UringM where
  pure a := ⟨fun _ k => k (.ok a)⟩
  bind ma f := ⟨fun r k =>
    ma.runCont r fun
      | .ok a    => (f a).runCont r k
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
    ma.runCont r fun
      | .ok a    => k (.ok a)
      | .error e => (handler e).runCont r k⟩

namespace Reactor

/-- Verify that the calling OS thread is the exclusive SPSC owner of this `Reactor`. -/
def assertOwnerThread (r : Reactor) : IO Unit := do
  if r.ownerTid != 0 then
    let cur ← Posix.currentThreadId
    if cur != r.ownerTid then
      throw (IO.userError "SPSC violation: Reactor accessed from a non-owner OS thread")

/-- Enqueue a runnable continuation on the reactor's ready queue. -/
def enqueueReady (r : Reactor) (act : IO Unit) : IO Unit := do
  r.assertOwnerThread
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
    if st.twoSlotWaiters.isEmpty then
      match st.pool.alloc with
      | some (s, pool') => (some s, { st with pool := pool' })
      | none => (none, { st with slotWaiters := st.slotWaiters.push k })
    else
      -- Avoid starving pending atomic two-slot waiters when slots are scarce.
      (none, { st with slotWaiters := st.slotWaiters.push k })
  if let some s := allocated? then
    k s

/--
  Atomically allocate two distinct pinned buffer slots at once, or suspend without
  holding any slot until two are available (preventing nested `withSlot` deadlock).
-/
def acquireTwoSlots (r : Reactor) (onErr : IO.Error → IO Unit)
    (k : SlotId → SlotId → IO Unit) : IO Unit := do
  let res : Except IO.Error (Option (SlotId × SlotId)) ← r.state.modifyGet fun st =>
    if st.pool.state.slotCount < 2 then
      (.error (IO.userError "Reactor.acquireTwoSlots: RegionPool requires at least 2 buffer slots"), st)
    else
      match st.pool.alloc with
      | some (s1, p1) =>
        match p1.alloc with
        | some (s2, p2) => (.ok (some (s1, s2)), { st with pool := p2 })
        | none => (.ok none, { st with twoSlotWaiters := st.twoSlotWaiters.push k })
      | none => (.ok none, { st with twoSlotWaiters := st.twoSlotWaiters.push k })
  match res with
  | .error e => onErr e
  | .ok (some (s1, s2)) => k s1 s2
  | .ok none => pure ()

/-- Release a `userOwned` pinned buffer slot, waking waiting single- or two-slot fibers safely. -/
def releaseSlot (r : Reactor) (s : SlotId) : IO Unit := do
  let woken? ← r.state.modifyGet fun st =>
    match st.pool.release s with
    | .error _ =>
      -- Never hand a kernel-owned or already-free slot to a waiting fiber!
      (none, st)
    | .ok pool' =>
      if st.twoSlotWaiters.size > 0 then
        match pool'.alloc with
        | some (s1, p1) =>
          match p1.alloc with
          | some (s2, p2) =>
            let nextK2 := st.twoSlotWaiters[0]!
            let rest2 := st.twoSlotWaiters.extract 1 st.twoSlotWaiters.size
            (some (nextK2 s1 s2), { st with pool := p2, twoSlotWaiters := rest2 })
          | none =>
            -- Keep this slot free so the next release satisfies the two-slot waiter.
            (none, { st with pool := pool' })
        | none => (none, { st with pool := pool' })
      else if st.slotWaiters.size > 0 then
        match pool'.alloc with
        | some (s1, p1) =>
          let nextK := st.slotWaiters[0]!
          let rest := st.slotWaiters.extract 1 st.slotWaiters.size
          (some (nextK s1), { st with pool := p1, slotWaiters := rest })
        | none => (none, { st with pool := pool' })
      else
        (none, { st with pool := pool' })
  if let some wakeAct := woken? then
    r.enqueueReady wakeAct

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

/-- Create and register a provided buffer ring (`IORING_REGISTER_PBUF_RING`) on this reactor's ring. -/
def createRawBufferRing (r : Reactor) (entries bufferSize : UInt32) (bgid : UInt16) :
    IO RawBufferRing :=
  RawBufferRing.create r.ring.raw entries bufferSize bgid

/-- Unregister and unmap a provided buffer ring attached to this reactor's ring. -/
def destroyRawBufferRing (r : Reactor) (br : RawBufferRing) : IO Unit :=
  RawBufferRing.destroy r.ring.raw br

/-- Copy `len` bytes out of a `userOwned` pinned slot into an exclusive Lean `ByteArray`. -/
def readSlotBytes (r : Reactor) (s : SlotId) (len : UInt32) (offset : UInt32 := 0) : IO ByteArray := do
  let st ← r.state.get
  match ← st.pool.readBytes s len offset with
  | .ok bs => return bs
  | .error e => throw (IO.userError e)

/-- Validate that all slots in `slots` are `userOwned` and pairwise distinct before submitting. -/
private def validateSlotsUserOwned (pool : RegionPool) (slots : List SlotId) : Except String Unit := do
  let mut seen : List UInt32 := []
  for s in slots do
    if seen.contains s.index then
      throw s!"duplicate pinned slot {s.index} passed to single io_uring op"
    pool.state.checkUserOwned s
    seen := s.index :: seen

private def markSlotsInFlight (pool : RegionPool) (slots : List SlotId) (tok : UInt64) :
    Except String RegionPool := do
  let mut p := pool
  for s in slots do
    p ← p.markInFlight s tok
  return p

private def reclaimSlotsFromKernel (pool : RegionPool) (slots : List SlotId) (tok : UInt64) :
    Except String RegionPool := do
  let mut p := pool
  for s in slots do
    p ← p.reclaimFromKernel s tok
  return p

/--
  Submit a `CoreOp` to the reactor's `CoreEngine`, flushing the SQ ring if needed
  or parking on `submitWaiters` when the CQ admission bound is temporarily full.
  Calls `onToken` once assigned a generational token, and invokes `onDone` with
  the matching `RawCqe` (after reclaiming `bufferSlot` and any `extraSlots` back to `userOwned`).
-/
partial def submitCoreOp (r : Reactor) (op : CoreOp) (bufferSlot : Option SlotId)
    (onToken : UInt64 → IO Unit) (onDone : Except IO.Error RawCqe → IO Unit)
    (sqeFlags : UInt8 := SqeFlags.none) (extraSlots : List SlotId := []) : IO Unit := do
  try
    r.assertOwnerThread
  catch e =>
    onDone (.error e)
    return
  let st ← r.state.get
  let allSlots : List SlotId := bufferSlot.toList ++ extraSlots
  -- Pre-validate slot ownership BEFORE touching the SQ ring so we never leave an orphaned SQE
  match validateSlotsUserOwned st.pool allSlots with
  | .error e =>
    onDone (.error (IO.userError s!"Reactor submitCoreOp slot check failed: {e}"))
    return
  | .ok () => pure ()
  -- If SQ is locally full, flush without blocking first to make room (respecting SQPOLL)
  let mut engine := st.engine
  if engine.ring.cachedSqFree == 0 then
    match ← LinuxM.exec r.ring (engine.flush 0 r.sqpoll) with
    | .ok (_, engine') => engine := engine'
    | .error e =>
      onDone (.error (IO.userError s!"Reactor flush failed: {e}"))
      return
  -- If CQ admission bound or table is full, park until a CQE is reaped
  if engine.inFlightCount ≥ engine.ring.cqGeometry.cap || engine.ring.cachedSqFree == 0 then
    r.state.modify fun s =>
      { s with
        engine := engine
        submitWaiters := s.submitWaiters.push (submitCoreOp r op bufferSlot onToken onDone sqeFlags extraSlots) }
    return
  -- Wrap completion callback to automatically reclaim all pinned slot ownerships.
  -- Respects `IORING_CQE_F_MORE` (e.g., `IORING_OP_SEND_ZC`): keeps pinned slots
  -- kernel-owned until the final CQE (`!cqe.hasMore`, e.g., `IORING_CQE_F_NOTIF`) arrives!
  let firstCqeRef : IO.Ref (Option RawCqe) ← IO.mkRef none
  let cb : RawCqe → IO Unit := fun cqe => do
    if cqe.hasMore then
      firstCqeRef.set (some cqe)
      return
    if !allSlots.isEmpty then
      let reclaimRes : Except String Unit ← r.state.modifyGet fun s =>
        let extra' := if extraSlots.isEmpty then s.extraSlots else s.extraSlots.filter (·.1 != cqe.userData)
        match reclaimSlotsFromKernel s.pool allSlots cqe.userData with
        | .ok pool' => (.ok (), { s with pool := pool', extraSlots := extra' })
        | .error e  => (.error e, { s with extraSlots := extra' })
      match reclaimRes with
      | .error e => onDone (.error (IO.userError e)); return
      | .ok () => pure ()
    match ← firstCqeRef.get with
    | some orig =>
      if cqe.isNotif then onDone (.ok orig) else onDone (.ok cqe)
    | none => onDone (.ok cqe)
  match ← LinuxM.exec r.ring (engine.submitOp op cb bufferSlot sqeFlags) with
  | .error e =>
    r.state.modify fun s => { s with engine := engine }
    onDone (.error (IO.userError s!"Reactor submitOp failed: {e}"))
  | .ok (tok, engine') =>
    let markRes : Except String Unit ← r.state.modifyGet fun s =>
      match markSlotsInFlight s.pool allSlots tok with
      | .ok pool' =>
        let extra' := if extraSlots.isEmpty then s.extraSlots else s.extraSlots.push (tok, extraSlots)
        (.ok (), { s with engine := engine', pool := pool', extraSlots := extra' })
      | .error e =>
        (.error e, { s with engine := engine' })
    match markRes with
    | .error e => onDone (.error (IO.userError e))
    | .ok () => onToken tok

/--
  Atomically submit two consecutive SQEs where `op1` has `IOSQE_IO_LINK` set so the
  Linux kernel links `op2` (e.g., `IORING_OP_LINK_TIMEOUT`) directly to `op1`.
  Waits until BOTH CQEs arrive (ensuring both buffer slots are safely reclaimed) and
  returns `(cqe1, cqe2)`.
-/
partial def submitLinkedPair (r : Reactor)
    (op1 : CoreOp) (slot1 : Option SlotId) (flags1 : UInt8)
    (op2 : CoreOp) (slot2 : Option SlotId)
    (onDone : Except IO.Error (RawCqe × RawCqe) → IO Unit)
    (onTokens : UInt64 → UInt64 → IO Unit := fun _ _ => pure ()) : IO Unit := do
  let st ← r.state.get
  let bothSlots : List SlotId := slot1.toList ++ slot2.toList
  -- Pre-validate both slots before pushing op1 so we never leave a dangling IOSQE_IO_LINK
  match validateSlotsUserOwned st.pool bothSlots with
  | .error e =>
    onDone (.error (IO.userError s!"submitLinkedPair slot check failed: {e}"))
    return
  | .ok () => pure ()
  let mut engine := st.engine
  if engine.ring.cachedSqFree < 2 then
    match ← LinuxM.exec r.ring (engine.flush 0 r.sqpoll) with
    | .ok (_, engine') => engine := engine'
    | .error e => onDone (.error (IO.userError s!"Reactor flush failed: {e}")); return
  if engine.inFlightCount + 2 > engine.ring.cqGeometry.cap ||
      engine.table.freeList.length < 2 ||
      engine.ring.cachedSqFree < 2 then
    r.state.modify fun s =>
      { s with engine := engine, submitWaiters := s.submitWaiters.push (submitLinkedPair r op1 slot1 flags1 op2 slot2 onDone onTokens) }
    return
  let cqe1Ref : IO.Ref (Option RawCqe) ← IO.mkRef none
  let cqe2Ref : IO.Ref (Option RawCqe) ← IO.mkRef none
  let errRef  : IO.Ref (Option String) ← IO.mkRef none
  let finishIfBoth : IO Unit := do
    if let (some c1, some c2) := (← cqe1Ref.get, ← cqe2Ref.get) then
      match ← errRef.get with
      | some e => onDone (.error (IO.userError e))
      | none   => onDone (.ok (c1, c2))
  let reclaim (slot? : Option SlotId) (tok : UInt64) : IO Unit := do
    if let some slot := slot? then
      let res : Except String Unit ← r.state.modifyGet fun s =>
        match s.pool.reclaimFromKernel slot tok with
        | .ok pool' => (.ok (), { s with pool := pool' })
        | .error e  => (.error e, s)
      if let .error e := res then
        errRef.modify fun prev => prev.orElse fun _ => some e
  let cb1 : RawCqe → IO Unit := fun cqe => do
    reclaim slot1 cqe.userData
    cqe1Ref.set (some cqe)
    finishIfBoth
  let cb2 : RawCqe → IO Unit := fun cqe => do
    reclaim slot2 cqe.userData
    cqe2Ref.set (some cqe)
    finishIfBoth
  match ← LinuxM.exec r.ring (engine.submitOp op1 cb1 slot1 (flags1 ||| SqeFlags.ioLink)) with
  | .error e =>
    r.state.modify fun s => { s with engine := engine }
    onDone (.error (IO.userError s!"submitLinkedPair op1 failed: {e}"))
  | .ok (tok1, eng1) =>
    match ← LinuxM.exec r.ring (eng1.submitOp op2 cb2 slot2 SqeFlags.none) with
    | .error e =>
      r.state.modify fun s => { s with engine := eng1 }
      onDone (.error (IO.userError s!"submitLinkedPair op2 failed: {e}"))
    | .ok (tok2, eng2) =>
      r.state.modify fun s =>
        let p1 := match slot1 with
          | some s1 => (s.pool.markInFlight s1 tok1).toOption.getD s.pool
          | none    => s.pool
        let p2 := match slot2 with
          | some s2 => (p1.markInFlight s2 tok2).toOption.getD p1
          | none    => p1
        { s with engine := eng2, pool := p2 }
      onTokens tok1 tok2

/-- Issue an `IORING_OP_ASYNC_CANCEL` targeting an in-flight token `tok` (best-effort). -/
def cancelToken (r : Reactor) (tok : UInt64) : IO Unit := do
  let st ← r.state.get
  match st.engine.table.lookup tok with
  | none => pure () -- already completed
  | some entry =>
    if entry.cancelling then return
    let noopCb : RawCqe → IO Unit := fun _ => pure ()
    let mut engine := st.engine
    if engine.ring.cachedSqFree == 0 then
      match ← LinuxM.exec r.ring (engine.flush 0 r.sqpoll) with
      | .ok (_, engine') => engine := engine'
      | .error _ => return
    match ← LinuxM.exec r.ring (engine.submitCancel tok noopCb) with
    | .error _ => pure ()
    | .ok (_, engine') =>
      r.state.modify fun s => Id.run do
        let mut pool := s.pool
        if let some slot := entry.bufferSlot then
          if let .ok pool' := pool.markCancelling slot tok then
            pool := pool'
        for (t, extras) in s.extraSlots do
          if t == tok then
            for es in extras do
              if let .ok pool' := pool.markCancelling es tok then
                pool := pool'
        return { s with engine := engine', pool := pool }

/--
  Submit a multishot `CoreOp` with CQ admission backpressure: if the SQ/CQ admission bound is
  temporarily full, parks on `submitWaiters` and retries automatically once CQEs are reaped.
  Calls `onSubmitted (.ok tok)` once enqueued or `onSubmitted (.error e)` if submission fails.
-/
def submitMultishotCont (r : Reactor) (op : CoreOp) (onEvent : RawCqe → IO Unit)
    (onSubmitted : Except IO.Error UInt64 → IO Unit)
    (sqeFlags : UInt8 := SqeFlags.none) : IO Unit := do
  let attemptRef : IO.Ref (IO Unit) ← IO.mkRef (pure ())
  let attempt : IO Unit := do
    let st ← r.state.get
    let mut engine := st.engine
    if engine.ring.cachedSqFree == 0 then
      match ← LinuxM.exec r.ring (engine.flush 0 r.sqpoll) with
      | .ok (_, engine') => engine := engine'
      | .error e =>
        onSubmitted (.error (IO.userError s!"submitMultishot flush failed: {e}"))
        return
    if engine.inFlightCount ≥ engine.ring.cqGeometry.cap || engine.ring.cachedSqFree == 0 then
      let retry ← attemptRef.get
      r.state.modify fun s =>
        { s with engine := engine, submitWaiters := s.submitWaiters.push retry }
      return
    match ← LinuxM.exec r.ring (engine.submitOp op onEvent none sqeFlags) with
    | .error e =>
      r.state.modify fun s => { s with engine := engine }
      onSubmitted (.error (IO.userError s!"submitMultishot failed: {e}"))
    | .ok (tok, engine') =>
      r.state.modify fun s => { s with engine := engine' }
      onSubmitted (.ok tok)
  attemptRef.set attempt
  attempt

/--
  Submit a multishot `CoreOp` (e.g. `IORING_ACCEPT_MULTISHOT`).
  `onEvent` is invoked for EVERY CQE generated by the multishot op; the token stays
  active in `InFlightTable` while `cqe.hasMore` is true and retires automatically once
  a final CQE without `IORING_CQE_F_MORE` arrives (e.g. after cancellation).
-/
def submitMultishot (r : Reactor) (op : CoreOp) (onEvent : RawCqe → IO Unit)
    (sqeFlags : UInt8 := SqeFlags.none) : IO UInt64 := do
  let st ← r.state.get
  let mut engine := st.engine
  if engine.ring.cachedSqFree == 0 then
    match ← LinuxM.exec r.ring (engine.flush 0 r.sqpoll) with
    | .ok (_, engine') => engine := engine'
    | .error e => throw (IO.userError s!"submitMultishot flush failed: {e}")
  match ← LinuxM.exec r.ring (engine.submitOp op onEvent none sqeFlags) with
  | .error e => throw (IO.userError s!"submitMultishot failed: {e}")
  | .ok (tok, engine') =>
    r.state.modify fun s => { s with engine := engine' }
    return tok

/--
  Run a `UringM α` computation inside a fresh single-domain SPSC `Reactor`
  with a registered fixed-buffer `RegionPool`. Supports optional `setupFlags`
  (e.g., `SetupFlags.sqpoll`). Cleans up all resources on exit.
-/
def run (action : UringM α)
    (entries : UInt32 := 64)
    (bufferSlots : UInt32 := 32)
    (bufferSize : UInt32 := 65536)
    (setupFlags : UInt32 := SetupFlags.none) : IO α := do
  let sqpoll := (setupFlags &&& SetupFlags.sqpoll) != 0
  let ring ← LinuxRing.openRing entries setupFlags
  let pool ←
    try
      let p ← RegionPool.create bufferSlots bufferSize
      (try
        p.register ring
      catch e =>
        p.destroy
        throw e)
    catch e =>
      ring.close
      throw e
  let eng0 ←
    try
      LinuxM.exec ring (CoreEngine.init (α := RawCqe → IO Unit))
    catch e =>
      (try
        let pUnreg ← pool.unregister ring
        pUnreg.destroy
      catch _ => pure ())
      ring.close
      throw e
  let stRef ← IO.mkRef ({ engine := eng0, pool := pool } : ReactorState)
  let tid ← Posix.currentThreadId
  let reactor : Reactor := { ring := ring, state := stRef, ownerTid := tid, sqpoll := sqpoll }

  let resultRef : IO.Ref (Option (Except IO.Error α)) ← IO.mkRef none
  reactor.enqueueReady (action.runCont reactor fun res => resultRef.set (some res))

  try
    let mut running := true
    while running do
      let _ ← reactor.drainReady
      let st ← stRef.get
      let done? ← resultRef.get
      if done?.isSome && st.engine.inFlightCount == 0 && st.readyQueue.isEmpty then
        running := false
      else if st.engine.inFlightCount == 0 && st.readyQueue.isEmpty then
        -- Deadlock / stall safety guard
        throw (IO.userError "Reactor stalled: root fiber did not complete and no I/O is in flight")
      else
        let minComplete : UInt32 := if st.readyQueue.isEmpty then 1 else 0
        match ← LinuxM.exec ring (st.engine.flush minComplete sqpoll) with
        | .error e => throw (IO.userError s!"Reactor.run flush failed: {e}")
        | .ok (_, eng1) =>
          match ← LinuxM.exec ring eng1.reapAll with
          | .error e => throw (IO.userError s!"Reactor.run reapAll failed: {e}")
          | .ok (comps, eng2) =>
            let waiters ← stRef.modifyGet fun s =>
              let woken := s.submitWaiters
              (woken, { s with engine := eng2, submitWaiters := #[] })
            for c in comps do
              reactor.enqueueReady (c.entry.payload c.cqe)
            for w in waiters do
              reactor.enqueueReady w
  finally
    -- Actively cancel and drain any stray in-flight ops before unregistering/unmapping buffers
    let stInit ← stRef.get
    if stInit.engine.inFlightCount > 0 then
      for i in [:stInit.engine.table.slots.size] do
        if let some slot := stInit.engine.table.slots[i]? then
          if let some entry := slot.entry then
            if !entry.cancelling then
              reactor.cancelToken (UserData.pack slot.generation (UInt32.ofNat i))
      let mut drainFuel : Nat := stInit.engine.table.capacity * 4 + 16
      while drainFuel > 0 do
        drainFuel := drainFuel - 1
        let stCur ← stRef.get
        if stCur.engine.inFlightCount == 0 then
          drainFuel := 0
        else
          match ← LinuxM.exec ring (stCur.engine.flush 1 sqpoll) with
          | .error _ => drainFuel := 0
          | .ok (_, eng1) =>
            match ← LinuxM.exec ring eng1.reapAll with
            | .error _ => drainFuel := 0
            | .ok (comps, eng2) =>
              stRef.modify fun s => Id.run do
                let mut pool := s.pool
                let mut extra := s.extraSlots
                for c in comps do
                  if !c.cqe.hasMore then
                    if let some bs := c.entry.bufferSlot then
                      if let .ok p' := pool.reclaimFromKernel bs c.token then pool := p'
                    for (t, ex) in extra do
                      if t == c.token then
                        for es in ex do
                          if let .ok p' := pool.reclaimFromKernel es c.token then pool := p'
                    extra := extra.filter (·.1 != c.token)
                return { s with engine := eng2, pool := pool, extraSlots := extra }
    let stFinal ← stRef.get
    if stFinal.engine.inFlightCount == 0 && stFinal.pool.state.inFlightCount == 0 then
      try
        let poolUnreg ← stFinal.pool.unregister ring
        poolUnreg.destroy
      catch _ => pure ()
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
    (f slot).runCont r fun res => do
      r.releaseSlot slot
      k res⟩

/--
  Execute `f` with two atomically-allocated pinned buffer slots, releasing both on exit.
  Avoids nested `withSlot` deadlock when multiple fibers run on a small buffer pool.
-/
def withTwoSlots (f : SlotId → SlotId → UringM α) : UringM α := ⟨fun r k =>
  r.acquireTwoSlots (fun e => k (.error e)) fun s1 s2 =>
    (f s1 s2).runCont r fun res => do
      r.releaseSlot s1
      r.releaseSlot s2
      k res⟩

/-- Submit a `CoreOp` and suspend the current fiber until its CQE arrives. -/
def submitOp (op : CoreOp) (bufferSlot : Option SlotId := none) (sqeFlags : UInt8 := SqeFlags.none)
    (extraSlots : List SlotId := []) : UringM RawCqe := ⟨fun r k =>
  r.submitCoreOp op bufferSlot (fun _ => pure ()) k sqeFlags extraSlots⟩

/-- Submit a `CoreOp` and assert a non-negative CQE result (retrying `-EINTR` automatically). -/
partial def submitChecked (op : CoreOp) (bufferSlot : Option SlotId := none)
    (sqeFlags : UInt8 := SqeFlags.none) (extraSlots : List SlotId := []) : UringM Int32 := do
  let cqe ← submitOp op bufferSlot sqeFlags extraSlots
  if cqe.isOk then
    return cqe.res
  else if cqe.errno? == some Errno.eintr then
    submitChecked op bufferSlot sqeFlags extraSlots
  else
    throw (UringError.fromRes "io_uring" cqe.res)

/-- Encode a nanosecond duration as a 16-byte little-endian Linux `struct __kernel_timespec`. -/
def encodeTimespecLE (nanos : UInt64) : ByteArray := Id.run do
  let sec := nanos / 1000000000
  let nsec := nanos % 1000000000
  let mut bs := ByteArray.emptyWithCapacity 16
  for i in [:8] do
    bs := bs.push (sec >>> UInt64.ofNat (i * 8)).toUInt8
  for i in [:8] do
    bs := bs.push (nsec >>> UInt64.ofNat (i * 8)).toUInt8
  return bs

/-- Native `io_uring` asynchronous sleep via `IORING_OP_TIMEOUT` (zero `libuv` / OS timer threads). -/
def sleepMs (ms : UInt64) : UringM Unit :=
  withSlot fun slot => do
    let r ← getReactor
    r.writeSlotBytes slot (encodeTimespecLE (ms * 1000000)) 0
    let tsAddr ← r.slotAddr slot
    let cqe ← submitOp (.timeout tsAddr 0 0) (some slot)
    if cqe.errno? == some Errno.etime || cqe.isOk then
      pure ()
    else
      throw (IO.userError s!"UringM.sleepMs failed with res={cqe.res}")

/--
  Submit `op` linked atomically (`IOSQE_IO_LINK`) with an `IORING_OP_LINK_TIMEOUT` of `timeoutMs`.
  Returns `(opCqe, timeoutCqe)`. If the deadline expires before `op` finishes, the kernel
  cancels `op` (`opCqe.errno? == some Errno.ecanceled`).
  Note: If `op` also needs a pinned buffer slot, prefer `UringM.submitWithTimeoutSlot` or
  `Switch.submitWithTimeout` to allocate both slots atomically and prevent nested `withSlot` deadlock.
-/
def submitWithTimeout (op : CoreOp) (opSlot : Option SlotId) (timeoutMs : UInt64)
    (sqeFlags : UInt8 := SqeFlags.none) : UringM (RawCqe × RawCqe) :=
  withSlot fun tsSlot => do
    let r ← getReactor
    r.writeSlotBytes tsSlot (encodeTimespecLE (timeoutMs * 1000000)) 0
    let tsAddr ← r.slotAddr tsSlot
    ⟨fun r' k =>
      r'.submitLinkedPair op opSlot sqeFlags (.linkTimeout tsAddr 0) (some tsSlot) k⟩

/--
  Atomically allocate both the operation buffer slot and the `timespec` slot via `withTwoSlots`,
  construct `buildOp opSlot opAddr`, and submit it linked (`IOSQE_IO_LINK`) with an
  `IORING_OP_LINK_TIMEOUT` of `timeoutMs`. Deadlock-free even on a 2-slot pool.
-/
def submitWithTimeoutSlot (buildOp : SlotId → UInt64 → CoreOp) (timeoutMs : UInt64)
    (sqeFlags : UInt8 := SqeFlags.none) : UringM (RawCqe × RawCqe) :=
  withTwoSlots fun opSlot tsSlot => do
    let r ← getReactor
    let opAddr ← r.slotAddr opSlot
    r.writeSlotBytes tsSlot (encodeTimespecLE (timeoutMs * 1000000)) 0
    let tsAddr ← r.slotAddr tsSlot
    ⟨fun r' k =>
      r'.submitLinkedPair (buildOp opSlot opAddr) (some opSlot) sqeFlags
        (.linkTimeout tsAddr 0) (some tsSlot) k⟩

/-- Get the fixed slot size (bytes) of the reactor's registered buffer pool. -/
def bufferSlotSize : UringM UInt32 := do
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
  private mk ::
  /-- Reactor hosting all fibers and I/O operations attached to this switch. -/
  private reactor : Reactor
  /-- Mutable scope state tracking pending fibers, active tokens, and LIFO cleanups. -/
  private state   : IO.Ref SwitchState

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

/-- Return `true` if cancellation has been triggered on this switch. -/
def isCancelling (sw : Switch) : IO Bool := do
  return (← sw.state.get).cancelling

/-- Record an asynchronous error on this switch and trigger sibling cancellation if first. -/
def recordError (sw : Switch) (e : IO.Error) : IO Unit := do
  let shouldCancel ← sw.state.modifyGet fun s =>
    match s.firstError with
    | none   => (true, { s with firstError := some e })
    | some _ => (false, s)
  if shouldCancel then
    sw.cancelAll

/--
  Submit a multishot `CoreOp` bound to `sw` with CQ admission backpressure, tracking its
  generational token in `sw.activeTokens` so `Switch.cancelAll` cancels it automatically on
  sibling failure or scope abort, and removing it once the final CQE (`!cqe.hasMore`) arrives.
-/
def submitMultishotCont (sw : Switch) (op : CoreOp) (onEvent : RawCqe → IO Unit)
    (onSubmitted : Except IO.Error UInt64 → IO Unit)
    (sqeFlags : UInt8 := SqeFlags.none) : IO Unit := do
  if ← sw.isCancelling then
    onSubmitted (.error (IO.userError "Switch is cancelling"))
    return
  let tokRef : IO.Ref (Option UInt64) ← IO.mkRef none
  let wrapped : RawCqe → IO Unit := fun cqe => do
    if !cqe.hasMore then
      if let some tok ← tokRef.get then
        sw.state.modify fun s =>
          { s with activeTokens := s.activeTokens.filter (· != tok) }
    onEvent cqe
  sw.reactor.submitMultishotCont op wrapped (fun res => do
    match res with
    | .error e => onSubmitted (.error e)
    | .ok tok =>
      tokRef.set (some tok)
      let cancellingNow ← sw.state.modifyGet fun s =>
        (s.cancelling, { s with activeTokens := s.activeTokens.push tok })
      if cancellingNow then
        sw.reactor.cancelToken tok
      onSubmitted (.ok tok)) sqeFlags

/--
  Submit a multishot `CoreOp` bound to `sw`, tracking its generational token in `sw.activeTokens`
  so `Switch.cancelAll` cancels it automatically on sibling failure or scope abort, and removing
  it once the final CQE (`!cqe.hasMore`) arrives.
-/
def submitMultishot (sw : Switch) (op : CoreOp) (onEvent : RawCqe → IO Unit)
    (sqeFlags : UInt8 := SqeFlags.none) : IO UInt64 := do
  if ← sw.isCancelling then
    throw (IO.userError "Switch is cancelling")
  let tokRef : IO.Ref (Option UInt64) ← IO.mkRef none
  let wrapped : RawCqe → IO Unit := fun cqe => do
    if !cqe.hasMore then
      if let some tok ← tokRef.get then
        sw.state.modify fun s =>
          { s with activeTokens := s.activeTokens.filter (· != tok) }
    onEvent cqe
  let tok ← sw.reactor.submitMultishot op wrapped sqeFlags
  tokRef.set (some tok)
  let cancellingNow ← sw.state.modifyGet fun s =>
    (s.cancelling, { s with activeTokens := s.activeTokens.push tok })
  if cancellingNow then
    sw.reactor.cancelToken tok
  return tok

/-- Submit a `CoreOp` bound to `sw`: automatically tracked for cancellation on switch abort. -/
def submitOp (sw : Switch) (op : CoreOp) (bufferSlot : Option SlotId := none)
    (extraSlots : List SlotId := []) : UringM RawCqe := ⟨fun r k => do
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
  r.submitCoreOp op bufferSlot onToken onDone SqeFlags.none extraSlots⟩

/-- Submit a `CoreOp` bound to `sw`, retrying `-EINTR` and failing on negative errno. -/
partial def submitChecked (sw : Switch) (op : CoreOp) (bufferSlot : Option SlotId := none)
    (extraSlots : List SlotId := []) : UringM Int32 := do
  let cqe ← sw.submitOp op bufferSlot extraSlots
  if cqe.isOk then
    return cqe.res
  else if cqe.errno? == some Errno.eintr then
    sw.submitChecked op bufferSlot extraSlots
  else
    throw (UringError.fromRes "io_uring" cqe.res)

/--
  Cancellation-aware `io_uring` sleep (`IORING_OP_TIMEOUT`) bound to `sw`.
  If `sw` is cancelled while sleeping (e.g., due to a sibling fiber error), the timer is
  cancelled immediately via `IORING_OP_ASYNC_CANCEL` instead of waiting for the full duration.
-/
def sleepMs (sw : Switch) (ms : UInt64) : UringM Unit :=
  UringM.withSlot fun slot => do
    let r ← UringM.getReactor
    r.writeSlotBytes slot (UringM.encodeTimespecLE (ms * 1000000)) 0
    let tsAddr ← r.slotAddr slot
    let cqe ← sw.submitOp (.timeout tsAddr 0 0) (some slot)
    if cqe.errno? == some Errno.etime || cqe.isOk then
      pure ()
    else if cqe.errno? == some Errno.ecanceled then
      throw (UringError.fromRes "Switch.sleepMs" cqe.res)
    else
      throw (UringError.fromRes "Switch.sleepMs" cqe.res)

/--
  Atomically allocate `(opSlot, tsSlot)` via `withTwoSlots` and submit `buildOp opSlot opAddr`
  linked (`IOSQE_IO_LINK`) with an `IORING_OP_LINK_TIMEOUT` of `timeoutMs`, tracking both SQE
  tokens on `sw` so `Switch.cancelAll` cancels them cleanly on scope abort.
-/
def submitWithTimeout (sw : Switch) (buildOp : SlotId → UInt64 → CoreOp) (timeoutMs : UInt64)
    (sqeFlags : UInt8 := SqeFlags.none) : UringM (RawCqe × RawCqe) :=
  UringM.withTwoSlots fun opSlot tsSlot => do
    let r ← UringM.getReactor
    let opAddr ← r.slotAddr opSlot
    r.writeSlotBytes tsSlot (UringM.encodeTimespecLE (timeoutMs * 1000000)) 0
    let tsAddr ← r.slotAddr tsSlot
    ⟨fun r' k => do
      let toksRef : IO.Ref (Option (UInt64 × UInt64)) ← IO.mkRef none
      let onTokens : UInt64 → UInt64 → IO Unit := fun t1 t2 => do
        toksRef.set (some (t1, t2))
        let isCancelling ← sw.state.modifyGet fun s =>
          (s.cancelling, { s with activeTokens := (s.activeTokens.push t1).push t2 })
        if isCancelling then
          r'.cancelToken t1
          r'.cancelToken t2
      let onDone : Except IO.Error (RawCqe × RawCqe) → IO Unit := fun res => do
        if let some (t1, t2) ← toksRef.get then
          sw.state.modify fun s =>
            { s with activeTokens := s.activeTokens.filter fun t => t != t1 && t != t2 }
        k res
      r'.submitLinkedPair (buildOp opSlot opAddr) (some opSlot) sqeFlags
        (.linkTimeout tsAddr 0) (some tsSlot) onDone onTokens⟩

/--
  Fork a concurrent child fiber attached to `sw`.
  The fiber runs cooperatively on the same single-domain reactor; its SQEs batch automatically
  with sibling fibers. If the child throws an error, `sw` records the error and cancels siblings.
-/
def fork (sw : Switch) (child : UringM Unit) : UringM Unit := ⟨fun r k => do
  sw.state.modify fun s => { s with pendingFibers := s.pendingFibers + 1 }
  r.enqueueReady (child.runCont r fun res => do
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
