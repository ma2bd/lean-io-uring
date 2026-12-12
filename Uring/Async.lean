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
  op      : CoreOp
  promise : IO.Promise (Except IO.Error RawCqe)

private structure AsyncInbox where
  reqs     : Array AsyncReq := #[]
  shutdown : Bool := false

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
  | userReq (promise : IO.Promise (Except IO.Error RawCqe))

/-- Start a dedicated SPSC `io_uring` reactor thread bridged via `eventfd`. -/
def start (entries : UInt32 := 64) : IO AsyncRing := do
  let wakeFd ← Posix.eventfdCreate
  let inbox ← Std.Mutex.new ({} : AsyncInbox)

  let loopTask ← IO.asTask (prio := .dedicated) do
    let ring ← LinuxRing.openRing entries
    let mut wakePool ← RegionPool.create 1 64
    let some (wakeSlot, wakePool1) := wakePool.alloc
      | do ring.close; throw (IO.userError "AsyncRing: failed to allocate eventfd slot")
    wakePool := wakePool1
    let wakeAddr ← wakePool.slotAddr wakeSlot

    try
      let mut eng ← LinuxM.exec ring (CoreEngine.init (α := EntryKind))
      let mut wakeArmed := false
      let mut shuttingDown := false

      while !shuttingDown || eng.inFlightCount > 0 do
        -- 1. Arm persistent eventfd read so we wake immediately on cross-thread submits
        if !shuttingDown && !wakeArmed then
          match ← LinuxM.exec ring (eng.submitOp (.read wakeFd wakeAddr 8 0) .wakeup (some wakeSlot)) with
          | .ok (tok, eng') =>
            eng := eng'
            match wakePool.markInFlight wakeSlot tok with
            | .ok p' => wakePool := p'
            | .error e => throw (IO.userError e)
            wakeArmed := true
          | .error e => throw (IO.userError s!"AsyncRing arm wakeup failed: {e}")

        -- 2. Drain MPSC inbox from Lean worker threads into the SQ ring (batched!)
        let (batch, reqShutdown) ← inbox.atomically do
          let s ← get
          set { s with reqs := #[] }
          return (s.reqs, s.shutdown)
        if reqShutdown then shuttingDown := true

        for req in batch do
          if eng.ring.cachedSqFree == 0 then
            match ← LinuxM.exec ring (eng.flush 0) with
            | .ok (_, eng') => eng := eng'
            | .error e =>
              req.promise.resolve (.error (IO.userError e))
              continue
          match ← LinuxM.exec ring (eng.submitOp req.op (.userReq req.promise)) with
          | .ok (_, eng') => eng := eng'
          | .error e => req.promise.resolve (.error (IO.userError e))

        -- If shutting down and only wakeup is left, signal eventfd so the pending read drains cleanly
        if shuttingDown && wakeArmed && eng.inFlightCount == 1 then
          Posix.eventfdSignal wakeFd

        if !shuttingDown || eng.inFlightCount > 0 then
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
                | .userReq prom =>
                  prom.resolve (.ok c.cqe)
    finally
      if let .ok p' := wakePool.release wakeSlot then
        p'.destroy
      ring.close
      Posix.closeFd wakeFd

  return ⟨inbox, wakeFd, loopTask⟩

/--
  Submit any `CoreOp` from any Lean thread and receive an `IO.Promise` (convertible
  to a native `Task` via `prom.result!`) that resolves when the kernel CQE completes.
-/
def submitPromise (ar : AsyncRing) (op : CoreOp) : IO (IO.Promise (Except IO.Error RawCqe)) := do
  let prom ← IO.Promise.new
  let closed ← ar.inbox.atomically do
    let s ← get
    if s.shutdown then
      return true
    else
      set { s with reqs := s.reqs.push { op := op, promise := prom } }
      return false
  if closed then
    prom.resolve (.error (IO.userError "AsyncRing is shutting down"))
  else
    Posix.eventfdSignal ar.wakeFd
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
  Create a `Std.Async.Selector RawCqe` for an `io_uring` operation, allowing `io_uring`
  completions to participate in `Std.Async.Selectable.one` alongside `Std.Async.TCP` and
  `Std.Async.Sleep` timers.
-/
def selector (ar : AsyncRing) (op : CoreOp) : Std.Async.Selector RawCqe :=
  { tryFn := pure none
    registerFn := fun waiter => do
      let prom ← ar.submitPromise op
      discard <| IO.mapTask (t := prom.result?) fun res? => do
        let res : Except IO.Error RawCqe :=
          match res? with
          | some r => r
          | none   => .error (IO.userError "AsyncRing selector promise dropped")
        waiter.race (pure ()) fun p => p.resolve res
    unregisterFn := pure () }

/-- Gracefully shut down the background reactor thread, draining all in-flight requests. -/
def shutdown (ar : AsyncRing) : IO Unit := do
  ar.inbox.atomically do
    modify fun s => { s with shutdown := true }
  Posix.eventfdSignal ar.wakeFd
  match ar.workerTask.get with
  | .ok () => pure ()
  | .error e => throw e

end AsyncRing

end Uring
