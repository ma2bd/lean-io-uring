/-
  Uring/RingMem.lean

  Abstract primitive boundary (`RingMem`) separating the Lean SPSC ring engine
  from the underlying shared-memory / syscall backend.

  Both the production Linux FFI backend (`Uring/FFI.lean`) and the pure weak-memory
  / adversarial kernel simulator (`Uring/Sim.lean`) implement `RingMem`, allowing
  the exact same Lean protocol code to run in production, tests, and proofs.
-/
import Uring.ABI

namespace Uring

/-- Minimal primitive interface over a pair of shared-memory SQ/CQ rings. -/
class RingMem (m : Type → Type) where
  sqGeom             : m RingGeom
  cqGeom             : m RingGeom
  -- Atomic SPSC index synchronization (C11 acquire/release)
  loadSqHeadAcquire  : m UInt32
  storeSqTailRelease : UInt32 → m Unit
  loadSqFlagsAcquire : m UInt32
  loadCqTailAcquire  : m UInt32
  storeCqHeadRelease : UInt32 → m Unit
  -- Non-atomic ring slot accesses (caller must own the slot per SPSC invariants)
  writeSqe           : UInt32 → RawSqe → m Unit
  readCqe            : UInt32 → m RawCqe
  -- Kernel submit/wait notification
  enter              : (toSubmit minComplete flags : UInt32) → m (Except String UInt32)

/-- Userspace-local cached view of ring cursors and unsubmitted SQE count. -/
structure RingState where
  sqGeom    : RingGeom
  cqGeom    : RingGeom
  sqHead    : UInt32 := 0  -- cached kernel SQ head (may lag behind real sq_head)
  sqTail    : UInt32 := 0  -- userspace local SQ tail (next free slot to write)
  sqPubTail : UInt32 := 0  -- last SQ tail published to kernel via store_release
  cqHead    : UInt32 := 0  -- userspace CQ head (next CQE to read)
  cqTail    : UInt32 := 0  -- cached kernel CQ tail (may lag behind real cq_tail)
  deriving Repr

namespace RingState

/-- Initialize userspace cursor state from the shared rings. -/
def init {m : Type → Type} [Monad m] [RingMem m] : m RingState := do
  let sqG ← RingMem.sqGeom
  let cqG ← RingMem.cqGeom
  let sqH ← RingMem.loadSqHeadAcquire
  let cqT ← RingMem.loadCqTailAcquire
  return {
    sqGeom    := sqG
    cqGeom    := cqG
    sqHead    := sqH
    sqTail    := sqH
    sqPubTail := sqH
    cqHead    := cqT
    cqTail    := cqT
  }

/-- Number of SQEs written locally since the last `store_release(sq_tail)`. -/
def pendingSubmit (s : RingState) : UInt32 := s.sqTail - s.sqPubTail

/-- Cached free SQ slots available to userspace. -/
def cachedSqFree (s : RingState) : Nat :=
  s.sqGeom.cap - RingGeom.liveCount s.sqHead s.sqTail

/-- Cached unread CQEs available to userspace. -/
def cachedCqReady (s : RingState) : Nat :=
  RingGeom.liveCount s.cqHead s.cqTail

/--
  Try to enqueue an SQE into the Submission Queue.
  Refreshes `sqHead` via `loadSqHeadAcquire` if the cached SQ appears full.
  Returns `none` only if the SQ is genuinely full (`sqTail - sqHead == sqCap`).
  Note: Does NOT yet publish `sqTail` to the kernel (enables zero-syscall batching).
-/
def tryPushSqe {m : Type → Type} [Monad m] [RingMem m]
    (s : RingState) (sqe : RawSqe) : m (Option RingState) := do
  let mut st := s
  if st.cachedSqFree == 0 then
    let freshHead ← RingMem.loadSqHeadAcquire
    st := { st with sqHead := freshHead }
    if st.cachedSqFree == 0 then
      return none
  RingMem.writeSqe st.sqTail sqe
  return some { st with sqTail := st.sqTail + 1 }

/--
  Publish all locally prepared SQEs via `storeSqTailRelease` and call `io_uring_enter`.
  Supports both standard mode and `IORING_SETUP_SQPOLL` (`sqpoll := true`):
    - In `SQPOLL` mode, skips `io_uring_enter` entirely when `minComplete == 0`, `!cqOverflow`,
      and `IORING_SQ_NEED_WAKEUP` is clear (zero-syscall submission!).
    - Passes `IORING_ENTER_SQ_WAKEUP` when `IORING_SQ_NEED_WAKEUP` is set.
    - Passes `IORING_ENTER_GETEVENTS` when `minComplete > 0` or `IORING_SQ_CQ_OVERFLOW` is set.
-/
def submitAndWait {m : Type → Type} [Monad m] [RingMem m]
    (s : RingState) (minComplete : UInt32 := 0) (sqpoll : Bool := false) :
    m (Except String (UInt32 × RingState)) := do
  let toSubmit := s.pendingSubmit
  let mut st := s
  if toSubmit > 0 then
    RingMem.storeSqTailRelease st.sqTail
    st := { st with sqPubTail := st.sqTail }
  let sqFlags ← RingMem.loadSqFlagsAcquire
  let cqOverflow := (sqFlags &&& SqFlags.cqOverflow) != 0
  let needWakeup := sqpoll && ((sqFlags &&& SqFlags.needWakeup) != 0)
  let needEnter :=
    if sqpoll then needWakeup || minComplete > 0 || cqOverflow
    else toSubmit > 0 || minComplete > 0 || cqOverflow
  if !needEnter then
    let freshCqTail ← RingMem.loadCqTailAcquire
    return .ok (0, { st with cqTail := freshCqTail })
  let mut enterFlags : UInt32 :=
    if minComplete > 0 || cqOverflow then EnterFlags.getEvents else EnterFlags.none
  if needWakeup then
    enterFlags := enterFlags ||| EnterFlags.sqWakeup
  let submitArg := if sqpoll then 0 else toSubmit
  match ← RingMem.enter submitArg minComplete enterFlags with
  | .error e => return .error e
  | .ok submitted =>
    let freshSqHead ← RingMem.loadSqHeadAcquire
    let freshCqTail ← RingMem.loadCqTailAcquire
    return .ok (submitted, { st with sqHead := freshSqHead, cqTail := freshCqTail })

/--
  Try to reap a single CQE from the Completion Queue.
  Refreshes `cqTail` via `loadCqTailAcquire` if cached CQ appears empty.
  Publishes the advanced `cqHead` via `storeCqHeadRelease` immediately after reading.
-/
def tryPopCqe {m : Type → Type} [Monad m] [RingMem m]
    (s : RingState) : m (Option (RawCqe × RingState)) := do
  let mut st := s
  if st.cachedCqReady == 0 then
    let freshTail ← RingMem.loadCqTailAcquire
    st := { st with cqTail := freshTail }
    if st.cachedCqReady == 0 then
      return none
  let cqe ← RingMem.readCqe st.cqHead
  let nextHead := st.cqHead + 1
  RingMem.storeCqHeadRelease nextHead
  return some (cqe, { st with cqHead := nextHead })

end RingState

end Uring
