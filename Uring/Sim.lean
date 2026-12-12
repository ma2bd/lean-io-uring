/-
  Uring/Sim.lean

  Pure in-memory kernel simulator implementing `RingMem` for deterministic
  testing on any OS (including macOS) and adversarial completion-reordering tests.
-/
import Uring.ABI
import Uring.RingMem

namespace Uring

/-- Kernel completion scheduling order for adversarial testing. -/
inductive SimOrder where
  /-- Complete submitted SQEs in FIFO submission order. -/
  | fifo
  /-- Complete submitted SQEs in reverse LIFO order (adversarial reordering). -/
  | lifo
  deriving Repr, BEq

/-- Pure state of the simulated kernel + shared SQ/CQ rings. -/
structure SimWorld where
  /-- Submission Queue power-of-two geometry. -/
  sqGeometry    : RingGeometry
  /-- Completion Queue power-of-two geometry. -/
  cqGeometry    : RingGeometry
  /-- Kernel-owned SQ head cursor. -/
  sqHead    : UInt32 := 0
  /-- Userspace-published SQ tail cursor. -/
  sqTail    : UInt32 := 0
  /-- Shared `sq_flags` word (`IORING_SQ_CQ_OVERFLOW`). -/
  sqFlags   : UInt32 := 0
  /-- Userspace-published CQ head cursor. -/
  cqHead    : UInt32 := 0
  /-- Kernel-published CQ tail cursor. -/
  cqTail    : UInt32 := 0
  /-- Backing array of SQE ring slots. -/
  sqes      : Array RawSqe
  /-- Backing array of CQE ring slots. -/
  cqes      : Array RawCqe
  /-- Kernel overflow queue modeling `IORING_FEAT_NODROP`. -/
  overflow  : List RawCqe := []
  /-- Completion ordering policy (`fifo` or adversarial `lifo`). -/
  order     : SimOrder := .fifo
  deriving Repr

namespace SimWorld

def init (sqGeometry cqGeometry : RingGeometry) (order : SimOrder := .fifo) : SimWorld := {
  sqGeometry := sqGeometry
  cqGeometry := cqGeometry
  sqes   := Array.replicate sqGeometry.cap default
  cqes   := Array.replicate cqGeometry.cap default
  order  := order
}

/-- Execute a single simulated SQE into a CQE (M0 supports `nop`; M1 adds I/O ops). -/
def evalSqe (sqe : RawSqe) : RawCqe :=
  if sqe.opcode == Opcode.nop.toUInt8 then
    { userData := sqe.userData, res := 0, flags := 0 }
  else
    -- -ENOSYS (38) for opcodes not yet modeled in M0 simulator
    { userData := sqe.userData, res := -38, flags := 0 }

/-- Push a CQE into the CQ ring or into the kernel overflow list (NODROP semantics). -/
def pushCqe (w : SimWorld) (cqe : RawCqe) : SimWorld :=
  let live := RingGeometry.liveCount w.cqHead w.cqTail
  if live < w.cqGeometry.cap then
    let idx := (w.cqGeometry.slot w.cqTail).val
    { w with
      cqes   := w.cqes.set! idx cqe
      cqTail := w.cqTail + 1 }
  else
    { w with
      overflow := w.overflow ++ [cqe]
      sqFlags  := w.sqFlags ||| SqFlags.cqOverflow }

/-- Flush as many kernel overflow CQEs as currently fit in the CQ ring. -/
def flushOverflow (w : SimWorld) : SimWorld :=
  let rec go (world : SimWorld) (fuel : Nat) : SimWorld :=
    match fuel, world.overflow with
    | 0, _ => world
    | _, [] => { world with sqFlags := world.sqFlags &&& (~~~SqFlags.cqOverflow) }
    | fuel' + 1, cqe :: rest =>
      let live := RingGeometry.liveCount world.cqHead world.cqTail
      if live < world.cqGeometry.cap then
        let idx := (world.cqGeometry.slot world.cqTail).val
        let world' := { world with
          cqes     := world.cqes.set! idx cqe
          cqTail   := world.cqTail + 1
          overflow := rest }
        go world' fuel'
      else
        world
  go w w.overflow.length

/-- Kernel consumes up to `toSubmit` SQEs from `[sqHead, sqTail)` and produces CQEs. -/
def kernelEnter (w : SimWorld) (toSubmit : UInt32) : UInt32 × SimWorld :=
  let avail := RingGeometry.liveCount w.sqHead w.sqTail
  let n := min toSubmit.toNat avail
  -- Consume n SQEs and advance sqHead
  let rec consume (world : SimWorld) (rem : Nat) (acc : List RawSqe) : SimWorld × List RawSqe :=
    match rem with
    | 0 => (world, acc)
    | rem' + 1 =>
      let idx := (world.sqGeometry.slot world.sqHead).val
      let sqe := world.sqes[idx]!
      consume { world with sqHead := world.sqHead + 1 } rem' (sqe :: acc)
  let (w1, revSqes) := consume w n []
  let ordered := match w1.order with
    | .fifo => revSqes.reverse
    | .lifo => revSqes
  let w2 := ordered.foldl (fun acc sqe => acc.pushCqe (evalSqe sqe)) w1
  let w3 := w2.flushOverflow
  (UInt32.ofNat n, w3)

end SimWorld

abbrev SimM := StateT SimWorld Id

instance : RingMem SimM where
  sqGeometry := return (← get).sqGeometry
  cqGeometry := return (← get).cqGeometry
  loadSqHeadAcquire := return (← get).sqHead
  storeSqTailRelease v := modify fun w => { w with sqTail := v }
  fullFence := pure ()
  loadSqFlagsAcquire := return (← get).sqFlags
  loadCqTailAcquire := return (← get).cqTail
  storeCqHeadRelease v := modify fun w => { w with cqHead := v }
  writeSqe slotIdx sqe := modify fun w =>
    let idx := (w.sqGeometry.slot slotIdx).val
    { w with sqes := w.sqes.set! idx sqe }
  readCqe slotIdx := do
    let w ← get
    let idx := (w.cqGeometry.slot slotIdx).val
    return w.cqes[idx]!
  enter toSubmit _minComplete _flags := do
    let w ← get
    let (submitted, w') := w.kernelEnter toSubmit
    set w'
    return .ok submitted

end Uring
