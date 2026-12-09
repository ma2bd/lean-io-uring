/-
  Uring/Spec/RAView.lean

  Tier 2 Formal Specification: Weak-Memory Release-Acquire View Semantics
  for the SPSC `io_uring` Submission/Completion Ring Pair.

  Key modeling features (not merely Sequentially Consistent!):
    - Every shared SQE and CQE ring slot maintains a timestamped write history.
    - Each agent (Userspace, Kernel) maintains a per-slot visibility view (`Fin cap → Nat`).
    - A non-atomic read by an agent with view `v` may non-deterministically return ANY
      historical write with timestamp `ts ≥ v slot`. Thus stale reads occur unless
      proper acquire/release synchronization advances the reader's view to `latestTimestamp`.
    - Atomic `store_release` snapshots the writer's view into the atomic index.
    - Atomic `load_acquire` merges (`max`) the released view into the reader's view.
    - Includes a mechanized negative theorem (`relaxed_sq_tail_loses_visibility`)
      proving that downgrading `store_release(sq_tail)` to `store_relaxed` allows
      the kernel to observe a stale SQE.
-/
import Uring.ABI
import Uring.Spec.Modular

namespace Uring.Spec

/-- Timestamped write history for a single shared ring slot (head is always latest write). -/
structure SlotHistory (α : Type) where
  /-- Monotonic timestamp of the most recent non-atomic write to this slot. -/
  latestTimestamp  : Nat
  /-- Value written by the most recent non-atomic write to this slot. -/
  latestValue : α
  /-- Previous `(timestamp, value)` writes that stale readers may still observe under weak memory. -/
  older     : List (Nat × α) := []
  deriving Repr

namespace SlotHistory

def init {α : Type} [Inhabited α] : SlotHistory α :=
  { latestTimestamp := 0, latestValue := default, older := [] }

/-- Record a new non-atomic write at timestamp `latestTimestamp + 1`. -/
def write {α : Type} (h : SlotHistory α) (v : α) : SlotHistory α :=
  { latestTimestamp  := h.latestTimestamp + 1
    latestValue := v
    older     := (h.latestTimestamp, h.latestValue) :: h.older }

/-- All `(timestamp, value)` entries in this slot's history. -/
def entries {α : Type} (h : SlotHistory α) : List (Nat × α) :=
  (h.latestTimestamp, h.latestValue) :: h.older

/-- Timestamps in `older` are strictly less than `latestTimestamp`. -/
def WellFormed {α : Type} (h : SlotHistory α) : Prop :=
  ∀ p ∈ h.older, p.1 < h.latestTimestamp

theorem WellFormed.init {α : Type} [Inhabited α] : (SlotHistory.init (α := α)).WellFormed := by
  intro p hp
  cases hp

theorem WellFormed.write {α : Type} {h : SlotHistory α} (hwf : h.WellFormed) (v : α) :
    (h.write v).WellFormed := by
  intro p hp
  simp only [SlotHistory.write, List.mem_cons] at hp ⊢
  rcases hp with rfl | hmem
  · omega
  · have := hwf p hmem
    omega

/--
  Weak-memory non-atomic read relation:
  An agent with visibility view `viewTs` may observe any entry `(ts, val)` in the slot's
  history whose timestamp satisfies `viewTs ≤ ts`.
-/
def CanRead {α : Type} (h : SlotHistory α) (viewTs : Nat) (val : α) : Prop :=
  ∃ ts, (ts, val) ∈ h.entries ∧ viewTs ≤ ts

/--
  **Visibility Collapse Lemma:**
  If a well-formed slot is read by an agent whose view has caught up to `latestTimestamp`,
  the ONLY value it can possibly observe is `latestValue` (no stale reads!).
-/
theorem canRead_latest_unique {α : Type} {h : SlotHistory α} (hwf : h.WellFormed)
    {val : α} (hRead : h.CanRead h.latestTimestamp val) : val = h.latestValue := by
  rcases hRead with ⟨ts, hMem, hGe⟩
  simp only [entries, List.mem_cons] at hMem
  rcases hMem with hEq | hOld
  · exact (Prod.mk.inj hEq).2
  · have hLt := hwf (ts, val) hOld
    omega

/-- Stale read witness: with `viewTs = 0`, any older entry (including initial `default`) is readable. -/
theorem canRead_zero_older {α : Type} {h : SlotHistory α} {ts : Nat} {val : α}
    (hOld : (ts, val) ∈ h.older) : h.CanRead 0 val :=
  ⟨ts, List.mem_cons_of_mem _ hOld, Nat.zero_le ts⟩

end SlotHistory

/-- Per-slot visibility view for an agent over a ring of capacity `cap`. -/
abbrev SlotView (cap : Nat) := Fin cap → Nat

namespace SlotView

def zero (cap : Nat) : SlotView cap := fun _ => 0

def update {cap : Nat} (v : SlotView cap) (s : Fin cap) (ts : Nat) : SlotView cap :=
  fun i => if i = s then ts else v i

def merge {cap : Nat} (v₁ v₂ : SlotView cap) : SlotView cap :=
  fun i => max (v₁ i) (v₂ i)

@[simp] theorem update_self {cap : Nat} (v : SlotView cap) (s : Fin cap) (ts : Nat) :
    v.update s ts s = ts := by simp [update]

@[simp] theorem update_other {cap : Nat} (v : SlotView cap) {s i : Fin cap} (ts : Nat)
    (hne : i ≠ s) : v.update s ts i = v i := by simp [update, hne]

@[simp] theorem merge_apply {cap : Nat} (v₁ v₂ : SlotView cap) (i : Fin cap) :
    v₁.merge v₂ i = max (v₁ i) (v₂ i) := rfl

end SlotView

/-- Full shared-memory + userspace + kernel state under Release-Acquire View Semantics. -/
structure RAWorld (sqGeometry cqGeometry : RingGeometry) where
  /-- Shared atomic `sq_head` cursor published by the kernel (`store_release`). -/
  sqHead             : Nat := 0
  /-- SQ visibility view released alongside `sqHead`. -/
  sqHeadReleaseView      : SlotView sqGeometry.cap := SlotView.zero sqGeometry.cap
  /-- Shared atomic `sq_tail` cursor published by userspace (`store_release`). -/
  sqPublishedTail          : Nat := 0
  /-- SQ visibility view released alongside `sqPublishedTail`. -/
  sqTailReleaseView      : SlotView sqGeometry.cap := SlotView.zero sqGeometry.cap
  /-- Shared atomic `cq_head` cursor published by userspace (`store_release`). -/
  cqHead             : Nat := 0
  /-- CQ visibility view released alongside `cqHead`. -/
  cqHeadReleaseView      : SlotView cqGeometry.cap := SlotView.zero cqGeometry.cap
  /-- Shared atomic `cq_tail` cursor published by the kernel (`store_release`). -/
  cqTail             : Nat := 0
  /-- CQ visibility view released alongside `cqTail`. -/
  cqTailReleaseView      : SlotView cqGeometry.cap := SlotView.zero cqGeometry.cap
  /-- Userspace-local SQ tail (may exceed `sqPublishedTail` during zero-syscall batching). -/
  userSqTail         : Nat := 0
  /-- Userspace cached view of kernel `sqHead` (updated via `load_acquire`). -/
  userCachedSqHead   : Nat := 0
  /-- Userspace cached view of kernel `cqTail` (updated via `load_acquire`). -/
  userCachedCqTail   : Nat := 0
  /-- Userspace per-slot SQ visibility view. -/
  userSqView         : SlotView sqGeometry.cap := SlotView.zero sqGeometry.cap
  /-- Userspace per-slot CQ visibility view. -/
  userCqView         : SlotView cqGeometry.cap := SlotView.zero cqGeometry.cap
  /-- Kernel cached view of userspace `sqPublishedTail` (updated via `load_acquire`). -/
  kernelCachedSqTail : Nat := 0
  /-- Kernel cached view of userspace `cqHead` (updated via `load_acquire`). -/
  kernelCachedCqHead : Nat := 0
  /-- Kernel per-slot SQ visibility view. -/
  kernelSqView       : SlotView sqGeometry.cap := SlotView.zero sqGeometry.cap
  /-- Kernel per-slot CQ visibility view. -/
  kernelCqView       : SlotView cqGeometry.cap := SlotView.zero cqGeometry.cap
  /-- SQEs consumed from the SQ ring and currently executing inside the kernel. -/
  inKernel           : List RawSqe := []
  /-- Completed CQEs buffered in the kernel's `IORING_FEAT_NODROP` overflow list. -/
  overflow           : List RawCqe := []
  /-- Shared non-atomic SQE ring slots with full write histories. -/
  sqMem              : Fin sqGeometry.cap → SlotHistory RawSqe := fun _ => SlotHistory.init
  /-- Shared non-atomic CQE ring slots with full write histories. -/
  cqMem              : Fin cqGeometry.cap → SlotHistory RawCqe := fun _ => SlotHistory.init
  /-- Ghost audit trail of all submitted `user_data` tokens. -/
  submitted          : List UInt64 := []
  /-- Ghost audit trail of all CQEs reaped by userspace. -/
  reaped             : List RawCqe := []

namespace RAWorld

def init (sqGeometry cqGeometry : RingGeometry) : RAWorld sqGeometry cqGeometry := {}

/-- Concrete 32-bit ring indices matching the C/Linux kernel shared memory layout. -/
def concreteSqHead {sqG cqG} (w : RAWorld sqG cqG) : UInt32 := UInt32.ofNat w.sqHead
def concreteSqTail {sqG cqG} (w : RAWorld sqG cqG) : UInt32 := UInt32.ofNat w.sqPublishedTail
def concreteCqHead {sqG cqG} (w : RAWorld sqG cqG) : UInt32 := UInt32.ofNat w.cqHead
def concreteCqTail {sqG cqG} (w : RAWorld sqG cqG) : UInt32 := UInt32.ofNat w.cqTail

/-- Helper: update a single slot in ring memory. -/
def writeSqMem {sqG cqG} (w : RAWorld sqG cqG) (s : Fin sqG.cap) (sqe : RawSqe) :
    Fin sqG.cap → SlotHistory RawSqe :=
  fun i => if i = s then (w.sqMem s).write sqe else w.sqMem i

def writeCqMem {sqG cqG} (w : RAWorld sqG cqG) (s : Fin cqG.cap) (cqe : RawCqe) :
    Fin cqG.cap → SlotHistory RawCqe :=
  fun i => if i = s then (w.cqMem s).write cqe else w.cqMem i

end RAWorld

/-- Events of the concurrent User ↔ Kernel SPSC ring transition system. -/
inductive RAEvent where
  /-- Userspace performs `load_acquire(sq_head)` to refresh free SQ capacity. -/
  | userLoadSqHead
  /-- Userspace writes a new SQE into its owned SQ tail slot. -/
  | userWriteSqe (sqe : RawSqe)
  /-- Userspace publishes local SQEs via `store_release(sq_tail)`. -/
  | userPublishSqTail
  /-- Kernel performs `load_acquire(sq_tail)` to observe published SQEs. -/
  | kernelLoadSqTail
  /-- Kernel reads the SQE at `sqHead` and releases the slot via `store_release(sq_head)`. -/
  | kernelConsumeSqe (sqe : RawSqe)
  /-- Kernel completes an in-flight SQE into a matching CQE (appending to `overflow`). -/
  | kernelExec (sqe : RawSqe) (cqe : RawCqe)
  /-- Kernel performs `load_acquire(cq_head)` to refresh free CQ capacity. -/
  | kernelLoadCqHead
  /-- Kernel writes a CQE from `overflow` into `cqTail` and publishes `store_release(cq_tail)`. -/
  | kernelPostCqe (cqe : RawCqe)
  /-- Userspace performs `load_acquire(cq_tail)` to observe newly posted CQEs. -/
  | userLoadCqTail
  /-- Userspace reads the CQE at `cqHead` and releases the slot via `store_release(cq_head)`. -/
  | userReapCqe (cqe : RawCqe)
  deriving Repr

/--
  Small-step operational semantics of the User ↔ Kernel SPSC `io_uring` protocol
  under Release-Acquire weak memory ordering.
-/
inductive RAStep {sqG cqG : RingGeometry} :
    RAWorld sqG cqG → RAEvent → RAWorld sqG cqG → Prop where

  /-- 1. Userspace executes `load_acquire(sq_head)` to discover reclaimed SQ slots. -/
  | userLoadSqHead {w : RAWorld sqG cqG} :
      RAStep w .userLoadSqHead {
        w with
        userCachedSqHead := w.sqHead
        userSqView       := w.userSqView.merge w.sqHeadReleaseView
      }

  /-- 2. Userspace writes an SQE into its owned slot `userSqTail & sqMask`. -/
  | userWriteSqe {w : RAWorld sqG cqG} {sqe : RawSqe}
      (hSpace : w.userSqTail < w.userCachedSqHead + sqG.cap)
      (hFresh : sqe.userData ∉ w.submitted) :
      RAStep w (.userWriteSqe sqe) {
        w with
        sqMem      := w.writeSqMem (sqG.slot (UInt32.ofNat w.userSqTail)) sqe
        userSqView := w.userSqView.update (sqG.slot (UInt32.ofNat w.userSqTail))
                        ((w.sqMem (sqG.slot (UInt32.ofNat w.userSqTail))).latestTimestamp + 1)
        userSqTail := w.userSqTail + 1
        submitted  := sqe.userData :: w.submitted
      }

  /-- 3. Userspace executes `store_release(sq_tail, userSqTail)` to publish prepared SQEs. -/
  | userPublishSqTail {w : RAWorld sqG cqG}
      (hPending : w.sqPublishedTail < w.userSqTail) :
      RAStep w .userPublishSqTail {
        w with
        sqPublishedTail     := w.userSqTail
        sqTailReleaseView := w.userSqView
      }

  /-- 4. Kernel executes `load_acquire(sq_tail)` to acquire newly published SQEs. -/
  | kernelLoadSqTail {w : RAWorld sqG cqG} :
      RAStep w .kernelLoadSqTail {
        w with
        kernelCachedSqTail := w.sqPublishedTail
        kernelSqView       := w.kernelSqView.merge w.sqTailReleaseView
      }

  /-- 5. Kernel reads SQE at `sqHead & sqMask` under its current view, moves it into `inKernel`,
         and executes `store_release(sq_head, sqHead + 1)`. -/
  | kernelConsumeSqe {w : RAWorld sqG cqG} {sqe : RawSqe}
      (hAvail : w.sqHead < w.kernelCachedSqTail)
      (hRead  : (w.sqMem (sqG.slot (UInt32.ofNat w.sqHead))).CanRead
                  (w.kernelSqView (sqG.slot (UInt32.ofNat w.sqHead))) sqe) :
      RAStep w (.kernelConsumeSqe sqe) {
        w with
        sqHead        := w.sqHead + 1
        sqHeadReleaseView := w.kernelSqView
        inKernel      := sqe :: w.inKernel
      }

  /-- 6. Kernel completes any in-flight SQE out-of-order, producing a matching CQE
         into the NODROP completion buffer (`overflow`). -/
  | kernelExec {w : RAWorld sqG cqG} {pre post : List RawSqe} {sqe : RawSqe} {cqe : RawCqe}
      (hInKernel : w.inKernel = pre ++ sqe :: post)
      (hMatch    : cqe.userData = sqe.userData) :
      RAStep w (.kernelExec sqe cqe) {
        w with
        inKernel := pre ++ post
        overflow := cqe :: w.overflow
      }

  /-- 7. Kernel executes `load_acquire(cq_head)` to discover reclaimed CQ slots. -/
  | kernelLoadCqHead {w : RAWorld sqG cqG} :
      RAStep w .kernelLoadCqHead {
        w with
        kernelCachedCqHead := w.cqHead
        kernelCqView       := w.kernelCqView.merge w.cqHeadReleaseView
      }

  /-- 8. Kernel writes a ready CQE into its owned slot `cqTail & cqMask` and publishes
         it via `store_release(cq_tail, cqTail + 1)`. -/
  | kernelPostCqe {w : RAWorld sqG cqG} {pre post : List RawCqe} {cqe : RawCqe}
      (hSpace : w.cqTail < w.kernelCachedCqHead + cqG.cap)
      (hOvf   : w.overflow = pre ++ cqe :: post) :
      RAStep w (.kernelPostCqe cqe) {
        w with
        cqMem         := w.writeCqMem (cqG.slot (UInt32.ofNat w.cqTail)) cqe
        kernelCqView  := w.kernelCqView.update (cqG.slot (UInt32.ofNat w.cqTail))
                           ((w.cqMem (cqG.slot (UInt32.ofNat w.cqTail))).latestTimestamp + 1)
        cqTail        := w.cqTail + 1
        cqTailReleaseView := w.kernelCqView.update (cqG.slot (UInt32.ofNat w.cqTail))
                           ((w.cqMem (cqG.slot (UInt32.ofNat w.cqTail))).latestTimestamp + 1)
        overflow      := pre ++ post
      }

  /-- 9. Userspace executes `load_acquire(cq_tail)` to acquire newly posted CQEs. -/
  | userLoadCqTail {w : RAWorld sqG cqG} :
      RAStep w .userLoadCqTail {
        w with
        userCachedCqTail := w.cqTail
        userCqView       := w.userCqView.merge w.cqTailReleaseView
      }

  /-- 10. Userspace reads CQE at `cqHead & cqMask` under its current view, records it
          as reaped, and executes `store_release(cq_head, cqHead + 1)`. -/
  | userReapCqe {w : RAWorld sqG cqG} {cqe : RawCqe}
      (hAvail : w.cqHead < w.userCachedCqTail)
      (hRead  : (w.cqMem (cqG.slot (UInt32.ofNat w.cqHead))).CanRead
                  (w.userCqView (cqG.slot (UInt32.ofNat w.cqHead))) cqe) :
      RAStep w (.userReapCqe cqe) {
        w with
        cqHead        := w.cqHead + 1
        cqHeadReleaseView := w.userCqView
        reaped        := cqe :: w.reaped
      }

/-- Reflexive-transitive reachability in the weak-memory SPSC ring LTS. -/
inductive RAReach {sqG cqG : RingGeometry} :
    RAWorld sqG cqG → RAWorld sqG cqG → Prop where
  /-- Zero-step reachability (reflexivity). -/
  | refl (w : RAWorld sqG cqG) : RAReach w w
  /-- Append one `RAStep` transition to a reachable trace. -/
  | step {w₁ w₂ w₃ : RAWorld sqG cqG} {e : RAEvent} :
      RAReach w₁ w₂ → RAStep w₂ e w₃ → RAReach w₁ w₃

/-!
  ### Negative Theorem: Relaxed Fence Counterexample

  Demonstrates that our weak-memory model is genuinely non-SC: if userspace
  replaces `store_release(sq_tail)` with a `store_relaxed(sq_tail)` (publishing
  the new tail index WITHOUT releasing `userSqView`), the kernel can legally
  observe a stale `default` SQE (`userData = 0`) instead of the submitted SQE
  (`userData = 42`), losing the submission!
-/

/-- Buggy relaxed publish step: updates `sqPublishedTail` without releasing `userSqView`. -/
def buggyRelaxedPublishSqTail {sqG cqG : RingGeometry} (w : RAWorld sqG cqG) :
    RAWorld sqG cqG :=
  { w with sqPublishedTail := w.userSqTail }  -- BUG: sqTailReleaseView stays stale!

/--
  **Negative Counterexample (Why Release/Acquire Fences Are Strictly Required):**
  If userspace replaces `store_release(sq_tail)` with a `relaxed` store (updating `sqPublishedTail`
  without releasing `userSqView`), the kernel can legally observe a stale `default` SQE
  (`userData = 0`) instead of the submitted SQE (`userData = 42`), losing the submission.
-/
theorem relaxed_sq_tail_loses_visibility (sqG cqG : RingGeometry) :
    let w0 := RAWorld.init sqG cqG
    let sqe := RawSqe.nop 42
    let s0 := sqG.slot (UInt32.ofNat 0)
    -- Step 1: User writes sqe (userData = 42) into slot 0
    let w1 : RAWorld sqG cqG := {
      w0 with
      sqMem      := w0.writeSqMem s0 sqe
      userSqView := w0.userSqView.update s0 1
      userSqTail := 1
      submitted  := [42]
    }
    -- Step 2: BUGGY relaxed store to sq_tail (no release fence!)
    let w2 := buggyRelaxedPublishSqTail w1
    -- Step 3: Kernel does load_acquire(sq_tail), seeing sqPublishedTail = 1
    let w3 : RAWorld sqG cqG := {
      w2 with
      kernelCachedSqTail := w2.sqPublishedTail
      kernelSqView       := w2.kernelSqView.merge w2.sqTailReleaseView
    }
    -- Under weak memory, kernel can read STALE default (userData = 0 ≠ 42)!
    w3.sqHead < w3.kernelCachedSqTail ∧
    (w3.sqMem s0).CanRead (w3.kernelSqView s0) (default : RawSqe) ∧
    (default : RawSqe).userData ≠ sqe.userData := by
  refine ⟨by simp [buggyRelaxedPublishSqTail, RAWorld.init], ?_, by decide⟩
  refine ⟨0, ?_, by simp [buggyRelaxedPublishSqTail, RAWorld.init, SlotView.merge, SlotView.zero]⟩
  simp [buggyRelaxedPublishSqTail, RAWorld.init, RAWorld.writeSqMem,
        SlotHistory.write, SlotHistory.init, SlotHistory.entries]

end Uring.Spec
