/-
  Uring/Spec/Proofs.lean

  Mechanized Proofs (100% pure Lean 4, zero `sorry`s, zero external solvers):
    - T1: Boundedness & 32-Bit Modular Wrap-Around Safety
    - T2: Disjoint Slot Ownership (Data-Race Freedom)
    - T3: Release-Acquire Visibility (Zero Stale Reads; see RAView.lean for relaxed counterexample)
    - T4: Forward Simulation to `AbstractState` & Exact-Once Submission Preservation
          (No Lost, No Duplicated, No Fabricated Submissions under SPSC discipline)
-/
import Uring.Spec.Abstract
import Uring.Spec.Modular
import Uring.Spec.RAView

namespace Uring.Spec

/-! ### Helper Lemmas on `SlotHist`, `SameMultiset`, and `windowVals` -/

/-- Any well-formed slot read with visibility view `≥ latestTs` uniquely returns `latestVal`. -/
theorem SlotHist.canRead_ge_latest_unique {α : Type} {h : SlotHist α} (hwf : h.WellFormed)
    {viewTs : Nat} (hGe : h.latestTs ≤ viewTs)
    {val : α} (hRead : h.CanRead viewTs val) : val = h.latestVal := by
  rcases hRead with ⟨ts, hMem, hView⟩
  simp only [SlotHist.entries, List.mem_cons] at hMem
  rcases hMem with hEq | hOld
  · exact (Prod.mk.inj hEq).2
  · have hLt := hwf (ts, val) hOld
    omega

theorem SameMultiset.map {α β : Type} [DecidableEq α] [DecidableEq β]
    (f : α → β) {xs ys : List α} (h : AbstractState.SameMultiset xs ys) :
    AbstractState.SameMultiset (xs.map f) (ys.map f) := by
  have hPerm : xs.Perm ys := List.perm_iff_count.mpr h
  exact List.perm_iff_count.mp (hPerm.map f)

theorem AbstractReach.trans {s₁ s₂ s₃ : AbstractState}
    (h1 : AbstractReach s₁ s₂) (h2 : AbstractReach s₂ s₃) : AbstractReach s₁ s₃ := by
  induction h2 with
  | refl => exact h1
  | step _ hS ih => exact .step ih hS

/-- Extract the ordered list of latest values occupying ring indices `[lo, hi)`. -/
def windowVals {α : Type} (g : RingGeom) (mem : Fin g.cap → SlotHist α) (lo hi : Nat) : List α :=
  (List.range (hi - lo)).map fun i => (mem (g.slot (UInt32.ofNat (lo + i)))).latestVal

theorem windowVals_empty {α : Type} (g : RingGeom) (mem : Fin g.cap → SlotHist α) (n : Nat) :
    windowVals g mem n n = [] := by
  simp [windowVals]

/-- Peeling the oldest element `lo` off the front of `windowVals g mem lo hi` when `lo < hi`. -/
theorem windowVals_cons {α : Type} (g : RingGeom) (mem : Fin g.cap → SlotHist α)
    {lo hi : Nat} (hlt : lo < hi) :
    windowVals g mem lo hi =
      (mem (g.slot (UInt32.ofNat lo))).latestVal :: windowVals g mem (lo + 1) hi := by
  unfold windowVals
  have hSub : hi - lo = (hi - (lo + 1)) + 1 := by omega
  rw [hSub, List.range_succ_eq_map, List.map_cons, List.map_map]
  simp only [Nat.add_zero]
  congr 1
  apply List.map_congr_left
  intro i _
  dsimp only [Function.comp]
  have hEq : lo + (i + 1) = lo + 1 + i := by omega
  rw [hEq]

/-- Extending the newest end `hi` of `windowVals` by 1. -/
theorem windowVals_snoc {α : Type} (g : RingGeom) (mem : Fin g.cap → SlotHist α)
    {lo hi : Nat} (hle : lo ≤ hi) :
    windowVals g mem lo (hi + 1) =
      windowVals g mem lo hi ++ [(mem (g.slot (UInt32.ofNat hi))).latestVal] := by
  unfold windowVals
  have hSub : hi + 1 - lo = (hi - lo) + 1 := by omega
  rw [hSub, List.range_succ, List.map_append, List.map_singleton]
  have hAdd : lo + (hi - lo) = hi := by omega
  rw [hAdd]

/-- Writing to slot `hi` (disjoint from `[lo, hi)`) leaves `windowVals g mem lo hi` unchanged. -/
theorem windowVals_write_disjoint {α : Type} (g : RingGeom)
    (mem : Fin g.cap → SlotHist α) {lo hi : Nat} (v : α)
    (hBound : hi < lo + g.cap) :
    windowVals g (fun i => if i = g.slot (UInt32.ofNat hi) then (mem i).write v else mem i) lo hi =
      windowVals g mem lo hi := by
  unfold windowVals
  apply List.map_congr_left
  intro i hMem
  have hiLt : i < hi - lo := List.mem_range.mp hMem
  have hNe : g.slot (UInt32.ofNat (lo + i)) ≠ g.slot (UInt32.ofNat hi) :=
    slot_disjoint_split g (by omega) (by omega) (Nat.le_refl hi) hBound
  dsimp only
  rw [ite_eq_right_iff.mpr (fun h => absurd h hNe)]

namespace RAWorld

def sqWindow {sqG cqG} (w : RAWorld sqG cqG) : List RawSqe :=
  windowVals sqG w.sqMem w.sqHead w.userSqTail

def cqWindow {sqG cqG} (w : RAWorld sqG cqG) : List RawCqe :=
  windowVals cqG w.cqMem w.cqHead w.cqTail

/-- All tokens currently tracked anywhere across the two rings, kernel, overflow, and reaped log. -/
def allTrackedTokens {sqG cqG} (w : RAWorld sqG cqG) : List UInt64 :=
  (w.sqWindow ++ w.inKernel).map (·.userData) ++
  (w.cqWindow ++ w.overflow).map (·.userData) ++
  w.reaped.map (·.userData)

end RAWorld

/-! ### Master Inductive Invariant `RAInv` -/

/--
  Master invariant of the weak-memory SPSC `io_uring` protocol combining:
    - T1: Monotonic cursor ordering & ring capacity bounds
    - T3: Slot history well-formedness & release-acquire visibility dominance
-/
structure RAInv {sqG cqG : RingGeom} (w : RAWorld sqG cqG) : Prop where
  /-- Userspace's cached SQ head never leads the shared `sqHead`. -/
  sqCachedLeHead   : w.userCachedSqHead ≤ w.sqHead
  /-- Kernel `sqHead` never leads its cached `sqTail`. -/
  sqHeadLeKernel   : w.sqHead ≤ w.kernelCachedSqTail
  /-- Kernel's cached SQ tail never leads userspace's published `sqPubTail`. -/
  sqKernelLePub    : w.kernelCachedSqTail ≤ w.sqPubTail
  /-- Published `sqPubTail` never leads userspace's local `userSqTail`. -/
  sqPubLeUser      : w.sqPubTail ≤ w.userSqTail
  /-- Live SQ span never exceeds `sqG.cap`. -/
  sqBounded        : w.userSqTail ≤ w.userCachedSqHead + sqG.cap
  /-- Kernel's cached CQ head never leads userspace's `cqHead`. -/
  cqCachedLeHead   : w.kernelCachedCqHead ≤ w.cqHead
  /-- Userspace `cqHead` never leads its cached `cqTail`. -/
  cqHeadLeUser     : w.cqHead ≤ w.userCachedCqTail
  /-- Userspace's cached CQ tail never leads the kernel's `cqTail`. -/
  cqUserLeTail     : w.userCachedCqTail ≤ w.cqTail
  /-- Live CQ span never exceeds `cqG.cap`. -/
  cqBounded        : w.cqTail ≤ w.kernelCachedCqHead + cqG.cap
  /-- Every SQ slot history has strictly older timestamps in `older`. -/
  sqHistWf         : ∀ s, (w.sqMem s).WellFormed
  /-- Every CQ slot history has strictly older timestamps in `older`. -/
  cqHistWf         : ∀ s, (w.cqMem s).WellFormed
  /-- Userspace sees the latest write of every live SQ slot `[sqHead, userSqTail)`. -/
  userSqLive       : ∀ k, w.sqHead ≤ k → k < w.userSqTail →
                       (w.sqMem (sqG.slot (UInt32.ofNat k))).latestTs ≤
                         w.userSqView (sqG.slot (UInt32.ofNat k))
  /-- Released `sqTailRelView` dominates every published live SQ slot `[sqHead, sqPubTail)`. -/
  sqTailRelLive    : ∀ k, w.sqHead ≤ k → k < w.sqPubTail →
                       (w.sqMem (sqG.slot (UInt32.ofNat k))).latestTs ≤
                         w.sqTailRelView (sqG.slot (UInt32.ofNat k))
  /-- Kernel's `kernelSqView` dominates every acquired SQ slot `[sqHead, kernelCachedSqTail)`. -/
  kernelSqLive     : ∀ k, w.sqHead ≤ k → k < w.kernelCachedSqTail →
                       (w.sqMem (sqG.slot (UInt32.ofNat k))).latestTs ≤
                         w.kernelSqView (sqG.slot (UInt32.ofNat k))
  /-- Kernel sees the latest write of every live CQ slot `[cqHead, cqTail)`. -/
  kernelCqLive     : ∀ j, w.cqHead ≤ j → j < w.cqTail →
                       (w.cqMem (cqG.slot (UInt32.ofNat j))).latestTs ≤
                         w.kernelCqView (cqG.slot (UInt32.ofNat j))
  /-- Released `cqTailRelView` dominates every live CQ slot `[cqHead, cqTail)`. -/
  cqTailRelLive    : ∀ j, w.cqHead ≤ j → j < w.cqTail →
                       (w.cqMem (cqG.slot (UInt32.ofNat j))).latestTs ≤
                         w.cqTailRelView (cqG.slot (UInt32.ofNat j))
  /-- Userspace's `userCqView` dominates every acquired CQ slot `[cqHead, userCachedCqTail)`. -/
  userCqLive       : ∀ j, w.cqHead ≤ j → j < w.userCachedCqTail →
                       (w.cqMem (cqG.slot (UInt32.ofNat j))).latestTs ≤
                         w.userCqView (cqG.slot (UInt32.ofNat j))

theorem RAInv.init (sqG cqG : RingGeom) : RAInv (RAWorld.init sqG cqG) where
  sqCachedLeHead := Nat.le_refl 0
  sqHeadLeKernel := Nat.le_refl 0
  sqKernelLePub  := Nat.le_refl 0
  sqPubLeUser    := Nat.le_refl 0
  sqBounded      := Nat.zero_le _
  cqCachedLeHead := Nat.le_refl 0
  cqHeadLeUser   := Nat.le_refl 0
  cqUserLeTail   := Nat.le_refl 0
  cqBounded      := Nat.zero_le _
  sqHistWf       := fun _ => SlotHist.WellFormed.init
  cqHistWf       := fun _ => SlotHist.WellFormed.init
  userSqLive     := fun _ h1 h2 => by dsimp [RAWorld.init] at h1 h2; omega
  sqTailRelLive  := fun _ h1 h2 => by dsimp [RAWorld.init] at h1 h2; omega
  kernelSqLive   := fun _ h1 h2 => by dsimp [RAWorld.init] at h1 h2; omega
  kernelCqLive   := fun _ h1 h2 => by dsimp [RAWorld.init] at h1 h2; omega
  cqTailRelLive  := fun _ h1 h2 => by dsimp [RAWorld.init] at h1 h2; omega
  userCqLive     := fun _ h1 h2 => by dsimp [RAWorld.init] at h1 h2; omega

/-- Every `RAStep` preserves `RAInv`. -/
theorem RAStep.preserves_inv {sqG cqG : RingGeom} {w w' : RAWorld sqG cqG} {e : RAEvent}
    (hInv : RAInv w) (hStep : RAStep w e w') : RAInv w' := by
  cases hStep with
  | userLoadSqHead =>
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> dsimp only
    · exact Nat.le_refl _
    · exact hInv.sqHeadLeKernel
    · exact hInv.sqKernelLePub
    · exact hInv.sqPubLeUser
    · have := hInv.sqCachedLeHead; have := hInv.sqBounded; omega
    · exact hInv.cqCachedLeHead
    · exact hInv.cqHeadLeUser
    · exact hInv.cqUserLeTail
    · exact hInv.cqBounded
    · exact hInv.sqHistWf
    · exact hInv.cqHistWf
    · intro k h1 h2; exact Nat.le_trans (hInv.userSqLive k h1 h2) (Nat.le_max_left _ _)
    · exact hInv.sqTailRelLive
    · exact hInv.kernelSqLive
    · exact hInv.kernelCqLive
    · exact hInv.cqTailRelLive
    · exact hInv.userCqLive
  | @userWriteSqe sqe hSpace _ =>
    let s := sqG.slot (UInt32.ofNat w.userSqTail)
    have hBound : w.userSqTail < w.sqHead + sqG.cap := by
      have := hInv.sqCachedLeHead; omega
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> dsimp only
    · exact hInv.sqCachedLeHead
    · exact hInv.sqHeadLeKernel
    · exact hInv.sqKernelLePub
    · have := hInv.sqPubLeUser; omega
    · omega
    · exact hInv.cqCachedLeHead
    · exact hInv.cqHeadLeUser
    · exact hInv.cqUserLeTail
    · exact hInv.cqBounded
    · intro i
      dsimp only [RAWorld.writeSqMem]
      split
      · exact (hInv.sqHistWf s).write sqe
      · exact hInv.sqHistWf i
    · exact hInv.cqHistWf
    · intro k h1 h2
      dsimp only [RAWorld.writeSqMem]
      by_cases hk : k = w.userSqTail
      · subst hk
        simp [SlotHist.write]
      · have hlt : k < w.userSqTail := by omega
        have hNe : sqG.slot (UInt32.ofNat k) ≠ s :=
          slot_disjoint_split sqG h1 hlt (Nat.le_refl _) hBound
        rw [ite_eq_right_iff.mpr (fun h => absurd h hNe), SlotView.update_other _ _ hNe]
        exact hInv.userSqLive k h1 hlt
    · intro k h1 h2
      have hlt : k < w.userSqTail := by have := hInv.sqPubLeUser; omega
      have hNe : sqG.slot (UInt32.ofNat k) ≠ s :=
        slot_disjoint_split sqG h1 hlt (Nat.le_refl _) hBound
      dsimp only [RAWorld.writeSqMem]
      rw [ite_eq_right_iff.mpr (fun h => absurd h hNe)]
      exact hInv.sqTailRelLive k h1 h2
    · intro k h1 h2
      have hlt : k < w.userSqTail := by
        have := hInv.sqKernelLePub; have := hInv.sqPubLeUser; omega
      have hNe : sqG.slot (UInt32.ofNat k) ≠ s :=
        slot_disjoint_split sqG h1 hlt (Nat.le_refl _) hBound
      dsimp only [RAWorld.writeSqMem]
      rw [ite_eq_right_iff.mpr (fun h => absurd h hNe)]
      exact hInv.kernelSqLive k h1 h2
    · exact hInv.kernelCqLive
    · exact hInv.cqTailRelLive
    · exact hInv.userCqLive
  | userPublishSqTail hPending =>
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> dsimp only
    · exact hInv.sqCachedLeHead
    · exact hInv.sqHeadLeKernel
    · have := hInv.sqKernelLePub; omega
    · exact Nat.le_refl _
    · exact hInv.sqBounded
    · exact hInv.cqCachedLeHead
    · exact hInv.cqHeadLeUser
    · exact hInv.cqUserLeTail
    · exact hInv.cqBounded
    · exact hInv.sqHistWf
    · exact hInv.cqHistWf
    · exact hInv.userSqLive
    · exact hInv.userSqLive
    · exact hInv.kernelSqLive
    · exact hInv.kernelCqLive
    · exact hInv.cqTailRelLive
    · exact hInv.userCqLive
  | kernelLoadSqTail =>
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> dsimp only
    · exact hInv.sqCachedLeHead
    · have := hInv.sqHeadLeKernel; have := hInv.sqKernelLePub; omega
    · exact Nat.le_refl _
    · exact hInv.sqPubLeUser
    · exact hInv.sqBounded
    · exact hInv.cqCachedLeHead
    · exact hInv.cqHeadLeUser
    · exact hInv.cqUserLeTail
    · exact hInv.cqBounded
    · exact hInv.sqHistWf
    · exact hInv.cqHistWf
    · exact hInv.userSqLive
    · exact hInv.sqTailRelLive
    · intro k h1 h2; exact Nat.le_trans (hInv.sqTailRelLive k h1 h2) (Nat.le_max_right _ _)
    · exact hInv.kernelCqLive
    · exact hInv.cqTailRelLive
    · exact hInv.userCqLive
  | kernelConsumeSqe hAvail _ =>
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> dsimp only
    · have := hInv.sqCachedLeHead; omega
    · omega
    · exact hInv.sqKernelLePub
    · exact hInv.sqPubLeUser
    · exact hInv.sqBounded
    · exact hInv.cqCachedLeHead
    · exact hInv.cqHeadLeUser
    · exact hInv.cqUserLeTail
    · exact hInv.cqBounded
    · exact hInv.sqHistWf
    · exact hInv.cqHistWf
    · intro k h1 h2; exact hInv.userSqLive k (by omega) h2
    · intro k h1 h2; exact hInv.sqTailRelLive k (by omega) h2
    · intro k h1 h2; exact hInv.kernelSqLive k (by omega) h2
    · exact hInv.kernelCqLive
    · exact hInv.cqTailRelLive
    · exact hInv.userCqLive
  | kernelExec _ _ =>
    exact ⟨hInv.sqCachedLeHead, hInv.sqHeadLeKernel, hInv.sqKernelLePub, hInv.sqPubLeUser,
           hInv.sqBounded, hInv.cqCachedLeHead, hInv.cqHeadLeUser, hInv.cqUserLeTail,
           hInv.cqBounded, hInv.sqHistWf, hInv.cqHistWf, hInv.userSqLive, hInv.sqTailRelLive,
           hInv.kernelSqLive, hInv.kernelCqLive, hInv.cqTailRelLive, hInv.userCqLive⟩
  | kernelLoadCqHead =>
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> dsimp only
    · exact hInv.sqCachedLeHead
    · exact hInv.sqHeadLeKernel
    · exact hInv.sqKernelLePub
    · exact hInv.sqPubLeUser
    · exact hInv.sqBounded
    · exact Nat.le_refl _
    · exact hInv.cqHeadLeUser
    · exact hInv.cqUserLeTail
    · have := hInv.cqCachedLeHead; have := hInv.cqBounded; omega
    · exact hInv.sqHistWf
    · exact hInv.cqHistWf
    · exact hInv.userSqLive
    · exact hInv.sqTailRelLive
    · exact hInv.kernelSqLive
    · intro j h1 h2; exact Nat.le_trans (hInv.kernelCqLive j h1 h2) (Nat.le_max_left _ _)
    · exact hInv.cqTailRelLive
    · exact hInv.userCqLive
  | @kernelPostCqe _ _ cqe hSpace _ =>
    let s := cqG.slot (UInt32.ofNat w.cqTail)
    have hBound : w.cqTail < w.cqHead + cqG.cap := by
      have := hInv.cqCachedLeHead; omega
    have hLive : ∀ j, w.cqHead ≤ j → j < w.cqTail + 1 →
        ((w.writeCqMem s cqe) (cqG.slot (UInt32.ofNat j))).latestTs ≤
          (w.kernelCqView.update s ((w.cqMem s).latestTs + 1)) (cqG.slot (UInt32.ofNat j)) := by
      intro j h1 h2
      dsimp only [RAWorld.writeCqMem]
      by_cases hj : j = w.cqTail
      · subst hj
        simp [s, SlotHist.write]
      · have hlt : j < w.cqTail := by omega
        have hNe : cqG.slot (UInt32.ofNat j) ≠ s :=
          slot_disjoint_split cqG h1 hlt (Nat.le_refl _) hBound
        rw [ite_eq_right_iff.mpr (fun h => absurd h hNe), SlotView.update_other _ _ hNe]
        exact hInv.kernelCqLive j h1 hlt
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> dsimp only
    · exact hInv.sqCachedLeHead
    · exact hInv.sqHeadLeKernel
    · exact hInv.sqKernelLePub
    · exact hInv.sqPubLeUser
    · exact hInv.sqBounded
    · exact hInv.cqCachedLeHead
    · exact hInv.cqHeadLeUser
    · have := hInv.cqUserLeTail; omega
    · omega
    · exact hInv.sqHistWf
    · intro i
      dsimp only [RAWorld.writeCqMem]
      split
      · exact (hInv.cqHistWf s).write cqe
      · exact hInv.cqHistWf i
    · exact hInv.userSqLive
    · exact hInv.sqTailRelLive
    · exact hInv.kernelSqLive
    · exact hLive
    · exact hLive
    · intro j h1 h2
      have hlt : j < w.cqTail := by have := hInv.cqUserLeTail; omega
      have hNe : cqG.slot (UInt32.ofNat j) ≠ s :=
        slot_disjoint_split cqG h1 hlt (Nat.le_refl _) hBound
      dsimp only [RAWorld.writeCqMem]
      rw [ite_eq_right_iff.mpr (fun h => absurd h hNe)]
      exact hInv.userCqLive j h1 h2
  | userLoadCqTail =>
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> dsimp only
    · exact hInv.sqCachedLeHead
    · exact hInv.sqHeadLeKernel
    · exact hInv.sqKernelLePub
    · exact hInv.sqPubLeUser
    · exact hInv.sqBounded
    · exact hInv.cqCachedLeHead
    · have := hInv.cqHeadLeUser; have := hInv.cqUserLeTail; omega
    · exact Nat.le_refl _
    · exact hInv.cqBounded
    · exact hInv.sqHistWf
    · exact hInv.cqHistWf
    · exact hInv.userSqLive
    · exact hInv.sqTailRelLive
    · exact hInv.kernelSqLive
    · exact hInv.kernelCqLive
    · exact hInv.cqTailRelLive
    · intro j h1 h2; exact Nat.le_trans (hInv.cqTailRelLive j h1 h2) (Nat.le_max_right _ _)
  | userReapCqe hAvail _ =>
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> dsimp only
    · exact hInv.sqCachedLeHead
    · exact hInv.sqHeadLeKernel
    · exact hInv.sqKernelLePub
    · exact hInv.sqPubLeUser
    · exact hInv.sqBounded
    · have := hInv.cqCachedLeHead; omega
    · omega
    · exact hInv.cqUserLeTail
    · exact hInv.cqBounded
    · exact hInv.sqHistWf
    · exact hInv.cqHistWf
    · exact hInv.userSqLive
    · exact hInv.sqTailRelLive
    · exact hInv.kernelSqLive
    · intro j h1 h2; exact hInv.kernelCqLive j (by omega) h2
    · intro j h1 h2; exact hInv.cqTailRelLive j (by omega) h2
    · intro j h1 h2; exact hInv.userCqLive j (by omega) h2

/-- Every state reachable from `RAWorld.init` satisfies the master invariant `RAInv`. -/
theorem RAReach.inv {sqG cqG : RingGeom} {w : RAWorld sqG cqG}
    (hReach : RAReach (RAWorld.init sqG cqG) w) : RAInv w := by
  induction hReach with
  | refl => exact RAInv.init sqG cqG
  | step _ hStep ih => exact hStep.preserves_inv ih

/-! ### Theorem T1: Boundedness & 32-Bit Modular Wrap-Around Safety -/

/--
  **T1 (Boundedness & 32-Bit Modular Wrap-Around Safety):**
  In every reachable weak-memory ring state, concrete 32-bit `UInt32` ring differences
  `(concreteSqTail - concreteSqHead).toNat` and `(concreteCqTail - concreteCqHead).toNat`
  equal the exact unbounded `Nat` live counts and never exceed ring capacity.
-/
theorem T1_bounded_and_wrap_safe {sqG cqG : RingGeom} {w : RAWorld sqG cqG}
    (hReach : RAReach (RAWorld.init sqG cqG) w) :
    RingGeom.liveCount w.concreteSqHead w.concreteSqTail = w.sqPubTail - w.sqHead ∧
    w.sqPubTail - w.sqHead ≤ sqG.cap ∧
    RingGeom.liveCount w.concreteCqHead w.concreteCqTail = w.cqTail - w.cqHead ∧
    w.cqTail - w.cqHead ≤ cqG.cap := by
  have h := hReach.inv
  have hSqLe : w.sqHead ≤ w.sqPubTail := by
    have := h.sqHeadLeKernel; have := h.sqKernelLePub; omega
  have hSqBd : w.sqPubTail - w.sqHead ≤ sqG.cap := by
    have := h.sqCachedLeHead; have := h.sqPubLeUser; have := h.sqBounded; omega
  have hCqLe : w.cqHead ≤ w.cqTail := by
    have := h.cqHeadLeUser; have := h.cqUserLeTail; omega
  have hCqBd : w.cqTail - w.cqHead ≤ cqG.cap := by
    have := h.cqCachedLeHead; have := h.cqBounded; omega
  exact ⟨
    liveCount_ofNat_eq sqG hSqLe hSqBd,
    hSqBd,
    liveCount_ofNat_eq cqG hCqLe hCqBd,
    hCqBd
  ⟩

/-! ### Theorem T2: Disjoint Slot Ownership (Data-Race Freedom) -/

/-- Userspace owns SQ slots in `[userSqTail, userCachedSqHead + sqCap)`. -/
def UserOwnsSqSlot {sqG cqG} (w : RAWorld sqG cqG) (s : Fin sqG.cap) : Prop :=
  ∃ u, w.userSqTail ≤ u ∧ u < w.userCachedSqHead + sqG.cap ∧ sqG.slot (UInt32.ofNat u) = s

/-- Kernel owns SQ slots in `[sqHead, sqPubTail)`. -/
def KernelOwnsSqSlot {sqG cqG} (w : RAWorld sqG cqG) (s : Fin sqG.cap) : Prop :=
  ∃ k, w.sqHead ≤ k ∧ k < w.sqPubTail ∧ sqG.slot (UInt32.ofNat k) = s

/-- Kernel owns CQ slots in `[cqTail, kernelCachedCqHead + cqCap)`. -/
def KernelOwnsCqSlot {sqG cqG} (w : RAWorld sqG cqG) (s : Fin cqG.cap) : Prop :=
  ∃ u, w.cqTail ≤ u ∧ u < w.kernelCachedCqHead + cqG.cap ∧ cqG.slot (UInt32.ofNat u) = s

/-- Userspace owns CQ slots in `[cqHead, cqTail)`. -/
def UserOwnsCqSlot {sqG cqG} (w : RAWorld sqG cqG) (s : Fin cqG.cap) : Prop :=
  ∃ k, w.cqHead ≤ k ∧ k < w.cqTail ∧ cqG.slot (UInt32.ofNat k) = s

/--
  **T2a (Disjoint SQ Slot Ownership / Data-Race Freedom):**
  In every reachable state, no Submission Queue slot is simultaneously owned by userspace
  and the kernel.
-/
theorem T2_disjoint_sq_ownership {sqG cqG : RingGeom} {w : RAWorld sqG cqG}
    (hReach : RAReach (RAWorld.init sqG cqG) w) (s : Fin sqG.cap) :
    ¬ (UserOwnsSqSlot w s ∧ KernelOwnsSqSlot w s) := by
  have h := hReach.inv
  rintro ⟨⟨u, hu1, hu2, hus⟩, ⟨k, hk1, hk2, hks⟩⟩
  have hNe : sqG.slot (UInt32.ofNat k) ≠ sqG.slot (UInt32.ofNat u) := by
    have := h.sqCachedLeHead
    have := h.sqPubLeUser
    exact slot_disjoint_split sqG hk1 hk2 (by omega) (by omega)
  exact hNe (hks.trans hus.symm)

/--
  **T2b (Disjoint CQ Slot Ownership / Data-Race Freedom):**
  In every reachable state, no Completion Queue slot is simultaneously owned by the kernel
  and userspace.
-/
theorem T2_disjoint_cq_ownership {sqG cqG : RingGeom} {w : RAWorld sqG cqG}
    (hReach : RAReach (RAWorld.init sqG cqG) w) (s : Fin cqG.cap) :
    ¬ (KernelOwnsCqSlot w s ∧ UserOwnsCqSlot w s) := by
  have h := hReach.inv
  rintro ⟨⟨u, hu1, hu2, hus⟩, ⟨k, hk1, hk2, hks⟩⟩
  have hNe : cqG.slot (UInt32.ofNat k) ≠ cqG.slot (UInt32.ofNat u) := by
    have := h.cqCachedLeHead
    exact slot_disjoint_split cqG hk1 hk2 hu1 (by omega)
  exact hNe (hks.trans hus.symm)

/-! ### Theorem T3: Release-Acquire Visibility (Zero Stale Reads) -/

/--
  **T3a (Release-Acquire SQ Visibility):**
  Whenever the kernel reads an acquired SQ slot at `sqHead`, the weak-memory `CanRead`
  relation collapses uniquely to the exact `RawSqe` written by userspace (zero stale reads).
-/
theorem T3_kernel_consume_exact_sqe {sqG cqG : RingGeom} {w : RAWorld sqG cqG}
    (hInv : RAInv w) {sqe : RawSqe}
    (hAvail : w.sqHead < w.kernelCachedSqTail)
    (hRead : (w.sqMem (sqG.slot (UInt32.ofNat w.sqHead))).CanRead
               (w.kernelSqView (sqG.slot (UInt32.ofNat w.sqHead))) sqe) :
    sqe = (w.sqMem (sqG.slot (UInt32.ofNat w.sqHead))).latestVal :=
  SlotHist.canRead_ge_latest_unique
    (hInv.sqHistWf _)
    (hInv.kernelSqLive w.sqHead (Nat.le_refl _) hAvail)
    hRead

/--
  **T3b (Release-Acquire CQ Visibility):**
  Whenever userspace reads an acquired CQ slot at `cqHead`, the weak-memory `CanRead`
  relation collapses uniquely to the exact `RawCqe` written by the kernel (zero stale reads).
-/
theorem T3_user_reap_exact_cqe {sqG cqG : RingGeom} {w : RAWorld sqG cqG}
    (hInv : RAInv w) {cqe : RawCqe}
    (hAvail : w.cqHead < w.userCachedCqTail)
    (hRead : (w.cqMem (cqG.slot (UInt32.ofNat w.cqHead))).CanRead
               (w.userCqView (cqG.slot (UInt32.ofNat w.cqHead))) cqe) :
    cqe = (w.cqMem (cqG.slot (UInt32.ofNat w.cqHead))).latestVal :=
  SlotHist.canRead_ge_latest_unique
    (hInv.cqHistWf _)
    (hInv.userCqLive w.cqHead (Nat.le_refl _) hAvail)
    hRead

/-! ### Theorem T4: Forward Simulation to `AbstractState` & Exact-Once Conservation -/

/-- Forward simulation relation connecting weak-memory ring state `w` to idealized `abs`. -/
structure SimRel {sqG cqG : RingGeom} (w : RAWorld sqG cqG) (abs : AbstractState) : Prop where
  /-- Submitted token logs match identically. -/
  submittedEq  : w.submitted = abs.submitted
  /-- Live SQ window plus in-kernel ops match `abs.pending` as a multiset. -/
  pendingEq    : AbstractState.SameMultiset (w.sqWindow ++ w.inKernel) abs.pending
  /-- Live CQ window plus `IORING_FEAT_NODROP` overflow match `abs.completed` as a multiset. -/
  completedEq  : AbstractState.SameMultiset (w.cqWindow ++ w.overflow) abs.completed
  /-- Reaped CQE logs match identically. -/
  reapedEq     : w.reaped = abs.reaped

theorem SimRel.init (sqG cqG : RingGeom) :
    SimRel (RAWorld.init sqG cqG) AbstractState.empty where
  submittedEq := rfl
  pendingEq   := fun _ => by simp [RAWorld.init, RAWorld.sqWindow, windowVals_empty, AbstractState.empty]
  completedEq := fun _ => by simp [RAWorld.init, RAWorld.cqWindow, windowVals_empty, AbstractState.empty]
  reapedEq    := rfl

/-- Helper: if `x ∈ xs` and `SameMultiset xs ys`, then `ys = pre ++ x :: post`. -/
private theorem split_of_sameMultiset_mem {α : Type} [DecidableEq α]
    {xs ys : List α} {x : α} (hEq : AbstractState.SameMultiset xs ys) (hMem : x ∈ xs) :
    ∃ pre post, ys = pre ++ x :: post := by
  have hPos : 0 < xs.count x := List.count_pos_iff.mpr hMem
  rw [hEq x] at hPos
  exact List.append_of_mem (List.count_pos_iff.mp hPos)

/-- Single-step forward simulation: every `RAStep` simulates 0 or 1 `AbstractStep`s. -/
theorem raStep_simulates {sqG cqG : RingGeom} {w w' : RAWorld sqG cqG}
    {abs : AbstractState} {e : RAEvent}
    (hInv : RAInv w) (hSim : SimRel w abs) (hStep : RAStep w e w') :
    ∃ abs', AbstractReach abs abs' ∧ SimRel w' abs' := by
  cases hStep with
  | userLoadSqHead =>
    exact ⟨abs, .refl abs, {
      submittedEq := hSim.submittedEq
      pendingEq   := hSim.pendingEq
      completedEq := hSim.completedEq
      reapedEq    := hSim.reapedEq
    }⟩
  | userPublishSqTail _ =>
    exact ⟨abs, .refl abs, {
      submittedEq := hSim.submittedEq
      pendingEq   := hSim.pendingEq
      completedEq := hSim.completedEq
      reapedEq    := hSim.reapedEq
    }⟩
  | kernelLoadSqTail =>
    exact ⟨abs, .refl abs, {
      submittedEq := hSim.submittedEq
      pendingEq   := hSim.pendingEq
      completedEq := hSim.completedEq
      reapedEq    := hSim.reapedEq
    }⟩
  | kernelLoadCqHead =>
    exact ⟨abs, .refl abs, {
      submittedEq := hSim.submittedEq
      pendingEq   := hSim.pendingEq
      completedEq := hSim.completedEq
      reapedEq    := hSim.reapedEq
    }⟩
  | userLoadCqTail =>
    exact ⟨abs, .refl abs, {
      submittedEq := hSim.submittedEq
      pendingEq   := hSim.pendingEq
      completedEq := hSim.completedEq
      reapedEq    := hSim.reapedEq
    }⟩
  | userWriteSqe hSpace hFresh =>
    rename_i sqe
    have hFreshAbs : sqe.userData ∉ abs.submitted := by
      rw [← hSim.submittedEq]; exact hFresh
    let abs' : AbstractState := {
      abs with
      submitted := sqe.userData :: abs.submitted
      pending   := sqe :: abs.pending
    }
    refine ⟨abs', .step (.refl abs) (.submit hFreshAbs), ?_⟩
    have hLe : w.sqHead ≤ w.userSqTail := by
      have := hInv.sqHeadLeKernel; have := hInv.sqKernelLePub; have := hInv.sqPubLeUser; omega
    have hBound : w.userSqTail < w.sqHead + sqG.cap := by
      have := hInv.sqCachedLeHead; omega
    have hWin :
        windowVals sqG (w.writeSqMem (sqG.slot (UInt32.ofNat w.userSqTail)) sqe)
          w.sqHead (w.userSqTail + 1) = w.sqWindow ++ [sqe] := by
      rw [windowVals_snoc sqG _ hLe]
      have hDisj := windowVals_write_disjoint sqG w.sqMem sqe hBound
      have hFunEq : (fun i => if i = sqG.slot (UInt32.ofNat w.userSqTail) then
                      (w.sqMem i).write sqe else w.sqMem i) =
                    w.writeSqMem (sqG.slot (UInt32.ofNat w.userSqTail)) sqe := by
        funext i
        dsimp [RAWorld.writeSqMem]
        split <;> simp_all
      rw [← hFunEq, hDisj]
      simp [RAWorld.sqWindow, SlotHist.write]
    exact {
      submittedEq := by simp [abs', hSim.submittedEq]
      pendingEq   := by
        intro x
        change ((windowVals sqG (w.writeSqMem (sqG.slot (UInt32.ofNat w.userSqTail)) sqe)
                  w.sqHead (w.userSqTail + 1) ++ w.inKernel).count x) = (sqe :: abs.pending).count x
        rw [hWin]
        have h0 := hSim.pendingEq x
        simp only [List.count_append, List.count_cons, List.count_nil] at h0 ⊢
        omega
      completedEq := hSim.completedEq
      reapedEq    := hSim.reapedEq
    }
  | kernelConsumeSqe hAvail hRead =>
    rename_i sqe
    have hSqeEq : sqe = (w.sqMem (sqG.slot (UInt32.ofNat w.sqHead))).latestVal :=
      T3_kernel_consume_exact_sqe hInv hAvail hRead
    have hLt : w.sqHead < w.userSqTail := by
      have := hInv.sqKernelLePub; have := hInv.sqPubLeUser; omega
    have hWinCons : w.sqWindow = sqe :: windowVals sqG w.sqMem (w.sqHead + 1) w.userSqTail := by
      rw [RAWorld.sqWindow, windowVals_cons sqG w.sqMem hLt, ← hSqeEq]
    exact ⟨abs, .refl abs, {
      submittedEq := hSim.submittedEq
      pendingEq   := by
        intro x
        have h0 := hSim.pendingEq x
        rw [hWinCons] at h0
        change ((windowVals sqG w.sqMem (w.sqHead + 1) w.userSqTail ++ sqe :: w.inKernel).count x) =
               abs.pending.count x
        simp only [List.count_append, List.count_cons] at h0 ⊢
        omega
      completedEq := hSim.completedEq
      reapedEq    := hSim.reapedEq
    }⟩
  | kernelExec hInKernel hMatch =>
    rename_i pre post sqe cqe
    have hMemPend : sqe ∈ w.sqWindow ++ w.inKernel := by
      rw [hInKernel]; simp
    obtain ⟨aPre, aPost, hAbsPend⟩ := split_of_sameMultiset_mem hSim.pendingEq hMemPend
    let abs' : AbstractState := {
      abs with
      pending   := aPre ++ aPost
      completed := cqe :: abs.completed
    }
    refine ⟨abs', .step (.refl abs) (.kernelExec hAbsPend hMatch), ?_⟩
    exact {
      submittedEq := hSim.submittedEq
      pendingEq   := by
        intro x
        have h0 := hSim.pendingEq x
        rw [hInKernel, hAbsPend] at h0
        change ((w.sqWindow ++ (pre ++ post)).count x) = (aPre ++ aPost).count x
        simp only [List.count_append, List.count_cons] at h0 ⊢
        omega
      completedEq := by
        intro x
        have h0 := hSim.completedEq x
        change ((w.cqWindow ++ cqe :: w.overflow).count x) = (cqe :: abs.completed).count x
        simp only [List.count_append, List.count_cons] at h0 ⊢
        omega
      reapedEq    := hSim.reapedEq
    }
  | kernelPostCqe hSpace hOvf =>
    rename_i pre post cqe
    have hLe : w.cqHead ≤ w.cqTail := by
      have := hInv.cqHeadLeUser; have := hInv.cqUserLeTail; omega
    have hBound : w.cqTail < w.cqHead + cqG.cap := by
      have := hInv.cqCachedLeHead; omega
    have hWin :
        windowVals cqG (w.writeCqMem (cqG.slot (UInt32.ofNat w.cqTail)) cqe)
          w.cqHead (w.cqTail + 1) = w.cqWindow ++ [cqe] := by
      rw [windowVals_snoc cqG _ hLe]
      have hDisj := windowVals_write_disjoint cqG w.cqMem cqe hBound
      have hFunEq : (fun i => if i = cqG.slot (UInt32.ofNat w.cqTail) then
                      (w.cqMem i).write cqe else w.cqMem i) =
                    w.writeCqMem (cqG.slot (UInt32.ofNat w.cqTail)) cqe := by
        funext i
        dsimp [RAWorld.writeCqMem]
        split <;> simp_all
      rw [← hFunEq, hDisj]
      simp [RAWorld.cqWindow, SlotHist.write]
    exact ⟨abs, .refl abs, {
      submittedEq := hSim.submittedEq
      pendingEq   := hSim.pendingEq
      completedEq := by
        intro x
        have h0 := hSim.completedEq x
        rw [hOvf] at h0
        change ((windowVals cqG (w.writeCqMem (cqG.slot (UInt32.ofNat w.cqTail)) cqe)
                  w.cqHead (w.cqTail + 1) ++ (pre ++ post)).count x) = abs.completed.count x
        rw [hWin]
        simp only [List.count_append, List.count_cons, List.count_nil] at h0 ⊢
        omega
      reapedEq    := hSim.reapedEq
    }⟩
  | userReapCqe hAvail hRead =>
    rename_i cqe
    have hCqeEq : cqe = (w.cqMem (cqG.slot (UInt32.ofNat w.cqHead))).latestVal :=
      T3_user_reap_exact_cqe hInv hAvail hRead
    have hLt : w.cqHead < w.cqTail := by
      have := hInv.cqUserLeTail; omega
    have hWinCons : w.cqWindow = cqe :: windowVals cqG w.cqMem (w.cqHead + 1) w.cqTail := by
      rw [RAWorld.cqWindow, windowVals_cons cqG w.cqMem hLt, ← hCqeEq]
    have hMemComp : cqe ∈ w.cqWindow ++ w.overflow := by
      rw [hWinCons]; simp
    obtain ⟨aPre, aPost, hAbsComp⟩ := split_of_sameMultiset_mem hSim.completedEq hMemComp
    let abs' : AbstractState := {
      abs with
      completed := aPre ++ aPost
      reaped    := cqe :: abs.reaped
    }
    refine ⟨abs', .step (.refl abs) (.reap hAbsComp), ?_⟩
    exact {
      submittedEq := hSim.submittedEq
      pendingEq   := hSim.pendingEq
      completedEq := by
        intro x
        have h0 := hSim.completedEq x
        rw [hWinCons, hAbsComp] at h0
        change ((windowVals cqG w.cqMem (w.cqHead + 1) w.cqTail ++ w.overflow).count x) =
               (aPre ++ aPost).count x
        simp only [List.count_append, List.count_cons] at h0 ⊢
        omega
      reapedEq    := by simp [abs', hSim.reapedEq]
    }

/--
  **T4a (Forward Simulation / Refinement Theorem):**
  Every reachable state of the weak-memory release-acquire SPSC `io_uring` protocol
  refines a reachable state of the idealized atomic multiset specification `AbstractState`.
-/
theorem T4_raReach_simulates_abstract {sqG cqG : RingGeom} {w : RAWorld sqG cqG}
    (hReach : RAReach (RAWorld.init sqG cqG) w) :
    ∃ abs, AbstractReach AbstractState.empty abs ∧ SimRel w abs := by
  induction hReach with
  | refl =>
    exact ⟨AbstractState.empty, .refl _, SimRel.init sqG cqG⟩
  | step hPrev hStep ih =>
    obtain ⟨abs, hAbsReach, hSim⟩ := ih
    obtain ⟨abs', hAbsStep, hSim'⟩ := raStep_simulates hPrev.inv hSim hStep
    exact ⟨abs', hAbsReach.trans hAbsStep, hSim'⟩

/--
  **T4b (Headline Theorem — No Lost, Duplicated, or Fabricated Submissions):**
  Under the SPSC release-acquire discipline (with `IORING_FEAT_NODROP`), for ANY
  reachable state `w` of the `io_uring` ring pair:
    1. Every submitted token is unique (`w.submitted.Nodup`);
    2. The multiset of all tracked tokens across
       `(SQ ring ⊎ inKernel ⊎ CQ ring ⊎ overflow ⊎ reaped)` equals `w.submitted`
       — no submission is ever lost, duplicated, or fabricated;
    3. Every reaped completion has a unique token (`Nodup`);
    4. Every reaped completion corresponds to a previously submitted operation.
-/
theorem T4_no_lost_or_duplicated_submissions {sqG cqG : RingGeom} {w : RAWorld sqG cqG}
    (hReach : RAReach (RAWorld.init sqG cqG) w) :
    w.submitted.Nodup ∧
    AbstractState.SameMultiset w.allTrackedTokens w.submitted ∧
    (w.reaped.map (·.userData)).Nodup ∧
    (∀ cqe ∈ w.reaped, cqe.userData ∈ w.submitted) := by
  obtain ⟨abs, hAbsReach, hSim⟩ := T4_raReach_simulates_abstract hReach
  have hCons : abs.Conserved := hAbsReach.conserved
  have hAllEq : AbstractState.SameMultiset w.allTrackedTokens abs.allTokens := by
    unfold RAWorld.allTrackedTokens AbstractState.allTokens
    have hP := SameMultiset.map (·.userData) hSim.pendingEq
    have hC := SameMultiset.map (·.userData) hSim.completedEq
    intro x
    simp only [List.count_append, hP x, hC x, hSim.reapedEq]
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [hSim.submittedEq]; exact hCons.submittedNodup
  · rw [hSim.submittedEq]; exact hAllEq.trans hCons.tokenConservation
  · rw [hSim.reapedEq]; exact hCons.reaped_nodup
  · intro cqe hMem
    rw [hSim.submittedEq]
    rw [hSim.reapedEq] at hMem
    exact hCons.reaped_subset_submitted hMem

end Uring.Spec
