/-
  Uring/Spec/Ownership.lean

  Theorem T5 (Buffer Ownership, Cancellation Drain Safety, and Generational ABA Rejection):
  Proved directly against the executable `RegionState` (`Uring/Region.lean`) and
  `InFlightTable` (`Uring/Core.lean`) in 100% pure Lean 4 (zero `sorry`s, zero extra axioms):

    - T5a: Userspace `checkUserOwned` always rejects `kernelInFlight` slots (DMA race freedom).
    - T5b: `markCancelling` transitions `kernelInFlight tok → cancelling tok` WITHOUT restoring
           userspace access (cancellation does not prematurely expose a buffer before CQE drain).
    - T5c: `reclaimFromKernel` succeeds only with the exact matching token `tok`, restores
           `userOwned`, and leaves all other slots untouched.
    - T5d: `inFlightCount = 0` iff NO slot in the arena is `kernelInFlight` or `cancelling`
           (soundness of the `unregister` / `destroy` safety gate).
    - T5e: `InFlightTable.insert` + `complete` round-trip returns the exact stored entry.
    - T5f: Re-completing an already-completed token is always rejected (generational ABA prevention).
-/
import Uring.RegionState
import Uring.Core

namespace Uring.Spec

/-! ### Part A: `RegionState` Ownership & Cancellation Drain Safety (T5a–T5d) -/

/--
  **T5a (No Userspace Access While Kernel Owns Buffer):**
  If slot `s` is `kernelInFlight tok`, `RegionState.checkUserOwned` always rejects
  userspace reads/writes.
-/
theorem T5a_no_user_access_while_in_flight (rs : RegionState) (s : SlotId) (tok : UInt64)
    (hSt : rs.stateOf s = some (.kernelInFlight tok)) :
    ∃ msg, rs.checkUserOwned s = .error msg := by
  unfold RegionState.checkUserOwned
  rw [hSt]
  exact ⟨_, rfl⟩

/--
  **T5b (Cancellation Does Not Prematurely Reclaim Buffer):**
  Calling `markCancelling s tok` moves `s` from `kernelInFlight tok` to `cancelling tok`,
  so userspace `checkUserOwned s` STILL returns `.error` until the original CQE is reaped.
-/
theorem T5b_cancel_still_blocks_user_access {rs rs' : RegionState} {s : SlotId} {tok : UInt64}
    (hCancel : rs.markCancelling s tok = .ok rs') :
    rs'.stateOf s = some (.cancelling tok) ∧
    (∃ msg, rs'.checkUserOwned s = .error msg) := by
  unfold RegionState.markCancelling at hCancel
  split at hCancel
  · rename_i hLt
    cases hEq : rs.states[s.index.toNat] with
    | free => simp [hEq] at hCancel
    | userOwned => simp [hEq] at hCancel
    | cancelling _ => simp [hEq] at hCancel
    | kernelInFlight t =>
      simp only [hEq] at hCancel
      by_cases hTok : (t == tok) = true
      · simp only [hTok, ↓reduceIte, Except.ok.injEq] at hCancel
        subst hCancel
        have hState : ({ rs with states := rs.states.set s.index.toNat (.cancelling tok) }).stateOf s =
                      some (.cancelling tok) := by
          unfold RegionState.stateOf
          simp [hLt]
        refine ⟨hState, ?_⟩
        unfold RegionState.checkUserOwned
        rw [hState]
        exact ⟨_, rfl⟩
      · simp [hTok] at hCancel
  · simp at hCancel

/--
  **T5c (Token-Checked Kernel Reclamation):**
  `reclaimFromKernel s tok` succeeds only when `s` was `kernelInFlight tok` or `cancelling tok`
  with the exact matching token `tok`, restores `s` to `userOwned`, and preserves every other slot.
-/
theorem T5c_reclaim_exact_token {rs rs' : RegionState} {s : SlotId} {tok : UInt64}
    (hRec : rs.reclaimFromKernel s tok = .ok rs') :
    (rs.stateOf s = some (.kernelInFlight tok) ∨ rs.stateOf s = some (.cancelling tok)) ∧
    rs'.stateOf s = some .userOwned ∧
    rs'.checkUserOwned s = .ok () ∧
    (∀ s', s' ≠ s → rs'.stateOf s' = rs.stateOf s') := by
  unfold RegionState.reclaimFromKernel at hRec
  split at hRec
  · rename_i hLt
    cases hEq : rs.states[s.index.toNat] with
    | free => simp [hEq] at hRec
    | userOwned => simp [hEq] at hRec
    | kernelInFlight t =>
      simp only [hEq] at hRec
      by_cases hTok : (t == tok) = true
      · have hTEq : t = tok := beq_iff_eq.mp hTok
        subst hTEq
        simp only [hTok, ↓reduceIte, Except.ok.injEq] at hRec
        subst hRec
        have hOld : rs.stateOf s = some (.kernelInFlight t) := by
          unfold RegionState.stateOf
          simp [hLt, hEq]
        have hNew : ({ rs with states := rs.states.set s.index.toNat .userOwned }).stateOf s =
                    some .userOwned := by
          unfold RegionState.stateOf
          simp [hLt]
        refine ⟨Or.inl hOld, hNew, ?_, ?_⟩
        · unfold RegionState.checkUserOwned; rw [hNew]
        · intro s' hNe
          have hIdxNe : s.index.toNat ≠ s'.index.toNat := by
            intro hE
            apply hNe
            cases s; cases s'
            simp only [SlotId.mk.injEq]
            exact (UInt32.toNat_inj.mp hE).symm
          unfold RegionState.stateOf
          simp [hIdxNe]
      · simp [hTok] at hRec
    | cancelling t =>
      simp only [hEq] at hRec
      by_cases hTok : (t == tok) = true
      · have hTEq : t = tok := beq_iff_eq.mp hTok
        subst hTEq
        simp only [hTok, ↓reduceIte, Except.ok.injEq] at hRec
        subst hRec
        have hOld : rs.stateOf s = some (.cancelling t) := by
          unfold RegionState.stateOf
          simp [hLt, hEq]
        have hNew : ({ rs with states := rs.states.set s.index.toNat .userOwned }).stateOf s =
                    some .userOwned := by
          unfold RegionState.stateOf
          simp [hLt]
        refine ⟨Or.inr hOld, hNew, ?_, ?_⟩
        · unfold RegionState.checkUserOwned; rw [hNew]
        · intro s' hNe
          have hIdxNe : s.index.toNat ≠ s'.index.toNat := by
            intro hE
            apply hNe
            cases s; cases s'
            simp only [SlotId.mk.injEq]
            exact (UInt32.toNat_inj.mp hE).symm
          unfold RegionState.stateOf
          simp [hIdxNe]
      · simp [hTok] at hRec
  · simp at hRec

/-- Predicate: slot state is currently owned by the Linux kernel (`kernelInFlight` or `cancelling`). -/
def isKernelOwned : BufferState → Bool
  | .kernelInFlight _ | .cancelling _ => true
  | .free | .userOwned => false

private theorem foldl_kernel_count_eq (xs : List BufferState) (acc : Nat) :
    xs.foldl (fun a st => match st with | .kernelInFlight _ | .cancelling _ => a + 1 | _ => a) acc =
    acc + (xs.filter isKernelOwned).length := by
  induction xs generalizing acc with
  | nil => simp
  | cons x t ih =>
    cases x <;> simp [List.filter, isKernelOwned, ih] <;> omega

/--
  **T5d (Soundness of Teardown / Unregister Gate):**
  `rs.inFlightCount = 0` holds if and only if NO slot in the `RegionState` is currently
  `kernelInFlight` or `cancelling`. Thus `RegionPool.unregister` and `RegionPool.destroy`
  can never unmap memory still accessible to kernel DMA.
-/
theorem T5d_zero_inFlightCount_iff_no_kernel_slots (rs : RegionState) :
    rs.inFlightCount = 0 ↔
      ∀ (i : Nat) (h : i < rs.states.size), isKernelOwned rs.states[i] = false := by
  have hCount : rs.inFlightCount = (rs.states.toList.filter isKernelOwned).length := by
    unfold RegionState.inFlightCount
    rw [← Array.foldl_toList]
    exact (foldl_kernel_count_eq rs.states.toList 0).trans (Nat.zero_add _)
  rw [hCount, List.length_eq_zero_iff, List.filter_eq_nil_iff]
  constructor
  · intro hNil i hLt
    have hMem : rs.states[i] ∈ rs.states.toList := Array.getElem_mem_toList hLt
    have hNot := hNil rs.states[i] hMem
    cases hB : isKernelOwned rs.states[i]
    · rfl
    · exact absurd hB hNot
  · intro hAll st hMem
    obtain ⟨i, hLt, hGet⟩ := List.mem_iff_getElem.mp hMem
    have hLtArr : i < rs.states.size := by simpa using hLt
    have hEq : rs.states[i] = st := by
      have := Array.getElem_toList hLtArr
      rw [← this, hGet]
    rw [← hEq]
    simp [hAll i hLtArr]

/-- Count of `.free` slots in `rs.states`. -/
def freeSlotCount (rs : RegionState) : Nat :=
  (rs.states.toList.filter fun | .free => true | _ => false).length

/-- Count of `.userOwned` slots in `rs.states`. -/
def userOwnedCount (rs : RegionState) : Nat :=
  (rs.states.toList.filter fun | .userOwned => true | _ => false).length

private theorem list_bufState_partition (xs : List BufferState) :
    (xs.filter fun | .free => true | _ => false).length +
    (xs.filter fun | .userOwned => true | _ => false).length +
    (xs.filter isKernelOwned).length = xs.length := by
  induction xs with
  | nil => simp
  | cons x t ih =>
    cases x <;> simp [List.filter, isKernelOwned] <;> omega

/--
  **T5g (Global Slot Partition Conservation):**
  For every `RegionState`, the three disjoint ownership pools partition the arena exactly:
  `freeSlotCount rs + userOwnedCount rs + rs.inFlightCount = rs.states.size`.
-/
theorem T5g_slot_partition_conservation (rs : RegionState) :
    freeSlotCount rs + userOwnedCount rs + rs.inFlightCount = rs.states.size := by
  have hCount : rs.inFlightCount = (rs.states.toList.filter isKernelOwned).length := by
    unfold RegionState.inFlightCount
    rw [← Array.foldl_toList]
    exact (foldl_kernel_count_eq rs.states.toList 0).trans (Nat.zero_add _)
  unfold freeSlotCount userOwnedCount
  rw [hCount, list_bufState_partition]
  exact Array.length_toList

/-- Helper: setting a kernel-owned slot to `.userOwned` strictly decreases `inFlightCount` by 1. -/
private theorem filter_set_kernel_to_user (xs : List BufferState) (i : Nat) (hLt : i < xs.length)
    (hK : isKernelOwned xs[i] = true) :
    ((xs.set i .userOwned).filter isKernelOwned).length + 1 =
      (xs.filter isKernelOwned).length := by
  induction xs generalizing i with
  | nil => simp at hLt
  | cons x t ih =>
    cases i with
    | zero =>
      simp only [List.getElem_cons_zero] at hK
      cases x <;> simp [isKernelOwned] at hK
      · simp [List.set, List.filter, isKernelOwned]
      · simp [List.set, List.filter, isKernelOwned]
    | succ i' =>
      simp only [List.length_cons] at hLt
      simp only [List.getElem_cons_succ] at hK
      have hSub := ih i' (by omega) hK
      cases x <;> simp [List.set, List.filter, isKernelOwned] <;> omega

/--
  **T7 (Drain Progress & Termination / Liveness):**
  Every successful `reclaimFromKernel` strictly decreases `inFlightCount` by 1.
  Consequently, under weak kernel fairness (every kernel-owned slot eventually yields its
  matching CQE), draining terminates in at most `rs.inFlightCount` steps at a state with
  `inFlightCount = 0` and zero kernel-owned slots (`T5d`).
-/
theorem T7_reclaim_decreases_inFlightCount {rs rs' : RegionState} {s : SlotId} {tok : UInt64}
    (hRec : rs.reclaimFromKernel s tok = .ok rs') :
    rs'.inFlightCount + 1 = rs.inFlightCount := by
  have hCount : ∀ r : RegionState, r.inFlightCount = (r.states.toList.filter isKernelOwned).length := by
    intro r
    unfold RegionState.inFlightCount
    rw [← Array.foldl_toList]
    exact (foldl_kernel_count_eq r.states.toList 0).trans (Nat.zero_add _)
  rw [hCount rs', hCount rs]
  unfold RegionState.reclaimFromKernel at hRec
  split at hRec
  · rename_i hLt
    have hLtL : s.index.toNat < rs.states.toList.length := by simpa using hLt
    cases hEq : rs.states[s.index.toNat] with
    | free => simp [hEq] at hRec
    | userOwned => simp [hEq] at hRec
    | kernelInFlight t =>
      simp only [hEq] at hRec
      by_cases hTok : (t == tok) = true
      · simp only [hTok, ↓reduceIte, Except.ok.injEq] at hRec
        subst hRec
        have hK : isKernelOwned rs.states.toList[s.index.toNat] = true := by
          rw [Array.getElem_toList hLt, hEq]; rfl
        have hSet : (rs.states.set s.index.toNat .userOwned).toList =
                    rs.states.toList.set s.index.toNat .userOwned := Array.toList_set ..
        dsimp only
        rw [hSet]
        exact filter_set_kernel_to_user rs.states.toList s.index.toNat hLtL hK
      · simp [hTok] at hRec
    | cancelling t =>
      simp only [hEq] at hRec
      by_cases hTok : (t == tok) = true
      · simp only [hTok, ↓reduceIte, Except.ok.injEq] at hRec
        subst hRec
        have hK : isKernelOwned rs.states.toList[s.index.toNat] = true := by
          rw [Array.getElem_toList hLt, hEq]; rfl
        have hSet : (rs.states.set s.index.toNat .userOwned).toList =
                    rs.states.toList.set s.index.toNat .userOwned := Array.toList_set ..
        dsimp only
        rw [hSet]
        exact filter_set_kernel_to_user rs.states.toList s.index.toNat hLtL hK
      · simp [hTok] at hRec
  · simp at hRec

/-- Weak-fairness drain relation: one CQE reclaims one kernel-owned slot via `reclaimFromKernel`. -/
inductive DrainStep : RegionState → RegionState → Prop where
  /-- Single CQE reclamation step transitioning one kernel-owned slot to `userOwned`. -/
  | reclaim {rs rs' : RegionState} {s : SlotId} {tok : UInt64}
      (hRec : rs.reclaimFromKernel s tok = .ok rs') : DrainStep rs rs'

/-- Multi-step drain reachability with explicit step count `n`. -/
inductive DrainSteps : Nat → RegionState → RegionState → Prop where
  /-- Zero drain steps (already at target state). -/
  | zero (rs : RegionState) : DrainSteps 0 rs rs
  /-- Prepend one `DrainStep` before an `n`-step drain sequence. -/
  | succ {n : Nat} {r₁ r₂ r₃ : RegionState} :
      DrainStep r₁ r₂ → DrainSteps n r₂ r₃ → DrainSteps (n + 1) r₁ r₃

/--
  **T7b (Bounded Drain Termination Theorem):**
  From any `RegionState` `rs` whose slot array fits in `UInt32` (`rs.states.size ≤ UInt32.size`),
  there exists a finite sequence of exactly `rs.inFlightCount` `DrainStep`s reaching a clean state
  `rs'` with `rs'.inFlightCount = 0` and zero kernel-owned slots.
-/
theorem T7_drain_terminates (rs : RegionState) (hBound : rs.states.size ≤ UInt32.size) :
    ∃ rs', DrainSteps rs.inFlightCount rs rs' ∧
      rs'.inFlightCount = 0 ∧
      ∀ (i : Nat) (h : i < rs'.states.size), isKernelOwned rs'.states[i] = false := by
  suffices hGen : ∀ n (r : RegionState), r.states.size ≤ UInt32.size → r.inFlightCount = n →
      ∃ r', DrainSteps n r r' ∧ r'.inFlightCount = 0 by
    obtain ⟨rs', hSteps, hZero⟩ := hGen rs.inFlightCount rs hBound rfl
    exact ⟨rs', hSteps, hZero, (T5d_zero_inFlightCount_iff_no_kernel_slots rs').mp hZero⟩
  intro n
  induction n with
  | zero =>
    intro r _ hZ
    exact ⟨r, .zero r, hZ⟩
  | succ n' ih =>
    intro r hBd hCnt
    have hPos : r.inFlightCount ≠ 0 := by omega
    have hEx : ∃ (i : Nat) (h : i < r.states.size), isKernelOwned r.states[i] = true := by
      have hNotAll := fun hAll => hPos ((T5d_zero_inFlightCount_iff_no_kernel_slots r).mpr hAll)
      have hDec : (List.range r.states.size).any (fun i =>
          if h : i < r.states.size then isKernelOwned r.states[i] else false) = true := by
        cases hB : (List.range r.states.size).any (fun i =>
            if h : i < r.states.size then isKernelOwned r.states[i] else false)
        · exfalso
          apply hNotAll
          intro i hLt
          have hMem : i ∈ List.range r.states.size := List.mem_range.mpr hLt
          have hFalse := List.any_eq_false.mp hB i hMem
          simpa [hLt] using hFalse
        · rfl
      obtain ⟨i, hMem, hTrue⟩ := List.any_eq_true.mp hDec
      have hLt : i < r.states.size := List.mem_range.mp hMem
      exact ⟨i, hLt, by simpa [hLt] using hTrue⟩
    obtain ⟨i, hLt, hK⟩ := hEx
    let s : SlotId := ⟨UInt32.ofNat i⟩
    have hIdx : s.index.toNat = i := by
      change (UInt32.ofNat i).toNat = i
      rw [UInt32.toNat_ofNat']
      exact Nat.mod_eq_of_lt (Nat.lt_of_lt_of_le hLt hBd)
    have hLtS : s.index.toNat < r.states.size := by rw [hIdx]; exact hLt
    cases hEq : r.states[i] with
    | free => simp [hEq, isKernelOwned] at hK
    | userOwned => simp [hEq, isKernelOwned] at hK
    | kernelInFlight tok =>
      let r2 : RegionState := { r with states := r.states.set s.index.toNat .userOwned }
      have hRec : r.reclaimFromKernel s tok = .ok r2 := by
        unfold RegionState.reclaimFromKernel
        have hEqS : r.states[s.index.toNat] = .kernelInFlight tok := by
          simpa [hIdx] using hEq
        simp [hLtS, hEqS, r2]
      have hDec := T7_reclaim_decreases_inFlightCount hRec
      have hCnt2 : r2.inFlightCount = n' := by omega
      have hBd2 : r2.states.size ≤ UInt32.size := by
        simpa [r2] using hBd
      obtain ⟨r3, hSteps, hZero⟩ := ih r2 hBd2 hCnt2
      exact ⟨r3, .succ (.reclaim hRec) hSteps, hZero⟩
    | cancelling tok =>
      let r2 : RegionState := { r with states := r.states.set s.index.toNat .userOwned }
      have hRec : r.reclaimFromKernel s tok = .ok r2 := by
        unfold RegionState.reclaimFromKernel
        have hEqS : r.states[s.index.toNat] = .cancelling tok := by
          simpa [hIdx] using hEq
        simp [hLtS, hEqS, r2]
      have hDec := T7_reclaim_decreases_inFlightCount hRec
      have hCnt2 : r2.inFlightCount = n' := by omega
      have hBd2 : r2.states.size ≤ UInt32.size := by
        simpa [r2] using hBd
      obtain ⟨r3, hSteps, hZero⟩ := ih r2 hBd2 hCnt2
      exact ⟨r3, .succ (.reclaim hRec) hSteps, hZero⟩

/-! ### Part B: `InFlightTable` Round-Trip & Generational ABA Rejection (T5e–T5f) -/

/-- Helper: `UserData.genMask.toNat = 2^48 - 1`. -/
private theorem genMask_toNat : UserData.genMask.toNat = 2 ^ 48 - 1 := by decide

/-- Helper: `(g &&& UserData.genMask).toNat = g.toNat % 2^48`. -/
private theorem and_genMask_toNat (g : UInt64) :
    (g &&& UserData.genMask).toNat = g.toNat % 2 ^ 48 := by
  rw [UInt64.toNat_and, genMask_toNat, Nat.and_two_pow_sub_one_eq_mod]

/-- Masking a generation already `< UserData.genLimit` (`2^48`) is the identity. -/
theorem genMask_eq_self {g : UInt64} (h : g.toNat < UserData.genLimit) :
    g &&& UserData.genMask = g := by
  apply UInt64.toNat_inj.mp
  rw [and_genMask_toNat]
  exact Nat.mod_eq_of_lt h

/-- Pure-kernel bit-level proof that `UserData.pack g idx` preserves the lower 16-bit `slotIdx`. -/
theorem userData_pack_slotIndex (g : UInt64) (idx : UInt16) :
    UserData.slotIndex (UserData.pack g idx) = idx := by
  apply UInt16.toNat_inj.mp
  apply Nat.eq_of_testBit_eq
  intro k
  unfold UserData.slotIndex UserData.pack
  have hMask : (g &&& UserData.genMask).toNat < 2 ^ 48 := by
    rw [and_genMask_toNat]; exact Nat.mod_lt _ (by decide)
  have hi : idx.toNat < 2 ^ 16 := idx.toNat_lt
  have hShift : ((g &&& UserData.genMask) <<< 16).toNat = (g &&& UserData.genMask).toNat <<< 16 := by
    rw [UInt64.toNat_shiftLeft]
    have hMod : (16 : UInt64).toNat % 64 = 16 := by decide
    rw [hMod]
    have hLt : (g &&& UserData.genMask).toNat <<< 16 < 2 ^ 64 := by
      rw [Nat.shiftLeft_eq]; omega
    exact Nat.mod_eq_of_lt hLt
  rw [UInt64.toNat_toUInt16, UInt64.toNat_or, hShift, UInt16.toNat_toUInt64]
  rw [Nat.testBit_mod_two_pow, Nat.testBit_or, Nat.testBit_shiftLeft]
  by_cases hk : k < 16
  · have hGe : ¬ (16 ≤ k) := by omega
    simp [hk, hGe]
  · have hIdxBit : idx.toNat.testBit k = false :=
      Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le hi (Nat.pow_le_pow_right (by decide) (by omega)))
    simp [hk, hIdxBit]

/-- Pure-kernel bit-level proof that `UserData.pack g idx` preserves the upper 48-bit `generation`. -/
theorem userData_pack_generation (g : UInt64) (idx : UInt16) :
    UserData.generation (UserData.pack g idx) = g &&& UserData.genMask := by
  apply UInt64.toNat_inj.mp
  apply Nat.eq_of_testBit_eq
  intro k
  unfold UserData.generation UserData.pack
  have hMask : (g &&& UserData.genMask).toNat < 2 ^ 48 := by
    rw [and_genMask_toNat]; exact Nat.mod_lt _ (by decide)
  have hi : idx.toNat < 2 ^ 16 := idx.toNat_lt
  have hShift : ((g &&& UserData.genMask) <<< 16).toNat = (g &&& UserData.genMask).toNat <<< 16 := by
    rw [UInt64.toNat_shiftLeft]
    have hMod : (16 : UInt64).toNat % 64 = 16 := by decide
    rw [hMod]
    have hLt : (g &&& UserData.genMask).toNat <<< 16 < 2 ^ 64 := by
      rw [Nat.shiftLeft_eq]; omega
    exact Nat.mod_eq_of_lt hLt
  rw [UInt64.toNat_shiftRight, UInt64.toNat_or, hShift, UInt16.toNat_toUInt64]
  have hMod : (16 : UInt64).toNat % 64 = 16 := by decide
  rw [hMod, Nat.testBit_shiftRight, Nat.testBit_or, Nat.testBit_shiftLeft]
  have hGe : 16 ≤ 16 + k := by omega
  have hSub : 16 + k - 16 = k := by omega
  have hIdxBit : idx.toNat.testBit (16 + k) = false :=
    Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le hi (Nat.pow_le_pow_right (by decide) hGe))
  simp [hGe, hSub, hIdxBit]

/-- Idempotence of 48-bit generation masking. -/
theorem genMask_idempotent (g : UInt64) :
    (g &&& UserData.genMask) &&& UserData.genMask = g &&& UserData.genMask := by
  apply genMask_eq_self
  rw [and_genMask_toNat]
  exact Nat.mod_lt _ (by decide)

/--
  **T5e (Generational Table Insert → Complete Round-Trip):**
  Inserting `entry` into `InFlightTable` returns a token `tok` such that
  `complete tok` immediately recovers the exact `entry` and restores `inFlight`.
-/
theorem T5e_table_insert_complete_roundtrip {α : Type}
    {t t1 : InFlightTable α} {entry : InFlightEntry α} {tok : UInt64}
    (hIns : t.insert entry = some (tok, t1)) :
    ∃ t2, t1.complete tok = .ok (entry, t2) ∧ t2.inFlight = t.inFlight := by
  unfold InFlightTable.insert at hIns
  cases hFree : t.freeList with
  | nil => simp [hFree] at hIns
  | cons idx rest =>
    simp only [hFree] at hIns
    split at hIns
    · rename_i hLt
      simp only [Option.some.injEq, Prod.mk.injEq] at hIns
      rcases hIns with ⟨hTokEq, hT1Eq⟩
      subst hTokEq
      subst hT1Eq
      unfold InFlightTable.complete
      rw [userData_pack_slotIndex, userData_pack_generation, genMask_idempotent]
      have hLtSet : idx.toNat < (t.slots.set idx.toNat { generation := t.slots[idx.toNat].generation &&& UserData.genMask, entry := some entry }).size := by
        simpa using hLt
      simp only [hLtSet, ↓reduceDIte, Array.getElem_set_self, bne_self_eq_false, Bool.false_eq_true,
                 ↓reduceIte]
      exact ⟨_, rfl, by simp⟩
    · simp at hIns

/--
  **T5f (Generational ABA & Duplicate Completion Rejection):**
  Whenever `t.complete tok` succeeds producing `t'`, any subsequent attempt to
  re-complete the same token `tok` on `t'` is provably rejected (`.error`), because
  the slot's generation strictly changed (`nextGen g ≠ g`) and its entry was cleared.
-/
theorem T5f_table_complete_rejects_duplicate_or_aba {α : Type}
    {t t' : InFlightTable α} {entry : InFlightEntry α} {tok : UInt64}
    (hComp : t.complete tok = .ok (entry, t')) :
    ∃ msg, t'.complete tok = .error msg := by
  unfold InFlightTable.complete at hComp
  dsimp only at hComp
  split at hComp
  · rename_i hLt
    by_cases hNe : (t.slots[(UserData.slotIndex tok).toNat].generation != UserData.generation tok) = true
    · simp [hNe] at hComp
    · simp only [hNe, Bool.false_eq_true, ↓reduceIte] at hComp
      cases hEnt : t.slots[(UserData.slotIndex tok).toNat].entry with
      | none => simp [hEnt] at hComp
      | some e =>
        simp only [hEnt, Except.ok.injEq, Prod.mk.injEq] at hComp
        rcases hComp with ⟨_, hT'Eq⟩
        subst hT'Eq
        have hGenEq : t.slots[(UserData.slotIndex tok).toNat].generation = UserData.generation tok := by
          cases hB : (t.slots[(UserData.slotIndex tok).toNat].generation == UserData.generation tok)
          · exfalso; apply hNe; simp [bne, hB]
          · exact beq_iff_eq.mp hB
        unfold InFlightTable.complete
        dsimp only
        simp only [Array.getElem_set_self]
        split
        · split
          · exact ⟨_, rfl⟩
          · exact ⟨_, rfl⟩
        · exact ⟨_, rfl⟩
  · simp at hComp

/-! ### Part C: Structural Invariants for `RegionState` (`RegionInv`) & `InFlightTable` (`TableInv`) -/

/-- Helper: mapping `UInt32.ofNat` over `List.range n` with `n ≤ UInt32.size` produces a duplicate-free list. -/
private theorem nodup_map_uint32_range {n : Nat} (hBound : n ≤ UInt32.size) :
    ((List.range n).map UInt32.ofNat).Nodup := by
  induction n with
  | zero => simp
  | succ k ih =>
    rw [List.range_succ, List.map_append, List.map_singleton, List.nodup_append]
    refine ⟨ih (by omega), by simp, ?_⟩
    intro x hx y hy hEq
    simp only [List.mem_singleton] at hy
    subst hy
    obtain ⟨i, hiRange, rfl⟩ := List.mem_map.mp hx
    have hiLt : i < k := List.mem_range.mp hiRange
    have hkLt : k < UInt32.size := by omega
    have hiLtSz : i < UInt32.size := Nat.lt_trans hiLt hkLt
    have hNat := congrArg UInt32.toNat hEq
    rw [UInt32.toNat_ofNat', UInt32.toNat_ofNat',
        Nat.mod_eq_of_lt hiLtSz, Nat.mod_eq_of_lt hkLt] at hNat
    omega

/-- Structural invariant on `RegionState` ensuring `freeList` is duplicate-free and contains
    only genuinely `.free` in-bounds slots (so `alloc` can never return a kernel-owned or
    already-user-owned buffer slot). -/
structure RegionInv (rs : RegionState) : Prop where
  /-- No slot index appears twice on the free list. -/
  freeNodup : rs.freeList.Nodup
  /-- Every index on `freeList` is in bounds and currently in state `.free`. -/
  freeValid : ∀ idx ∈ rs.freeList, ∃ h : idx.toNat < rs.states.size, rs.states[idx.toNat] = .free
  /-- Arena size fits within 32-bit `SlotId` indices (`≤ 2^32`). -/
  sizeBound : rs.states.size ≤ UInt32.size

theorem RegionInv.init (slotCount : Nat) (slotSize : UInt32) (registered : Bool := false)
    (hBound : slotCount ≤ UInt32.size) :
    RegionInv (RegionState.init slotCount slotSize registered) where
  freeNodup := nodup_map_uint32_range hBound
  freeValid := by
    intro idx hMem
    obtain ⟨i, hiRange, rfl⟩ := List.mem_map.mp hMem
    have hiLt : i < slotCount := List.mem_range.mp hiRange
    have hToNat : (UInt32.ofNat i).toNat = i := by
      rw [UInt32.toNat_ofNat', Nat.mod_eq_of_lt (Nat.lt_of_lt_of_le hiLt hBound)]
    refine ⟨by simp [RegionState.init, hToNat, hiLt], ?_⟩
    simp [RegionState.init, hToNat]
  sizeBound := by simpa [RegionState.init] using hBound

theorem RegionInv.alloc {rs rs' : RegionState} {s : SlotId}
    (hInv : RegionInv rs) (hAlloc : rs.alloc = some (s, rs')) :
    RegionInv rs' ∧ rs.stateOf s = some .free ∧ rs'.stateOf s = some .userOwned := by
  unfold RegionState.alloc at hAlloc
  cases hFl : rs.freeList with
  | nil => simp [hFl] at hAlloc
  | cons idx rest =>
    simp only [hFl] at hAlloc
    split at hAlloc
    · rename_i hLt
      simp only [Option.some.injEq, Prod.mk.injEq] at hAlloc
      rcases hAlloc with ⟨rfl, rfl⟩
      have hNodup := List.nodup_cons.mp (hFl ▸ hInv.freeNodup)
      obtain ⟨_, hWasFree⟩ := hInv.freeValid idx (by rw [hFl]; exact List.mem_cons_self)
      refine ⟨⟨hNodup.2, ?_, by simpa using hInv.sizeBound⟩, ?_, ?_⟩
      · intro j hj
        have hjNe : j ≠ idx := fun hEq => hNodup.1 (hEq ▸ hj)
        have hIdxNe : idx.toNat ≠ j.toNat := fun hE => hjNe (UInt32.toNat_inj.mp hE.symm)
        obtain ⟨hjLt, hjFree⟩ := hInv.freeValid j (by rw [hFl]; exact List.mem_cons_of_mem idx hj)
        refine ⟨by simpa using hjLt, ?_⟩
        simp [Array.getElem_set, hIdxNe, hjFree]
      · unfold RegionState.stateOf; simp [hLt, hWasFree]
      · unfold RegionState.stateOf; simp [hLt]
    · simp at hAlloc

theorem RegionInv.markInFlight {rs rs' : RegionState} {s : SlotId} {tok : UInt64}
    (hInv : RegionInv rs) (hMark : rs.markInFlight s tok = .ok rs') :
    RegionInv rs' := by
  unfold RegionState.markInFlight at hMark
  split at hMark
  · rename_i hLt
    cases hEq : rs.states[s.index.toNat] with
    | userOwned =>
      simp only [hEq, Except.ok.injEq] at hMark
      subst hMark
      refine ⟨hInv.freeNodup, ?_, by simpa using hInv.sizeBound⟩
      intro j hj
      obtain ⟨hjLt, hjFree⟩ := hInv.freeValid j hj
      have hNe : s.index.toNat ≠ j.toNat := by
        intro hE
        have hSt : rs.states[s.index.toNat] = rs.states[j.toNat] := by simp [hE]
        rw [hEq, hjFree] at hSt; cases hSt
      refine ⟨by simpa using hjLt, ?_⟩
      simp [Array.getElem_set, hNe, hjFree]
    | free => simp [hEq] at hMark
    | kernelInFlight _ => simp [hEq] at hMark
    | cancelling _ => simp [hEq] at hMark
  · simp at hMark

theorem RegionInv.markCancelling {rs rs' : RegionState} {s : SlotId} {tok : UInt64}
    (hInv : RegionInv rs) (hCancel : rs.markCancelling s tok = .ok rs') :
    RegionInv rs' := by
  unfold RegionState.markCancelling at hCancel
  split at hCancel
  · rename_i hLt
    cases hEq : rs.states[s.index.toNat] with
    | kernelInFlight t =>
      simp only [hEq] at hCancel
      by_cases hTok : (t == tok) = true
      · simp only [hTok, ↓reduceIte, Except.ok.injEq] at hCancel
        subst hCancel
        refine ⟨hInv.freeNodup, ?_, by simpa using hInv.sizeBound⟩
        intro j hj
        obtain ⟨hjLt, hjFree⟩ := hInv.freeValid j hj
        have hNe : s.index.toNat ≠ j.toNat := by
          intro hE
          have hSt : rs.states[s.index.toNat] = rs.states[j.toNat] := by simp [hE]
          rw [hEq, hjFree] at hSt; cases hSt
        refine ⟨by simpa using hjLt, ?_⟩
        simp [Array.getElem_set, hNe, hjFree]
      · simp [hTok] at hCancel
    | free => simp [hEq] at hCancel
    | userOwned => simp [hEq] at hCancel
    | cancelling _ => simp [hEq] at hCancel
  · simp at hCancel

theorem RegionInv.reclaimFromKernel {rs rs' : RegionState} {s : SlotId} {tok : UInt64}
    (hInv : RegionInv rs) (hRec : rs.reclaimFromKernel s tok = .ok rs') :
    RegionInv rs' := by
  unfold RegionState.reclaimFromKernel at hRec
  split at hRec
  · rename_i hLt
    cases hEq : rs.states[s.index.toNat] with
    | kernelInFlight t =>
      simp only [hEq] at hRec
      by_cases hTok : (t == tok) = true
      · simp only [hTok, ↓reduceIte, Except.ok.injEq] at hRec
        subst hRec
        refine ⟨hInv.freeNodup, ?_, by simpa using hInv.sizeBound⟩
        intro j hj
        obtain ⟨hjLt, hjFree⟩ := hInv.freeValid j hj
        have hNe : s.index.toNat ≠ j.toNat := by
          intro hE
          have hSt : rs.states[s.index.toNat] = rs.states[j.toNat] := by simp [hE]
          rw [hEq, hjFree] at hSt; cases hSt
        refine ⟨by simpa using hjLt, ?_⟩
        simp [Array.getElem_set, hNe, hjFree]
      · simp [hTok] at hRec
    | cancelling t =>
      simp only [hEq] at hRec
      by_cases hTok : (t == tok) = true
      · simp only [hTok, ↓reduceIte, Except.ok.injEq] at hRec
        subst hRec
        refine ⟨hInv.freeNodup, ?_, by simpa using hInv.sizeBound⟩
        intro j hj
        obtain ⟨hjLt, hjFree⟩ := hInv.freeValid j hj
        have hNe : s.index.toNat ≠ j.toNat := by
          intro hE
          have hSt : rs.states[s.index.toNat] = rs.states[j.toNat] := by simp [hE]
          rw [hEq, hjFree] at hSt; cases hSt
        refine ⟨by simpa using hjLt, ?_⟩
        simp [Array.getElem_set, hNe, hjFree]
      · simp [hTok] at hRec
    | free => simp [hEq] at hRec
    | userOwned => simp [hEq] at hRec
  · simp at hRec

theorem RegionInv.release {rs rs' : RegionState} {s : SlotId}
    (hInv : RegionInv rs) (hRel : rs.release s = .ok rs') :
    RegionInv rs' := by
  unfold RegionState.release at hRel
  split at hRel
  · rename_i hLt
    cases hEq : rs.states[s.index.toNat] with
    | userOwned =>
      simp only [hEq, Except.ok.injEq] at hRel
      subst hRel
      have hNotInFree : s.index ∉ rs.freeList := by
        intro hMem
        obtain ⟨_, hFree⟩ := hInv.freeValid s.index hMem
        rw [hEq] at hFree
        cases hFree
      refine ⟨List.nodup_cons.mpr ⟨hNotInFree, hInv.freeNodup⟩, ?_, by simpa using hInv.sizeBound⟩
      intro j hj
      simp only [List.mem_cons] at hj
      rcases hj with rfl | hjOld
      · exact ⟨by simpa using hLt, by simp⟩
      · obtain ⟨hjLt, hjFree⟩ := hInv.freeValid j hjOld
        have hNe : s.index.toNat ≠ j.toNat := by
          intro hE
          have hSt : rs.states[s.index.toNat] = rs.states[j.toNat] := by simp [hE]
          rw [hEq, hjFree] at hSt; cases hSt
        refine ⟨by simpa using hjLt, ?_⟩
        simp [Array.getElem_set, hNe, hjFree]
    | free => simp [hEq] at hRel
    | kernelInFlight _ => simp [hEq] at hRel
    | cancelling _ => simp [hEq] at hRel
  · simp at hRel

/-- Helper: mapping `UInt16.ofNat` over `List.range n` with `n ≤ UInt16.size` produces a duplicate-free list. -/
private theorem nodup_map_uint16_range {n : Nat} (hBound : n ≤ UInt16.size) :
    ((List.range n).map UInt16.ofNat).Nodup := by
  induction n with
  | zero => simp
  | succ k ih =>
    rw [List.range_succ, List.map_append, List.map_singleton, List.nodup_append]
    refine ⟨ih (by omega), by simp, ?_⟩
    intro x hx y hy hEq
    simp only [List.mem_singleton] at hy
    subst hy
    obtain ⟨i, hiRange, rfl⟩ := List.mem_map.mp hx
    have hiLt : i < k := List.mem_range.mp hiRange
    have hkLt : k < UInt16.size := by omega
    have hiLtSz : i < UInt16.size := Nat.lt_trans hiLt hkLt
    have hNat := congrArg UInt16.toNat hEq
    rw [UInt16.toNat_ofNat', UInt16.toNat_ofNat',
        Nat.mod_eq_of_lt hiLtSz, Nat.mod_eq_of_lt hkLt] at hNat
    omega

/-- Structural invariant on `InFlightTable`: `freeList` has no duplicates, only points to
    in-bounds unoccupied slots, capacity fits in 16 bits (`≤ 65,536`), and every slot's
    generation fits in 48 bits (`< 2^48`). -/
structure TableInv {α : Type} (t : InFlightTable α) : Prop where
  /-- No slot index appears twice on the table free list. -/
  freeNodup : t.freeList.Nodup
  /-- Every index on `freeList` is in bounds and currently unoccupied (`entry = none`). -/
  freeEmpty : ∀ idx ∈ t.freeList, ∃ h : idx.toNat < t.slots.size, t.slots[idx.toNat].entry = none
  /-- Table capacity fits within 16-bit slot indices (`≤ 65,536`). -/
  sizeBound : t.slots.size ≤ UInt16.size
  /-- Every slot's generation counter stays strictly below `2^48`. -/
  genBound  : ∀ (i : Nat) (h : i < t.slots.size), t.slots[i].generation.toNat < UserData.genLimit

/--
  Trace-scoped generational freshness invariant linking `InFlightTable` to the global
  `submitted` token history of `RAWorld`:
  Every previously submitted token `tok ∈ submitted` either has a strictly older 48-bit
  generation than its slot's current generation, OR currently occupies that slot
  (`entry.isSome = true` with matching generation). Consequently, any slot popped from
  `freeList` (`entry = none`) is provably guaranteed to mint a token `tok ∉ submitted`!
-/
def TableFreshBound {α : Type} (t : InFlightTable α) (submitted : List UInt64) : Prop :=
  ∀ tok ∈ submitted,
    ∃ h : (UserData.slotIndex tok).toNat < t.slots.size,
      (UserData.generation tok).toNat < t.slots[(UserData.slotIndex tok).toNat].generation.toNat ∨
      (t.slots[(UserData.slotIndex tok).toNat].generation = UserData.generation tok ∧
       t.slots[(UserData.slotIndex tok).toNat].entry.isSome = true)

theorem TableInv.init {α : Type} (cap : Nat) (hBound : cap ≤ UInt16.size) :
    TableInv (InFlightTable.init (α := α) cap) where
  freeNodup := nodup_map_uint16_range hBound
  freeEmpty := by
    intro idx hMem
    obtain ⟨i, hiRange, rfl⟩ := List.mem_map.mp hMem
    have hiLt : i < cap := List.mem_range.mp hiRange
    have hToNat : (UInt16.ofNat i).toNat = i := by
      rw [UInt16.toNat_ofNat', Nat.mod_eq_of_lt (Nat.lt_of_lt_of_le hiLt hBound)]
    refine ⟨by simp [InFlightTable.init, hToNat, hiLt], ?_⟩
    simp [InFlightTable.init, hToNat]
  sizeBound := by simpa [InFlightTable.init] using hBound
  genBound := by
    intro i hi
    simp [InFlightTable.init, UserData.genLimit]

theorem TableFreshBound.init {α : Type} (cap : Nat) :
    TableFreshBound (InFlightTable.init (α := α) cap) [] := by
  intro tok hMem
  cases hMem

/--
  **Executable Generational Token Freshness Theorem:**
  Whenever `t.insert entry = some (tok, t')` succeeds under `TableInv t` and
  `TableFreshBound t submitted`:
    1. `tok` is strictly fresh (`tok ∉ submitted`) — discharging the `RAWorld` uniqueness premise;
    2. `TableInv t'` is preserved; and
    3. `TableFreshBound t' (tok :: submitted)` is preserved.
-/
theorem TableInv.insert_fresh {α : Type} {t t' : InFlightTable α} {entry : InFlightEntry α}
    {tok : UInt64} {submitted : List UInt64}
    (hInv : TableInv t) (hFreshB : TableFreshBound t submitted)
    (hIns : t.insert entry = some (tok, t')) :
    tok ∉ submitted ∧ TableInv t' ∧ TableFreshBound t' (tok :: submitted) := by
  unfold InFlightTable.insert at hIns
  cases hFl : t.freeList with
  | nil => simp [hFl] at hIns
  | cons idx rest =>
    simp only [hFl] at hIns
    split at hIns
    · rename_i hLt
      simp only [Option.some.injEq, Prod.mk.injEq] at hIns
      rcases hIns with ⟨rfl, rfl⟩
      have hNodup := List.nodup_cons.mp (hFl ▸ hInv.freeNodup)
      obtain ⟨_, hEmptyIdx⟩ := hInv.freeEmpty idx (by rw [hFl]; exact List.mem_cons_self)
      have hMaskEq : t.slots[idx.toNat].generation &&& UserData.genMask = t.slots[idx.toNat].generation :=
        genMask_eq_self (hInv.genBound idx.toNat hLt)
      have hTokFresh : UserData.pack (t.slots[idx.toNat].generation &&& UserData.genMask) idx ∉ submitted := by
        intro hMem
        obtain ⟨hxLt, hCase⟩ := hFreshB _ hMem
        simp only [userData_pack_slotIndex, userData_pack_generation, hMaskEq] at hCase
        rcases hCase with hLtGen | ⟨_, hSome⟩
        · omega
        · simp [hEmptyIdx] at hSome
      have hInv' : TableInv { slots := t.slots.set idx.toNat { generation := t.slots[idx.toNat].generation &&& UserData.genMask, entry := some entry },
                              freeList := rest, inFlight := t.inFlight + 1 } := by
        refine ⟨hNodup.2, ?_, by simpa using hInv.sizeBound, ?_⟩
        · intro j hj
          have hjNe : j ≠ idx := fun hEq => hNodup.1 (hEq ▸ hj)
          have hIdxNe : idx.toNat ≠ j.toNat := fun hE => hjNe (UInt16.toNat_inj.mp hE.symm)
          obtain ⟨hjLt, hjEmp⟩ := hInv.freeEmpty j (by rw [hFl]; exact List.mem_cons_of_mem idx hj)
          refine ⟨by simpa using hjLt, ?_⟩
          simp [Array.getElem_set, hIdxNe, hjEmp]
        · intro i hi
          have hi0 : i < t.slots.size := by simpa using hi
          by_cases hEq : idx.toNat = i
          · subst hEq
            simp [Array.getElem_set_self, hMaskEq, hInv.genBound idx.toNat hLt]
          · simp [Array.getElem_set, hEq, hInv.genBound i hi0]
      have hFresh' : TableFreshBound
          { slots := t.slots.set idx.toNat { generation := t.slots[idx.toNat].generation &&& UserData.genMask, entry := some entry },
            freeList := rest, inFlight := t.inFlight + 1 }
          (UserData.pack (t.slots[idx.toNat].generation &&& UserData.genMask) idx :: submitted) := by
        intro x hx
        simp only [List.mem_cons] at hx
        rcases hx with rfl | hxOld
        · refine ⟨by simp [userData_pack_slotIndex, hLt], ?_⟩
          right
          simp [userData_pack_slotIndex, userData_pack_generation, genMask_idempotent]
        · obtain ⟨hxLt, hxCase⟩ := hFreshB x hxOld
          refine ⟨by simpa using hxLt, ?_⟩
          by_cases hSame : (UserData.slotIndex x).toNat = idx.toNat
          · rcases hxCase with hLtGen | ⟨_, hSome⟩
            · left
              have hSlotEq :
                  (t.slots.set idx.toNat { generation := t.slots[idx.toNat].generation &&& UserData.genMask, entry := some entry })[(UserData.slotIndex x).toNat]'(by simpa using hxLt) =
                  { generation := t.slots[idx.toNat].generation &&& UserData.genMask, entry := some entry } := by
                simp [hSame]
              have hGenEq : t.slots[(UserData.slotIndex x).toNat].generation = t.slots[idx.toNat].generation := by
                simp [hSame]
              rw [hSlotEq]
              simpa [hMaskEq, hGenEq] using hLtGen
            · exfalso
              have hEntEq : t.slots[(UserData.slotIndex x).toNat].entry = t.slots[idx.toNat].entry := by
                simp [hSame]
              rw [hEntEq, hEmptyIdx] at hSome
              cases hSome
          · have hNe : idx.toNat ≠ (UserData.slotIndex x).toNat := fun hE => hSame hE.symm
            simpa [Array.getElem_set, hNe] using hxCase
      exact ⟨hTokFresh, hInv', hFresh'⟩
    · simp at hIns

/-- `InFlightTable.complete` preserves both `TableInv` and `TableFreshBound` under the
    trace-scoped assumption that the completed slot's 48-bit generation counter has not
    reached `UserData.genLimit - 1` (`< 2^48 - 1` reuses of that slot, ~1,130 years at
    500k ops/s across 64 slots). -/
theorem TableInv.complete_preserves {α : Type} {t t' : InFlightTable α} {entry : InFlightEntry α}
    {tok : UInt64} {submitted : List UInt64}
    (hInv : TableInv t) (hFreshB : TableFreshBound t submitted)
    (hComp : t.complete tok = .ok (entry, t'))
    (hNoGenWrap : ∀ (h : (UserData.slotIndex tok).toNat < t.slots.size),
        t.slots[(UserData.slotIndex tok).toNat].generation.toNat + 1 < UserData.genLimit) :
    TableInv t' ∧ TableFreshBound t' submitted := by
  unfold InFlightTable.complete at hComp
  dsimp only at hComp
  split at hComp
  · rename_i hLt
    by_cases hNe : (t.slots[(UserData.slotIndex tok).toNat].generation != UserData.generation tok) = true
    · simp [hNe] at hComp
    · simp only [hNe, Bool.false_eq_true, ↓reduceIte] at hComp
      cases hEnt : t.slots[(UserData.slotIndex tok).toNat].entry with
      | none => simp [hEnt] at hComp
      | some e =>
        simp only [hEnt, Except.ok.injEq, Prod.mk.injEq] at hComp
        rcases hComp with ⟨_, rfl⟩
        have hNotFree : UserData.slotIndex tok ∉ t.freeList := by
          intro hMem
          obtain ⟨_, hEmp⟩ := hInv.freeEmpty (UserData.slotIndex tok) hMem
          rw [hEnt] at hEmp
          cases hEmp
        have hGenLt : t.slots[(UserData.slotIndex tok).toNat].generation.toNat + 1 < UserData.genLimit :=
          hNoGenWrap hLt
        have hNextEq :
            (InFlightTable.nextGen t.slots[(UserData.slotIndex tok).toNat].generation).toNat =
            t.slots[(UserData.slotIndex tok).toNat].generation.toNat + 1 := by
          unfold InFlightTable.nextGen
          dsimp only
          have hLt64 : t.slots[(UserData.slotIndex tok).toNat].generation.toNat + 1 < UInt64.size := by
            have hLim : UserData.genLimit < UInt64.size := by decide
            omega
          have hAddNat : (t.slots[(UserData.slotIndex tok).toNat].generation + 1).toNat =
              t.slots[(UserData.slotIndex tok).toNat].generation.toNat + 1 := by
            rw [UInt64.toNat_add]
            exact Nat.mod_eq_of_lt hLt64
          have hMaskNat : ((t.slots[(UserData.slotIndex tok).toNat].generation + 1) &&& UserData.genMask).toNat =
              t.slots[(UserData.slotIndex tok).toNat].generation.toNat + 1 := by
            rw [and_genMask_toNat, hAddNat]
            exact Nat.mod_eq_of_lt hGenLt
          have hNeZero : (((t.slots[(UserData.slotIndex tok).toNat].generation + 1) &&& UserData.genMask) == 0) = false := by
            cases hZ : (((t.slots[(UserData.slotIndex tok).toNat].generation + 1) &&& UserData.genMask) == 0)
            · rfl
            · exfalso
              have hEq0 : ((t.slots[(UserData.slotIndex tok).toNat].generation + 1) &&& UserData.genMask).toNat = 0 :=
                congrArg UInt64.toNat (beq_iff_eq.mp hZ)
              omega
          simp only [hNeZero, Bool.false_eq_true, ↓reduceIte, hMaskNat]
        have hNextGt :
            t.slots[(UserData.slotIndex tok).toNat].generation.toNat <
            (InFlightTable.nextGen t.slots[(UserData.slotIndex tok).toNat].generation).toNat := by
          omega
        refine ⟨⟨List.nodup_cons.mpr ⟨hNotFree, hInv.freeNodup⟩, ?_, by simpa using hInv.sizeBound, ?_⟩, ?_⟩
        · intro j hj
          simp only [List.mem_cons] at hj
          rcases hj with rfl | hjOld
          · exact ⟨by simpa using hLt, by simp⟩
          · obtain ⟨hjLt, hjEmp⟩ := hInv.freeEmpty j hjOld
            have hIdxNe : (UserData.slotIndex tok).toNat ≠ j.toNat := by
              intro hE
              have hSt : t.slots[(UserData.slotIndex tok).toNat].entry = t.slots[j.toNat].entry := by
                simp [hE]
              rw [hEnt, hjEmp] at hSt; cases hSt
            refine ⟨by simpa using hjLt, ?_⟩
            simp [Array.getElem_set, hIdxNe, hjEmp]
        · intro i hi
          have hi0 : i < t.slots.size := by simpa using hi
          by_cases hEq : (UserData.slotIndex tok).toNat = i
          · subst hEq
            simp [Array.getElem_set_self, hNextEq, hGenLt]
          · simp [Array.getElem_set, hEq, hInv.genBound i hi0]
        · intro x hx
          obtain ⟨hxLt, hxCase⟩ := hFreshB x hx
          refine ⟨by simpa using hxLt, ?_⟩
          by_cases hSame : (UserData.slotIndex x).toNat = (UserData.slotIndex tok).toNat
          · left
            have hNewGen :
                ((t.slots.set (UserData.slotIndex tok).toNat
                  { generation := InFlightTable.nextGen t.slots[(UserData.slotIndex tok).toNat].generation, entry := none })[(UserData.slotIndex x).toNat]'(by simpa using hxLt)).generation =
                InFlightTable.nextGen t.slots[(UserData.slotIndex tok).toNat].generation := by
              simp [hSame]
            have hOldGenEq :
                t.slots[(UserData.slotIndex x).toNat].generation =
                t.slots[(UserData.slotIndex tok).toNat].generation := by
              simp [hSame]
            rw [hNewGen]
            rcases hxCase with hLtG | ⟨hEqG, _⟩
            · rw [hOldGenEq] at hLtG
              omega
            · rw [hOldGenEq] at hEqG
              have hNatEq := congrArg UInt64.toNat hEqG
              omega
          · have hIdxNe : (UserData.slotIndex tok).toNat ≠ (UserData.slotIndex x).toNat :=
              fun hE => hSame hE.symm
            simpa [Array.getElem_set, hIdxNe] using hxCase
  · simp at hComp

end Uring.Spec
