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
import Uring.Region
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
    cases hEq : rs.states[s.idx.toNat] with
    | free => simp [hEq] at hCancel
    | userOwned => simp [hEq] at hCancel
    | cancelling _ => simp [hEq] at hCancel
    | kernelInFlight t =>
      simp only [hEq] at hCancel
      by_cases hTok : (t == tok) = true
      · simp only [hTok, ↓reduceIte, Except.ok.injEq] at hCancel
        subst hCancel
        have hState : ({ rs with states := rs.states.set s.idx.toNat (.cancelling tok) }).stateOf s =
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
    cases hEq : rs.states[s.idx.toNat] with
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
        have hNew : ({ rs with states := rs.states.set s.idx.toNat .userOwned }).stateOf s =
                    some .userOwned := by
          unfold RegionState.stateOf
          simp [hLt]
        refine ⟨Or.inl hOld, hNew, ?_, ?_⟩
        · unfold RegionState.checkUserOwned; rw [hNew]
        · intro s' hNe
          have hIdxNe : s.idx.toNat ≠ s'.idx.toNat := by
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
        have hNew : ({ rs with states := rs.states.set s.idx.toNat .userOwned }).stateOf s =
                    some .userOwned := by
          unfold RegionState.stateOf
          simp [hLt]
        refine ⟨Or.inr hOld, hNew, ?_, ?_⟩
        · unfold RegionState.checkUserOwned; rw [hNew]
        · intro s' hNe
          have hIdxNe : s.idx.toNat ≠ s'.idx.toNat := by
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
def isKernelOwned : BufState → Bool
  | .kernelInFlight _ | .cancelling _ => true
  | .free | .userOwned => false

private theorem foldl_kernel_count_eq (xs : List BufState) (acc : Nat) :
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

/-! ### Part B: `InFlightTable` Round-Trip & Generational ABA Rejection (T5e–T5f) -/

/-- Pure-kernel bit-level proof that `UserData.pack g idx` preserves the lower 32-bit `slotIdx`. -/
theorem userData_pack_slotIdx (g idx : UInt32) :
    UserData.slotIdx (UserData.pack g idx) = idx := by
  apply UInt32.toNat_inj.mp
  apply Nat.eq_of_testBit_eq
  intro k
  unfold UserData.slotIdx UserData.pack
  have hg : g.toNat < 2 ^ 32 := g.toNat_lt
  have hi : idx.toNat < 2 ^ 32 := idx.toNat_lt
  have hShift : (g.toUInt64 <<< 32).toNat = g.toNat <<< 32 := by
    rw [UInt64.toNat_shiftLeft, UInt32.toNat_toUInt64]
    have hMod : (32 : UInt64).toNat % 64 = 32 := by decide
    rw [hMod]
    have hLt : g.toNat <<< 32 < 2 ^ 64 := by
      rw [Nat.shiftLeft_eq]; omega
    exact Nat.mod_eq_of_lt hLt
  rw [UInt64.toNat_toUInt32, UInt64.toNat_or, hShift, UInt32.toNat_toUInt64]
  rw [Nat.testBit_mod_two_pow, Nat.testBit_or, Nat.testBit_shiftLeft]
  by_cases hk : k < 32
  · have hGe : ¬ (32 ≤ k) := by omega
    simp [hk, hGe]
  · have hIdxBit : idx.toNat.testBit k = false :=
      Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le hi (Nat.pow_le_pow_right (by decide) (by omega)))
    simp [hk, hIdxBit]

/-- Pure-kernel bit-level proof that `UserData.pack g idx` preserves the upper 32-bit `gen`. -/
theorem userData_pack_gen (g idx : UInt32) :
    UserData.gen (UserData.pack g idx) = g := by
  apply UInt32.toNat_inj.mp
  apply Nat.eq_of_testBit_eq
  intro k
  unfold UserData.gen UserData.pack
  have hg : g.toNat < 2 ^ 32 := g.toNat_lt
  have hi : idx.toNat < 2 ^ 32 := idx.toNat_lt
  have hShift : (g.toUInt64 <<< 32).toNat = g.toNat <<< 32 := by
    rw [UInt64.toNat_shiftLeft, UInt32.toNat_toUInt64]
    have hMod : (32 : UInt64).toNat % 64 = 32 := by decide
    rw [hMod]
    have hLt : g.toNat <<< 32 < 2 ^ 64 := by
      rw [Nat.shiftLeft_eq]; omega
    exact Nat.mod_eq_of_lt hLt
  rw [UInt64.toNat_toUInt32, UInt64.toNat_shiftRight, UInt64.toNat_or, hShift, UInt32.toNat_toUInt64]
  have hMod : (32 : UInt64).toNat % 64 = 32 := by decide
  rw [hMod, Nat.testBit_mod_two_pow, Nat.testBit_shiftRight, Nat.testBit_or, Nat.testBit_shiftLeft]
  by_cases hk : k < 32
  · have hGe : 32 ≤ 32 + k := by omega
    have hSub : 32 + k - 32 = k := by omega
    have hIdxBit : idx.toNat.testBit (32 + k) = false :=
      Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le hi (Nat.pow_le_pow_right (by decide) hGe))
    simp [hk, hGe, hSub, hIdxBit]
  · have hGBit : g.toNat.testBit k = false :=
      Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le hg (Nat.pow_le_pow_right (by decide) (by omega)))
    simp [hk, hGBit]

/-- Pure-kernel proof that `nextGen` never fixes any generation counter `g` (`nextGen g ≠ g`). -/
private theorem nextGen_ne (g : UInt32) :
    (if g + 1 == 0 then (1 : UInt32) else g + 1) ≠ g := by
  intro hEq
  have hLt : g.toNat < 2 ^ 32 := g.toNat_lt
  by_cases hWrap : g + 1 == 0
  · simp only [hWrap, ↓reduceIte] at hEq
    have hg1 : g = 1 := hEq.symm
    subst hg1
    exact absurd hWrap (by decide)
  · simp only [hWrap, Bool.false_eq_true, ↓reduceIte] at hEq
    have hNat := congrArg UInt32.toNat hEq
    rw [UInt32.toNat_add] at hNat
    have hOne : (1 : UInt32).toNat = 1 := rfl
    rw [hOne] at hNat
    by_cases hMax : g.toNat + 1 < 2 ^ 32
    · rw [Nat.mod_eq_of_lt hMax] at hNat; omega
    · have hgMax : g.toNat + 1 = 2 ^ 32 := by omega
      rw [hgMax, Nat.mod_self] at hNat
      omega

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
      rw [userData_pack_slotIdx, userData_pack_gen]
      have hLtSet : idx.toNat < (t.slots.set idx.toNat { gen := t.slots[idx.toNat].gen, entry := some entry }).size := by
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
    by_cases hNe : (t.slots[(UserData.slotIdx tok).toNat].gen != UserData.gen tok) = true
    · simp [hNe] at hComp
    · simp only [hNe, Bool.false_eq_true, ↓reduceIte] at hComp
      cases hEnt : t.slots[(UserData.slotIdx tok).toNat].entry with
      | none => simp [hEnt] at hComp
      | some e =>
        simp only [hEnt, Except.ok.injEq, Prod.mk.injEq] at hComp
        rcases hComp with ⟨_, hT'Eq⟩
        subst hT'Eq
        have hGenEq : t.slots[(UserData.slotIdx tok).toNat].gen = UserData.gen tok := by
          cases hB : (t.slots[(UserData.slotIdx tok).toNat].gen == UserData.gen tok)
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

end Uring.Spec
