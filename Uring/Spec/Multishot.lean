/-
  Uring/Spec/Multishot.lean

  Formal Semantics & Mechanized Proofs for Advanced `io_uring` Features (M7):
    - Part A (T8): 1-to-Many Multishot CQE Streams (`IORING_CQE_F_MORE`), generalizing
                   T4 from 1-to-1 bijection to active multishot streams with exact-once
                   retirement and zero post-retirement completions, plus executable
                   `InFlightTable.peek` preservation.
    - Part B (T9): Linked SQE Chains (`IOSQE_IO_LINK`), proving exact CQE count
                   preservation and deterministic `-ECANCELED` cascade after the first
                   failing operation in a linked chain.
-/
import Uring.ABI
import Uring.Core
import Uring.Spec.Abstract
import Uring.Spec.Ownership

namespace Uring.Spec

/-! ### Part A: Multishot 1-to-Many CQE Streams (`IORING_CQE_F_MORE`, T8) -/

/-- Kind of an active operation in the multishot abstract model. -/
inductive ShotKind where
  | oneShot
  | multishot
  deriving Repr, DecidableEq

/-- Observable CQE record emitted by the multishot transition system. -/
structure ShotCqe where
  token   : UInt64
  hasMore : Bool
  deriving Repr, DecidableEq

/-- Abstract state tracking active 1-shot & multishot tokens, emitted CQEs, and retired tokens. -/
structure MultishotState where
  /-- All unique `user_data` tokens ever submitted. -/
  submitted : List UInt64 := []
  /-- Currently active `(token, kind)` operations eligible to emit CQEs. -/
  active    : List (UInt64 × ShotKind) := []
  /-- Complete history of emitted intermediate (`hasMore = true`) and final (`hasMore = false`) CQEs. -/
  emitted   : List ShotCqe := []
  /-- Tokens retired after emitting their final (`hasMore = false`) CQE. -/
  retired   : List UInt64 := []
  deriving Repr

namespace MultishotState

def empty : MultishotState := {}

def activeTokens (s : MultishotState) : List UInt64 :=
  s.active.map Prod.fst

/--
  Global Multishot Safety Invariant:
    1. All submitted tokens are unique (`submitted.Nodup`).
    2. Active and retired token pools are disjoint and their union equals `submitted`
       as a multiset (no token is lost, duplicated, or retired twice).
    3. Every emitted CQE belongs to a previously submitted token.
-/
structure Inv (s : MultishotState) : Prop where
  submittedNodup : s.submitted.Nodup
  partition      : ∀ tok, (s.activeTokens ++ s.retired).count tok = s.submitted.count tok
  emittedValid   : ∀ c ∈ s.emitted, c.token ∈ s.submitted

theorem Inv.empty : Inv MultishotState.empty where
  submittedNodup := List.nodup_nil
  partition      := fun _ => rfl
  emittedValid   := fun _ h => nomatch h

end MultishotState

/-- Single-step transition relation for mixed 1-shot and multishot (`IORING_CQE_F_MORE`) ops. -/
inductive MultishotStep : MultishotState → Option ShotCqe → MultishotState → Prop where
  /-- Submit a fresh 1-shot or multishot token. -/
  | submit {s : MultishotState} {tok : UInt64} {k : ShotKind}
      (hFresh : tok ∉ s.submitted) :
      MultishotStep s none {
        s with
        submitted := tok :: s.submitted
        active    := (tok, k) :: s.active
      }
  /-- Emit an intermediate CQE with `IORING_CQE_F_MORE = true` for an active `multishot` token.
      The token remains in `active`! -/
  | emitMore {s : MultishotState} {tok : UInt64}
      (hActive : (tok, .multishot) ∈ s.active) :
      MultishotStep s (some ⟨tok, true⟩) {
        s with
        emitted := ⟨tok, true⟩ :: s.emitted
      }
  /-- Emit the final CQE (`IORING_CQE_F_MORE = false`) for an active token (1-shot or multishot),
      retiring it from `active` to `retired`. -/
  | emitFinal {s : MultishotState} {pre post : List (UInt64 × ShotKind)} {tok : UInt64} {k : ShotKind}
      (hSplit : s.active = pre ++ (tok, k) :: post) :
      MultishotStep s (some ⟨tok, false⟩) {
        s with
        active  := pre ++ post
        emitted := ⟨tok, false⟩ :: s.emitted
        retired := tok :: s.retired
      }

inductive MultishotReach : MultishotState → MultishotState → Prop where
  | refl (s : MultishotState) : MultishotReach s s
  | step {s₁ s₂ s₃ : MultishotState} {ev : Option ShotCqe} :
      MultishotReach s₁ s₂ → MultishotStep s₂ ev s₃ → MultishotReach s₁ s₃

/-- Every `MultishotStep` preserves `MultishotState.Inv`. -/
theorem MultishotStep.preserves_inv {s s' : MultishotState} {ev : Option ShotCqe}
    (hInv : s.Inv) (hStep : MultishotStep s ev s') : s'.Inv := by
  cases hStep with
  | submit hFresh =>
    rename_i tok k
    refine ⟨List.nodup_cons.mpr ⟨hFresh, hInv.submittedNodup⟩, ?_, ?_⟩
    · intro x
      have h0 := hInv.partition x
      simp only [MultishotState.activeTokens, List.map_cons, List.cons_append, List.count_cons] at h0 ⊢
      omega
    · intro c hc
      exact List.mem_cons_of_mem _ (hInv.emittedValid c hc)
  | emitMore hActive =>
    rename_i tok
    have hTokSub : tok ∈ s.submitted := by
      have hMemAct : tok ∈ s.activeTokens := List.mem_map_of_mem (f := Prod.fst) hActive
      have hPos : 0 < (s.activeTokens ++ s.retired).count tok := by
        rw [List.count_append]
        have := List.count_pos_iff.mpr hMemAct
        omega
      rw [hInv.partition tok] at hPos
      exact List.count_pos_iff.mp hPos
    refine ⟨hInv.submittedNodup, hInv.partition, ?_⟩
    intro c hc
    simp only [List.mem_cons] at hc
    rcases hc with rfl | hOld
    · exact hTokSub
    · exact hInv.emittedValid c hOld
  | emitFinal hSplit =>
    rename_i pre post tok k
    have hTokSub : tok ∈ s.submitted := by
      have hMemAct : tok ∈ s.activeTokens := by
        unfold MultishotState.activeTokens
        rw [hSplit]
        simp
      have hPos : 0 < (s.activeTokens ++ s.retired).count tok := by
        rw [List.count_append]
        have := List.count_pos_iff.mpr hMemAct
        omega
      rw [hInv.partition tok] at hPos
      exact List.count_pos_iff.mp hPos
    refine ⟨hInv.submittedNodup, ?_, ?_⟩
    · intro x
      have h0 := hInv.partition x
      simp only [MultishotState.activeTokens, hSplit, List.map_append, List.map_cons,
                 List.count_append, List.count_cons] at h0 ⊢
      omega
    · intro c hc
      simp only [List.mem_cons] at hc
      rcases hc with rfl | hOld
      · exact hTokSub
      · exact hInv.emittedValid c hOld

/--
  **T8a (Multishot Exact-Once Retirement & No Post-Retirement Completions):**
  In every reachable state of the mixed 1-shot/multishot transition system:
    1. Every retired token is retired at most once (`s.retired.Nodup`).
    2. No token is simultaneously active and retired (`tok ∈ s.retired → tok ∉ s.activeTokens`).
    3. Every emitted CQE (intermediate `F_MORE` or final) belongs to a previously submitted token.
-/
theorem T8a_multishot_safety {s : MultishotState}
    (hReach : MultishotReach MultishotState.empty s) :
    s.retired.Nodup ∧
    (∀ tok, tok ∈ s.retired → tok ∉ s.activeTokens) ∧
    (∀ c ∈ s.emitted, c.token ∈ s.submitted) := by
  have hInv : s.Inv := by
    induction hReach with
    | refl => exact MultishotState.Inv.empty
    | step _ hS ih => exact hS.preserves_inv ih
  have hBothNodup : (s.activeTokens ++ s.retired).Nodup := by
    -- Every element has count ≤ 1 since partition matches submitted.Nodup
    have hCntLe : ∀ x, (s.activeTokens ++ s.retired).count x ≤ 1 := by
      intro x
      rw [hInv.partition x]
      exact (nodup_iff_count_le_one _).mp hInv.submittedNodup x
    exact (nodup_iff_count_le_one _).mpr hCntLe
  refine ⟨(List.nodup_append.mp hBothNodup).2.1, ?_, hInv.emittedValid⟩
  intro tok hRet hAct
  have hDisj := (List.nodup_append.mp hBothNodup).2.2 tok hAct tok hRet
  exact hDisj rfl

/--
  **T8b (Executable `InFlightTable.peek` Preserves Multishot Liveness):**
  Inserting an entry into the executable `InFlightTable` yields a token `tok` whose
  `peek tok` returns the exact entry without modifying `t1`, so `complete tok` STILL
  succeeds afterward (matching `CoreEngine.reapOne` for `IORING_CQE_F_MORE` → final CQE).
-/
theorem T8b_table_peek_preserves_multishot {α : Type}
    {t t1 : InFlightTable α} {entry : InFlightEntry α} {tok : UInt64}
    (hIns : t.insert entry = some (tok, t1)) :
    t1.peek tok = .ok entry := by
  unfold InFlightTable.insert at hIns
  cases hFree : t.freeList with
  | nil => simp [hFree] at hIns
  | cons idx rest =>
    simp only [hFree] at hIns
    split at hIns
    · rename_i hLt
      simp only [Option.some.injEq, Prod.mk.injEq] at hIns
      rcases hIns with ⟨hTokEq, hT1Eq⟩
      subst hTokEq; subst hT1Eq
      unfold InFlightTable.peek
      rw [userData_pack_slotIndex, userData_pack_generation, genMask_idempotent]
      simp [hLt]
    · simp at hIns

/-! ### Part B: Linked SQE Chains (`IOSQE_IO_LINK`, T9) -/

/-- Negated `ECANCELED` (`-125 : Int32`) produced by Linux `io_uring` when a linked predecessor fails. -/
def negEcanceled : Int32 := -125

/--
  Formal semantics of a linked SQE chain (`IOSQE_IO_LINK`):
  Executes operations sequentially in list order. As soon as an operation returns a
  negative error (`r < 0`), every subsequent linked operation in the chain is
  deterministically canceled with `-ECANCELED` (`-125`).
-/
def evalLinkedChain : List Int32 → List Int32
  | [] => []
  | r :: rest =>
    if r < 0 then
      r :: List.replicate rest.length negEcanceled
    else
      r :: evalLinkedChain rest

/--
  **T9a (Linked Chain Exact CQE Count Preservation):**
  Evaluating any linked SQE chain produces the exact same number of CQEs as SQEs
  (linked failures cancel subsequent ops with `-ECANCELED` rather than dropping CQEs).
-/
theorem T9a_linked_chain_length_preserved (outcomes : List Int32) :
    (evalLinkedChain outcomes).length = outcomes.length := by
  induction outcomes with
  | nil => rfl
  | cons r rest ih =>
    unfold evalLinkedChain
    split
    · simp
    · simp [ih]

/--
  **T9b (Linked Chain Failure Cascade Theorem):**
  If `pre` consists solely of non-negative outcomes (`∀ x ∈ pre, ¬ (x < 0)`) and the
  operation immediately after `pre` fails (`err < 0`), then:
    - every predecessor in `pre` produces its own outcome unchanged;
    - the failing operation produces `err`; and
    - every successor in `post` deterministically produces `-ECANCELED` (`-125`).
-/
theorem T9b_linked_chain_error_cascade (pre post : List Int32) (err : Int32)
    (hPreOk : ∀ x ∈ pre, ¬ (x < 0)) (hErr : err < 0) :
    evalLinkedChain (pre ++ err :: post) =
      pre ++ err :: List.replicate post.length negEcanceled := by
  induction pre with
  | nil =>
    simp [evalLinkedChain, hErr]
  | cons a t ih =>
    have ha : ¬ (a < 0) := hPreOk a (List.mem_cons_self)
    have ht : ∀ x ∈ t, ¬ (x < 0) := fun x hx => hPreOk x (List.mem_cons_of_mem a hx)
    simp only [List.cons_append, evalLinkedChain, ha, ↓reduceIte, ih ht]

end Uring.Spec
