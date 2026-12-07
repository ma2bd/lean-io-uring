/-
  Uring/Spec/Abstract.lean

  Tier 1 Formal Specification: Idealized Atomic I/O Multiset Model.
  No ring buffers, no indices, no memory ordering—just unordered completion
  with exact-once token conservation (no lost, duplicated, or fabricated ops).
-/
import Uring.ABI

namespace Uring.Spec

/-- Idealized abstract state of all submitted, in-flight, completed, and reaped ops. -/
structure AbstractState where
  /-- Ghost audit list of all submitted `user_data` tokens. -/
  submitted : List UInt64 := []
  /-- Operations submitted by userspace and not yet executed by the kernel. -/
  pending   : List RawSqe := []
  /-- Operations completed by the kernel and not yet reaped by userspace. -/
  completed : List RawCqe := []
  /-- Operations reaped by userspace. -/
  reaped    : List RawCqe := []
  deriving Repr

namespace AbstractState

def empty : AbstractState := {}

/-- All tokens currently tracked across pending, completed, and reaped pools. -/
def allTokens (s : AbstractState) : List UInt64 :=
  s.pending.map (·.userData) ++ s.completed.map (·.userData) ++ s.reaped.map (·.userData)

/-- Multiset equivalence expressed cleanly via element counts (zero Mathlib deps). -/
def SameMultiset {α : Type} [DecidableEq α] (xs ys : List α) : Prop :=
  ∀ x, xs.count x = ys.count x

theorem SameMultiset.refl {α : Type} [DecidableEq α] (xs : List α) :
    SameMultiset xs xs := fun _ => rfl

theorem SameMultiset.symm {α : Type} [DecidableEq α] {xs ys : List α}
    (h : SameMultiset xs ys) : SameMultiset ys xs := fun x => (h x).symm

theorem SameMultiset.trans {α : Type} [DecidableEq α] {xs ys zs : List α}
    (h1 : SameMultiset xs ys) (h2 : SameMultiset ys zs) : SameMultiset xs zs :=
  fun x => (h1 x).trans (h2 x)

/-- Exact-once conservation invariant:
    1. Every submitted token is unique (no duplicate submissions).
    2. The multiset of `(pending ⊎ completed ⊎ reaped)` tokens equals `submitted`.
    Together, these guarantee no submission is ever lost, duplicated, or fabricated. -/
structure Conserved (s : AbstractState) : Prop where
  /-- Every submitted `user_data` token is globally unique (no duplicate submissions). -/
  submittedNodup : s.submitted.Nodup
  /-- Multiset conservation: `(pending ⊎ completed ⊎ reaped)` tokens equal `submitted`. -/
  tokenConservation : SameMultiset s.allTokens s.submitted

theorem Conserved.empty : Conserved AbstractState.empty where
  submittedNodup := List.nodup_nil
  tokenConservation := fun _ => rfl

end AbstractState

/-- Abstract observable events of an asynchronous I/O engine. -/
inductive AbstractEvent where
  /-- Userspace submits a fresh SQE. -/
  | submit (sqe : RawSqe)
  /-- Kernel executes a pending SQE into a matching CQE. -/
  | kernelExec (sqe : RawSqe) (cqe : RawCqe)
  /-- Userspace reaps a completed CQE. -/
  | reap (cqe : RawCqe)
  deriving Repr

/-- Idealized single-step transition relation (permits arbitrary completion reordering). -/
inductive AbstractStep : AbstractState → AbstractEvent → AbstractState → Prop where
  /-- Submit a fresh SQE whose token has never been submitted before. -/
  | submit {s : AbstractState} {sqe : RawSqe}
      (hFresh : sqe.userData ∉ s.submitted) :
      AbstractStep s (.submit sqe) {
        s with
        submitted := sqe.userData :: s.submitted
        pending   := sqe :: s.pending
      }
  /-- Non-deterministically pick any pending SQE and complete it into a matching CQE. -/
  | kernelExec {s : AbstractState} {pre post : List RawSqe} {sqe : RawSqe} {cqe : RawCqe}
      (hPending : s.pending = pre ++ sqe :: post)
      (hMatch   : cqe.userData = sqe.userData) :
      AbstractStep s (.kernelExec sqe cqe) {
        s with
        pending   := pre ++ post
        completed := cqe :: s.completed
      }
  /-- Non-deterministically reap any completed CQE into the reaped log. -/
  | reap {s : AbstractState} {pre post : List RawCqe} {cqe : RawCqe}
      (hComp : s.completed = pre ++ cqe :: post) :
      AbstractStep s (.reap cqe) {
        s with
        completed := pre ++ post
        reaped    := cqe :: s.reaped
      }

/-- Reflexive-transitive closure of `AbstractStep`. -/
inductive AbstractReach : AbstractState → AbstractState → Prop where
  /-- Zero-step reachability (reflexivity). -/
  | refl (s : AbstractState) : AbstractReach s s
  /-- Append one `AbstractStep` transition to a reachable trace. -/
  | step {s₁ s₂ s₃ : AbstractState} {e : AbstractEvent} :
      AbstractReach s₁ s₂ → AbstractStep s₂ e s₃ → AbstractReach s₁ s₃

/-- Every `AbstractStep` preserves exact-once token conservation. -/
theorem AbstractStep.preserves_conserved {s s' : AbstractState} {e : AbstractEvent}
    (hInv : s.Conserved) (hStep : AbstractStep s e s') : s'.Conserved := by
  cases hStep with
  | submit hFresh =>
    refine ⟨List.nodup_cons.mpr ⟨hFresh, hInv.submittedNodup⟩, ?_⟩
    intro x
    have h0 := hInv.tokenConservation x
    simp only [AbstractState.allTokens, List.map_cons, List.cons_append, List.count_cons] at h0 ⊢
    omega
  | kernelExec hPending hMatch =>
    refine ⟨hInv.submittedNodup, ?_⟩
    intro x
    have h0 := hInv.tokenConservation x
    simp only [AbstractState.allTokens, hPending, List.map_append, List.map_cons,
               List.count_append, List.count_cons, hMatch] at h0 ⊢
    omega
  | reap hComp =>
    refine ⟨hInv.submittedNodup, ?_⟩
    intro x
    have h0 := hInv.tokenConservation x
    simp only [AbstractState.allTokens, hComp, List.map_append, List.map_cons,
               List.count_append, List.count_cons] at h0 ⊢
    omega

/-- Any reachable `AbstractState` satisfies exact-once token conservation (no drops, no duplicates). -/
theorem AbstractReach.conserved {s : AbstractState}
    (hReach : AbstractReach AbstractState.empty s) : s.Conserved := by
  induction hReach with
  | refl => exact AbstractState.Conserved.empty
  | step _ hStep ih => exact hStep.preserves_conserved ih

/-- Self-contained characterization of `Nodup` via element counts (zero Mathlib deps). -/
theorem nodup_iff_count_le_one {α : Type} [DecidableEq α] (xs : List α) :
    xs.Nodup ↔ ∀ x, xs.count x ≤ 1 := by
  induction xs with
  | nil => simp
  | cons a t ih =>
    constructor
    · intro h x
      rw [List.nodup_cons] at h
      have ht := ih.mp h.2 x
      rw [List.count_cons]
      by_cases hxa : a == x
      · have hEq : a = x := beq_iff_eq.mp hxa
        subst hEq
        have hZero : t.count a = 0 := List.count_eq_zero.mpr h.1
        simp [hZero]
      · simp [hxa, ht]
    · intro h
      rw [List.nodup_cons]
      constructor
      · intro hMem
        have hPos : 0 < t.count a := List.count_pos_iff.mpr hMem
        have ha := h a
        rw [List.count_cons] at ha
        simp at ha
        omega
      · exact ih.mpr fun x => by
          have hx := h x
          rw [List.count_cons] at hx
          omega

/-- Corollary: Every reaped token is unique (no duplicate completions) and was previously submitted. -/
theorem AbstractState.Conserved.reaped_nodup {s : AbstractState} (h : s.Conserved) :
    (s.reaped.map (·.userData)).Nodup := by
  have hAllNodup : s.allTokens.Nodup := by
    rw [nodup_iff_count_le_one]
    intro x
    rw [h.tokenConservation x]
    exact (nodup_iff_count_le_one s.submitted).mp h.submittedNodup x
  simp only [AbstractState.allTokens] at hAllNodup
  exact (List.nodup_append.mp hAllNodup).2.1

theorem AbstractState.Conserved.reaped_subset_submitted {s : AbstractState} (h : s.Conserved)
    {cqe : RawCqe} (hMem : cqe ∈ s.reaped) : cqe.userData ∈ s.submitted := by
  have hCountPos : 0 < s.allTokens.count cqe.userData := by
    have hIn : cqe.userData ∈ s.reaped.map (·.userData) := List.mem_map_of_mem hMem
    have hPos : 0 < (s.reaped.map (·.userData)).count cqe.userData :=
      List.count_pos_iff.mpr hIn
    simp only [AbstractState.allTokens, List.count_append]
    omega
  rw [h.tokenConservation cqe.userData] at hCountPos
  exact List.count_pos_iff.mp hCountPos

end Uring.Spec
