import VersoManual
import Uring.Spec.Modular
import Uring.Spec.Proofs

open Verso.Genre Manual
open Uring.Spec

set_option pp.rawOnError true

#doc (Manual) "Mechanized Proofs (T1–T4)" =>

%%%
shortTitle := "Proofs (T1–T4)"
%%%

All theorems in this chapter are proved in 100% pure Lean 4 (`Uring/Spec/Modular.lean` and
`Uring/Spec/Proofs.lean`), checked by `Audit.lean` to depend only on `propext`,
`Classical.choice`, and `Quot.sound`.

# Modular 32-bit wrap-around lemmas (`Uring/Spec/Modular.lean`)

Before reasoning about concurrency, we prove that wrapping `UInt32` arithmetic faithfully
represents unbounded monotonic `Nat` cursors for every power-of-two `RingGeom`, even across the
`2^32 → 0` wrap-around boundary.

{docstring liveCount_ofNat_eq}

{docstring slot_ofNat_val}

{docstring slot_inj_in_window}

{docstring slot_disjoint_split}

# Master inductive invariant

`RAInv` combines cursor ordering, capacity bounds, slot history well-formedness, and
release-acquire visibility dominance across every live SQ and CQ interval.

{docstring RAInv}

{docstring RAStep.preserves_inv}

{docstring RAReach.inv}

# T1: Boundedness and wrap-around safety

{docstring T1_bounded_and_wrap_safe}

# T2: Disjoint slot ownership (Data-Race Freedom)

{docstring UserOwnsSqSlot}

{docstring KernelOwnsSqSlot}

{docstring UserOwnsCqSlot}

{docstring KernelOwnsCqSlot}

{docstring T2_disjoint_sq_ownership}

{docstring T2_disjoint_cq_ownership}

# T3: Release-Acquire visibility (zero stale reads)

{docstring SlotHist.canRead_ge_latest_unique}

{docstring T3_kernel_consume_exact_sqe}

{docstring T3_user_reap_exact_cqe}

# T4: Forward simulation and exact-once submission conservation

`SimRel` relates the weak-memory two-ring state (combining the live SQ window with `inKernel`,
and the live CQ window with the `IORING_FEAT_NODROP` `overflow` queue) to `AbstractState`.
Every `RAStep` simulates zero or one `AbstractStep`s, yielding the headline conservation theorem:
under the SPSC release-acquire discipline, no submission is ever lost, duplicated, or fabricated.

{docstring SimRel}

{docstring raStep_simulates}

{docstring T4_raReach_simulates_abstract}

{docstring T4_no_lost_or_duplicated_submissions}
