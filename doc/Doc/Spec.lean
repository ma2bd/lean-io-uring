import VersoManual
import Uring.Spec.Abstract
import Uring.Spec.RAView

open Verso.Genre Manual
open Uring.Spec

set_option pp.rawOnError true

#doc (Manual) "Concurrent Semantics: Abstract and Weak-Memory Models" =>

%%%
shortTitle := "Concurrent Semantics"
%%%

Standard sequential `IO` treats external effects as an opaque `RealWorld` token and cannot express
interleavings or memory-ordering hazards between userspace and the Linux kernel. `Uring/Spec/`
factors the concurrent semantics into two layers: an idealized atomic multiset specification
(`Abstract.lean`) and a non-SC Release-Acquire view operational semantics (`RAView.lean`).

# Tier 1: Idealized atomic multiset specification

`AbstractState` models an asynchronous I/O engine with no rings, no indices, and no weak memory.
Operations may complete in any order (`AbstractStep.kernelExec`), yet every submitted token is
conserved exactly once across `pending ⊎ completed ⊎ reaped`.

{docstring AbstractState}

{docstring AbstractState.SameMultiset}

{docstring AbstractState.Conserved}

{docstring AbstractEvent}

{docstring AbstractStep}

{docstring AbstractReach}

{docstring AbstractStep.preserves_conserved}

{docstring AbstractReach.conserved}

# Tier 2: Weak-memory Release-Acquire view LTS

To capture C11 `acquire`/`release` memory ordering faithfully without assuming Sequential
Consistency, each shared SQE and CQE slot records a timestamped write history (`SlotHistory`), and
each agent (`User` and `Kernel`) maintains a per-slot visibility view (`SlotView`). A non-atomic
read by an agent with view `viewTs` may non-deterministically observe *any* historical write with
timestamp `≥ viewTs`.

{docstring SlotHistory}

{docstring SlotHistory.WellFormed}

{docstring SlotHistory.CanRead}

{docstring SlotHistory.canRead_latest_unique}

{docstring SlotView}

{docstring RAWorld}

{docstring RAEvent}

{docstring RAStep}

{docstring RAReach}

# Why release/acquire fences are strictly necessary

Because `CanRead` permits stale reads whenever an agent's view lags behind `latestTimestamp`, the model
genuinely distinguishes `acquire`/`release` from `relaxed`. Replacing `store_release(sq_tail)`
with a `relaxed` store (updating `sqPublishedTail` without publishing `userSqView`) allows the kernel
to read a stale `default` SQE (`userData = 0`) instead of the submitted SQE (`userData = 42`).

{docstring buggyRelaxedPublishSqTail}

{docstring relaxed_sq_tail_loses_visibility}
