import VersoManual
import Uring.Spec.Modular
import Uring.Spec.Proofs
import Uring.Spec.Ownership
import Uring.Spec.ExecBridge
import Uring.Spec.Multishot
import Uring.Spec.BufferRing
import Uring.Spec.Sqpoll
import Uring.Spec.Switch
import Uring.Spec.EndToEnd
import Uring.Spec.Witnesses
import Uring.Spec.Claims

open Verso.Genre Manual
open Uring.Spec

set_option pp.rawOnError true

#doc (Manual) "Mechanized Proofs (T1–T12 & Executable Refinement)" =>

%%%
shortTitle := "Proofs (T1–T12)"
%%%

All theorems in this chapter are proved in 100% pure Lean 4 (`Uring/Spec/Modular.lean`,
`Uring/Spec/Proofs.lean`, `Uring/Spec/Ownership.lean`, `Uring/Spec/ExecBridge.lean`,
`Uring/Spec/Multishot.lean`, `Uring/Spec/BufferRing.lean`, `Uring/Spec/Sqpoll.lean`, and
`Uring/Spec/Switch.lean`), checked by `Audit.lean` to depend only on `propext`,
`Classical.choice`, and `Quot.sound` (zero `sorryAx`, zero `Lean.ofReduceBool`).

# Modular 32-bit wrap-around lemmas (`Uring/Spec/Modular.lean`)

Before reasoning about concurrency, we prove that wrapping `UInt32` arithmetic faithfully
represents unbounded monotonic `Nat` cursors for every power-of-two `RingGeometry`, even across the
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

{docstring SlotHistory.canRead_ge_latest_unique}

{docstring T3_kernel_consume_exact_sqe}

{docstring T3_user_reap_exact_cqe}

# T4: Forward simulation and exact-once submission conservation

`SimRelation` relates the weak-memory two-ring state (combining the live SQ window with `inKernel`,
and the live CQ window with the `IORING_FEAT_NODROP` `overflow` queue) to `AbstractState`.
Every `RAStep` simulates zero or one `AbstractStep`s, yielding the headline conservation theorem:
under the SPSC release-acquire discipline, no submission is ever lost, duplicated, or fabricated.

{docstring SimRelation}

{docstring raStep_simulates}

{docstring T4_raReach_simulates_abstract}

{docstring T4_no_lost_or_duplicated_submissions}

# T5: Buffer ownership, cancellation drain safety, and ABA rejection (`Uring/Spec/Ownership.lean`)

Proved directly on the executable `RegionState` (`Uring/Region.lean`) and generational
`InFlightTable` (`Uring/Core.lean`):

{docstring T5a_no_user_access_while_in_flight}

{docstring T5b_cancel_still_blocks_user_access}

{docstring T5c_reclaim_exact_token}

{docstring T5d_zero_inFlightCount_iff_no_kernel_slots}

{docstring userData_pack_slotIndex}

{docstring userData_pack_generation}

{docstring T5e_table_insert_complete_roundtrip}

{docstring T5f_table_complete_rejects_duplicate_or_aba}

{docstring T5g_slot_partition_conservation}

# T7: Bounded drain liveness and termination (`Uring/Spec/Ownership.lean`)

Under weak fairness (each in-flight kernel operation eventually produces a CQE reclaiming its
pinned slot), every `RegionState` drains to zero kernel-owned slots in exactly `rs.inFlightCount`
reclamation steps—guaranteeing `Switch.run` teardown always terminates.

{docstring T7_reclaim_decreases_inFlightCount}

{docstring DrainStep}

{docstring DrainSteps}

{docstring T7_drain_terminates}

# Closing the spec-to-implementation gap (`Uring/Spec/ExecBridge.lean`)

Instantiating the production `RingMem` typeclass on a weak-memory `RAWorld` interpreter
(`RAExecM`), we prove directly on the *actual executable* functions `RingState.init`,
`RingState.tryPushSqe`, `RingState.tryPopCqe`, `RingState.submitAndWait`, and the coupled
`CoreEngine` operations (`submitOp`, `flush`, `reapOne`) that every execution step refines
`RAReach`, preserves `RingSync`, and enforces generational `InFlightTable` invariants—inheriting
T1–T5 directly on the executable code.

{docstring RAViewBounded}

{docstring RingSync}

{docstring exec_init_refines}

{docstring exec_tryPushSqe_refines}

{docstring exec_tryPopCqe_refines}

{docstring exec_submitAndWait_refines}

{docstring exec_tryPushSqe_preserves_exact_once}

{docstring exec_coreEngine_submitOp_refines}

{docstring exec_coreEngine_flush_refines}

{docstring exec_coreEngine_reapOne_refines}

# T8 & T9: Multishot `IORING_CQE_F_MORE` streams and linked SQE chains (`Uring/Spec/Multishot.lean`)

Milestone M7 extends the formal semantics to the advanced Linux `io_uring` features introduced in
M5 and M6:

* *T8 (Multishot 1-to-many streams):* Generalizes T4 to mixed 1-shot and multishot operations
  where a single SQE emits zero or more intermediate CQEs (`IORING_CQE_F_MORE = true`) before a
  single final retiring CQE (`hasMore = false`), proving exact-once retirement, zero
  post-retirement completions, and executable `InFlightTable.peek` preservation.
* *T9 (Linked SQE chains):* Formalizes `IOSQE_IO_LINK` sequential execution, proving exact CQE
  count preservation and deterministic `-ECANCELED` (`-125`) cascading for every successor after
  the first failing operation in a linked chain.

{docstring MultishotState}

{docstring MultishotStep}

{docstring T8a_multishot_safety}

{docstring T8b_table_peek_preserves_multishot}

{docstring evalLinkedChain}

{docstring T9a_linked_chain_length_preserved}

{docstring T9b_linked_chain_error_cascade}

# T10: Provided Buffer Ring weak-memory safety (`Uring/Spec/BufferRing.lean`)

`IORING_REGISTER_PBUF_RING` introduces a *third* SPSC lock-free ring where userspace recycles
`struct io_uring_buf` descriptors via `store_release(br->tail)` and the kernel consumes them for
`IOSQE_BUFFER_SELECT` operations. We prove boundedness (`T10a`), disjoint descriptor-slot
ownership (`T10b`), Release-Acquire descriptor visibility (`T10c`), and a negative counterexample
(`T10d`) proving that a relaxed `br->tail` store leaks stale descriptors.

{docstring BufferDesc}

{docstring PBufWorld}

{docstring PBufStep}

{docstring PBufInv}

{docstring T10a_pbuf_bounded_and_wrap_safe}

{docstring T10b_pbuf_disjoint_slot_ownership}

{docstring T10c_pbuf_ra_descriptor_visibility}

{docstring T10d_relaxed_pbuf_tail_loses_descriptor}

# T11: `IORING_SETUP_SQPOLL` Dekker lost-wakeup protocol (`Uring/Spec/Sqpoll.lean`)

In `SQPOLL` mode, the kernel polling thread parks via a Dekker store-load handshake over
`sq_tail` and `IORING_SQ_NEED_WAKEUP`. We prove both halves: under a full store-load fence,
no submitted SQE can ever be stranded with the kernel asleep and userspace skipping
`IORING_ENTER_SQ_WAKEUP` (`T11a`); without the store-load barrier, store-buffer reordering admits
a constructive lost-wakeup deadlock (`T11b`).

{docstring SqpollState}

{docstring SqpollFencedStep}

{docstring SqpollInv}

{docstring T11a_sqpoll_no_lost_wakeup}

{docstring UnfencedSqpollState}

{docstring T11b_sqpoll_without_barrier_loses_wakeup}

# T12: `Switch` structured concurrency drain & LIFO cleanup (`Uring/Spec/Switch.lean`)

Connecting `RegionState` and `T7_drain_terminates` directly to the `Switch.run` scope lifecycle
(`running → draining → cleaning → exited`), we prove zero leaked fibers or kernel-owned DMA
buffers upon exit (`T12a`), strict post-drain LIFO cleanup ordering (`T12b`), and finite bounded
drain-and-cleanup termination under weak fairness (`T12c`).

{docstring SwitchPhase}

{docstring SwitchModel}

{docstring SwitchStep}

{docstring SwitchInv}

{docstring T12a_switch_exit_implies_zero_live_fibers_and_buffers}

{docstring T12b_switch_cleanup_lifo_order}

{docstring T12c_switch_bounded_drain_termination}

# Capstone end-to-end composition (`Uring/Spec/EndToEnd.lean`, `Witnesses.lean`, `Claims.lean`)

`EndToEnd.lean` plugs together the executable `CoreEngine`, the executable pinned buffer tracker
`RegionState` (`RegionInv`), generational token freshness (`TableInv`, `TableFreshBound`), and
the strict argument- and fence-checking weak-memory interpreter `RAExecState` into a single
coupled transition system (`SystemStep` / `SystemReach`), discharging every internal invariant in
one kernel-checked capstone theorem (`EndToEnd_system_safety`).

{docstring RegionInv}

{docstring TableInv}

{docstring TableFreshBound}

{docstring RAExecState}

{docstring raExec_rejects_bad_sqe_slot}

{docstring SystemState}

{docstring SystemInv}

{docstring EndToEnd_system_safety}

To prove that every transition system is non-vacuous (inhabited by realistic traces),
`Witnesses.lean` exhibits concrete reachable traces for all six transition systems, and
`Claims.lean` locks the exact types of `T1–T12`, negative counterexamples, and witnesses at
compile time.

{docstring witness_raReach_roundtrip}

{docstring witness_systemReach_sqpoll_roundtrip}

{docstring witness_pbufReach_register_consume_recycle}

{docstring witness_switchReach_full_lifecycle}
