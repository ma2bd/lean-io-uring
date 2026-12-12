/-
  Uring/Spec/Switch.lean

  T12: Formal Structured Concurrency & Deterministic Drain Soundness for `Switch`.

  Connects our executable pinned-buffer ownership tracker (`RegionState`, `Uring/Region.lean`)
  and bounded drain termination theorem (`T7_drain_terminates`, `Uring/Spec/Ownership.lean`)
  directly to the `Switch.run` scope lifecycle (`Uring/Runtime.lean`):
    `running → draining → cleaning → exited`

  Proves in 100% pure Lean 4 (zero sorry, zero Mathlib, zero external solvers):
    - T12a (`T12a_switch_exit_implies_zero_live_fibers_and_buffers`): A `Switch` can NEVER
      exit while any child fiber is still pending or any pinned buffer slot is still owned
      by the Linux kernel (`kernelInFlight` or `cancelling`).
    - T12b (`T12b_switch_cleanup_lifo_order`): Cleanup hooks never execute during `running`
      or `draining`, and upon exit have executed in exact LIFO reverse-registration order.
    - T12c (`T12c_switch_bounded_drain_termination`): From any `draining` state whose buffer
      pool fits in `UInt32`, there exists a finite drain-and-cleanup trace reaching `exited`
      (reusing `T7_drain_terminates`).
-/
import Uring.RegionState
import Uring.Spec.Ownership

namespace Uring.Spec

/-- Lifecycle phase of a lexical structured-concurrency `Switch` scope. -/
inductive SwitchPhase where
  /-- Scope body and forked child fibers are actively executing and submitting I/O. -/
  | running
  /-- Body returned or a sibling errored: no new fibers/ops accepted; waiting for drain. -/
  | draining
  /-- All fibers and kernel DMA buffers have drained; executing registered LIFO cleanups. -/
  | cleaning
  /-- All cleanups have completed; `Switch.run` has returned cleanly. -/
  | exited
  deriving Repr, DecidableEq

/-- Formal operational state of a `Switch` scope paired with its pinned `RegionState`. -/
structure SwitchModel where
  /-- Current lifecycle phase of the `Switch`. -/
  phase            : SwitchPhase := .running
  /-- Number of forked child fibers that have not yet finished. -/
  pendingFibers    : Nat := 0
  /-- Pinned fixed-buffer arena ownership state (`Uring/Region.lean`). -/
  region           : RegionState
  /-- Stack of pending cleanup hook IDs (head is most recently registered). -/
  pendingCleanups  : List Nat := []
  /-- Audit log of all cleanup hook IDs registered during `running` (most recent first). -/
  registeredHooks  : List Nat := []
  /-- Cleanup hook IDs executed so far (oldest executed first, i.e. chronological order). -/
  executedCleanups : List Nat := []
  deriving Repr

namespace SwitchModel

/-- Initial active `SwitchModel` backed by a fresh `RegionState` of `slotCount × slotSize`. -/
def init (slotCount : Nat) (slotSize : UInt32) : SwitchModel :=
  { phase            := .running
    pendingFibers    := 0
    region           := RegionState.init slotCount slotSize true
    pendingCleanups  := []
    registeredHooks  := []
    executedCleanups := [] }

end SwitchModel

/-- Single-step operational transition relation for a `Switch` structured-concurrency scope. -/
inductive SwitchStep : SwitchModel → SwitchModel → Prop where
  /-- Fork a child fiber inside a `running` switch (`Switch.fork`). -/
  | forkFiber {m : SwitchModel} (hRun : m.phase = .running) :
      SwitchStep m { m with pendingFibers := m.pendingFibers + 1 }
  /-- A forked child fiber finishes (`running` or `draining`). -/
  | finishFiber {m : SwitchModel}
      (hPhase : m.phase = .running ∨ m.phase = .draining)
      (hPos : 0 < m.pendingFibers) :
      SwitchStep m { m with pendingFibers := m.pendingFibers - 1 }
  /-- Allocate a free pinned buffer slot (`free → userOwned`). -/
  | allocBuffer {m : SwitchModel} {s : SlotId} {r' : RegionState}
      (hRun : m.phase = .running)
      (hAlloc : m.region.alloc = some (s, r')) :
      SwitchStep m { m with region := r' }
  /-- Loan a `userOwned` buffer slot to the kernel for an in-flight SQE (`markInFlight`). -/
  | submitBuffer {m : SwitchModel} {s : SlotId} {tok : UInt64} {r' : RegionState}
      (hRun : m.phase = .running)
      (hMark : m.region.markInFlight s tok = .ok r') :
      SwitchStep m { m with region := r' }
  /-- Request async cancellation of an in-flight buffer slot (`markCancelling`). -/
  | cancelBuffer {m : SwitchModel} {s : SlotId} {tok : UInt64} {r' : RegionState}
      (hPhase : m.phase = .running ∨ m.phase = .draining)
      (hCancel : m.region.markCancelling s tok = .ok r') :
      SwitchStep m { m with region := r' }
  /-- Reap a CQE and reclaim kernel DMA ownership (`reclaimFromKernel`). -/
  | reclaimBuffer {m : SwitchModel} {s : SlotId} {tok : UInt64} {r' : RegionState}
      (hPhase : m.phase = .running ∨ m.phase = .draining)
      (hRec : m.region.reclaimFromKernel s tok = .ok r') :
      SwitchStep m { m with region := r' }
  /-- Return a `userOwned` buffer slot to the free list (`release`). -/
  | releaseBuffer {m : SwitchModel} {s : SlotId} {r' : RegionState}
      (hPhase : m.phase = .running ∨ m.phase = .draining)
      (hRel : m.region.release s = .ok r') :
      SwitchStep m { m with region := r' }
  /-- Register a resource cleanup hook (`Switch.onRelease`) onto the LIFO stack. -/
  | registerCleanup {m : SwitchModel} (hookId : Nat) (hRun : m.phase = .running) :
      SwitchStep m {
        m with
        pendingCleanups := hookId :: m.pendingCleanups
        registeredHooks := hookId :: m.registeredHooks
      }
  /-- Body completes or an error triggers cancellation: enter `draining`. -/
  | beginDrain {m : SwitchModel} (hRun : m.phase = .running) :
      SwitchStep m { m with phase := .draining }
  /-- Drain completes ONLY once every child fiber has finished AND zero kernel DMA slots remain. -/
  | finishDrain {m : SwitchModel}
      (hDrain : m.phase = .draining)
      (hFibers : m.pendingFibers = 0)
      (hBufs : m.region.inFlightCount = 0) :
      SwitchStep m { m with phase := .cleaning }
  /-- Pop and execute the top (most recently registered) cleanup hook in LIFO order. -/
  | runCleanup {m : SwitchModel} {hookId : Nat} {rest : List Nat}
      (hClean : m.phase = .cleaning)
      (hStack : m.pendingCleanups = hookId :: rest) :
      SwitchStep m {
        m with
        pendingCleanups  := rest
        executedCleanups := m.executedCleanups ++ [hookId]
      }
  /-- Exit `Switch.run` once every cleanup hook has run. -/
  | exitSwitch {m : SwitchModel}
      (hClean : m.phase = .cleaning)
      (hEmpty : m.pendingCleanups = []) :
      SwitchStep m { m with phase := .exited }

/-- Reflexive-transitive reachability for `SwitchStep`. -/
inductive SwitchReach : SwitchModel → SwitchModel → Prop where
  /-- Zero-step reachability (reflexivity). -/
  | refl (m : SwitchModel) : SwitchReach m m
  /-- Append one `SwitchStep` transition. -/
  | step {m₁ m₂ m₃ : SwitchModel} :
      SwitchReach m₁ m₂ → SwitchStep m₂ m₃ → SwitchReach m₁ m₃

/-- Helper: append two `SwitchReach` traces. -/
theorem SwitchReach.trans {m₁ m₂ m₃ : SwitchModel}
    (h1 : SwitchReach m₁ m₂) (h2 : SwitchReach m₂ m₃) : SwitchReach m₁ m₃ := by
  induction h2 with
  | refl => exact h1
  | step _ hS ih => exact .step ih hS

/-- Master structured-concurrency invariant for `SwitchModel` (T12). -/
structure SwitchInv (m : SwitchModel) : Prop where
  /-- Once past `draining` (`cleaning` or `exited`), zero fibers remain pending. -/
  cleanFibersZero : (m.phase = .cleaning ∨ m.phase = .exited) → m.pendingFibers = 0
  /-- Once past `draining` (`cleaning` or `exited`), zero kernel DMA buffers remain in flight. -/
  cleanBufsZero   : (m.phase = .cleaning ∨ m.phase = .exited) → m.region.inFlightCount = 0
  /-- Cleanup hooks never execute while the scope is still `running` or `draining`. -/
  noEarlyCleanup  : (m.phase = .running ∨ m.phase = .draining) → m.executedCleanups = []
  /-- LIFO conservation: `executedCleanups ++ pendingCleanups = registeredHooks` (most recent first). -/
  lifoOrder       : m.executedCleanups ++ m.pendingCleanups = m.registeredHooks
  /-- Once `exited`, zero pending cleanups remain. -/
  exitedNoPending : m.phase = .exited → m.pendingCleanups = []

/-- Initial state `SwitchModel.init` satisfies `SwitchInv`. -/
theorem SwitchInv.init (slotCount : Nat) (slotSize : UInt32) :
    SwitchInv (SwitchModel.init slotCount slotSize) where
  cleanFibersZero := fun h => by rcases h with h | h <;> cases h
  cleanBufsZero   := fun h => by rcases h with h | h <;> cases h
  noEarlyCleanup  := fun _ => rfl
  lifoOrder       := rfl
  exitedNoPending := fun h => by cases h

/-- Every `SwitchStep` preserves `SwitchInv`. -/
theorem SwitchStep.preserves_inv {m m' : SwitchModel}
    (hInv : SwitchInv m) (hStep : SwitchStep m m') : SwitchInv m' := by
  cases hStep with
  | forkFiber hRun =>
    exact ⟨fun h => (by dsimp only at h; rw [hRun] at h; rcases h with h | h <;> cases h),
           fun h => (by dsimp only at h; rw [hRun] at h; rcases h with h | h <;> cases h),
           fun _ => hInv.noEarlyCleanup (Or.inl hRun),
           hInv.lifoOrder,
           fun h => (by dsimp only at h; rw [hRun] at h; cases h)⟩
  | finishFiber hPhase _ =>
    exact ⟨fun h => (by dsimp only at h; rcases hPhase with hp | hp <;> (rw [hp] at h; rcases h with h | h <;> cases h)),
           fun h => (by dsimp only at h; rcases hPhase with hp | hp <;> (rw [hp] at h; rcases h with h | h <;> cases h)),
           fun _ => hInv.noEarlyCleanup hPhase,
           hInv.lifoOrder,
           fun h => (by dsimp only at h; rcases hPhase with hp | hp <;> (rw [hp] at h; cases h))⟩
  | allocBuffer hRun _ =>
    exact ⟨fun h => (by dsimp only at h; rw [hRun] at h; rcases h with h | h <;> cases h),
           fun h => (by dsimp only at h; rw [hRun] at h; rcases h with h | h <;> cases h),
           fun _ => hInv.noEarlyCleanup (Or.inl hRun),
           hInv.lifoOrder,
           fun h => (by dsimp only at h; rw [hRun] at h; cases h)⟩
  | submitBuffer hRun _ =>
    exact ⟨fun h => (by dsimp only at h; rw [hRun] at h; rcases h with h | h <;> cases h),
           fun h => (by dsimp only at h; rw [hRun] at h; rcases h with h | h <;> cases h),
           fun _ => hInv.noEarlyCleanup (Or.inl hRun),
           hInv.lifoOrder,
           fun h => (by dsimp only at h; rw [hRun] at h; cases h)⟩
  | cancelBuffer hPhase _ =>
    exact ⟨fun h => (by dsimp only at h; rcases hPhase with hp | hp <;> (rw [hp] at h; rcases h with h | h <;> cases h)),
           fun h => (by dsimp only at h; rcases hPhase with hp | hp <;> (rw [hp] at h; rcases h with h | h <;> cases h)),
           fun _ => hInv.noEarlyCleanup hPhase,
           hInv.lifoOrder,
           fun h => (by dsimp only at h; rcases hPhase with hp | hp <;> (rw [hp] at h; cases h))⟩
  | reclaimBuffer hPhase _ =>
    exact ⟨fun h => (by dsimp only at h; rcases hPhase with hp | hp <;> (rw [hp] at h; rcases h with h | h <;> cases h)),
           fun h => (by dsimp only at h; rcases hPhase with hp | hp <;> (rw [hp] at h; rcases h with h | h <;> cases h)),
           fun _ => hInv.noEarlyCleanup hPhase,
           hInv.lifoOrder,
           fun h => (by dsimp only at h; rcases hPhase with hp | hp <;> (rw [hp] at h; cases h))⟩
  | releaseBuffer hPhase _ =>
    exact ⟨fun h => (by dsimp only at h; rcases hPhase with hp | hp <;> (rw [hp] at h; rcases h with h | h <;> cases h)),
           fun h => (by dsimp only at h; rcases hPhase with hp | hp <;> (rw [hp] at h; rcases h with h | h <;> cases h)),
           fun _ => hInv.noEarlyCleanup hPhase,
           hInv.lifoOrder,
           fun h => (by dsimp only at h; rcases hPhase with hp | hp <;> (rw [hp] at h; cases h))⟩
  | registerCleanup hookId hRun =>
    have hExecNil : m.executedCleanups = [] := hInv.noEarlyCleanup (Or.inl hRun)
    have hLifo : m.executedCleanups ++ (hookId :: m.pendingCleanups) = hookId :: m.registeredHooks := by
      have h0 := hInv.lifoOrder
      rw [hExecNil, List.nil_append] at h0 ⊢
      rw [h0]
    exact ⟨fun h => (by dsimp only at h; rw [hRun] at h; rcases h with h | h <;> cases h),
           fun h => (by dsimp only at h; rw [hRun] at h; rcases h with h | h <;> cases h),
           fun _ => hExecNil,
           hLifo,
           fun h => (by dsimp only at h; rw [hRun] at h; cases h)⟩
  | beginDrain hRun =>
    exact ⟨fun h => (by dsimp only at h; rcases h with h | h <;> cases h),
           fun h => (by dsimp only at h; rcases h with h | h <;> cases h),
           fun _ => hInv.noEarlyCleanup (Or.inl hRun),
           hInv.lifoOrder,
           fun h => (by dsimp only at h; cases h)⟩
  | finishDrain _ hFibers hBufs =>
    exact ⟨fun _ => hFibers,
           fun _ => hBufs,
           fun h => (by dsimp only at h; rcases h with h | h <;> cases h),
           hInv.lifoOrder,
           fun h => (by dsimp only at h; cases h)⟩
  | @runCleanup hookId rest hClean hStack =>
    have hLifo : (m.executedCleanups ++ [hookId]) ++ rest = m.registeredHooks := by
      simpa [hStack, List.append_assoc] using hInv.lifoOrder
    exact ⟨fun _ => hInv.cleanFibersZero (Or.inl hClean),
           fun _ => hInv.cleanBufsZero (Or.inl hClean),
           fun h => (by dsimp only at h; rw [hClean] at h; rcases h with h | h <;> cases h),
           hLifo,
           fun h => (by dsimp only at h; rw [hClean] at h; cases h)⟩
  | exitSwitch hClean hEmpty =>
    exact ⟨fun _ => hInv.cleanFibersZero (Or.inl hClean),
           fun _ => hInv.cleanBufsZero (Or.inl hClean),
           fun h => (by dsimp only at h; rcases h with h | h <;> cases h),
           hInv.lifoOrder,
           fun _ => hEmpty⟩

/-- Every reachable `SwitchModel` satisfies `SwitchInv`. -/
theorem SwitchReach.inv {slotCount : Nat} {slotSize : UInt32} {m : SwitchModel}
    (hReach : SwitchReach (SwitchModel.init slotCount slotSize) m) : SwitchInv m := by
  induction hReach with
  | refl => exact SwitchInv.init slotCount slotSize
  | step _ hS ih => exact hS.preserves_inv ih

/--
  **T12a (`Switch` Exit Safety — Zero Leaked Fibers & Zero Kernel-Owned DMA Buffers):**
  Whenever a reachable `Switch` has exited (`m.phase = .exited`), zero forked fibers remain
  pending, `m.region.inFlightCount = 0`, and EVERY buffer slot in `m.region.states` is free
  of kernel ownership (`isKernelOwned = false`).
-/
theorem T12a_switch_exit_implies_zero_live_fibers_and_buffers
    {slotCount : Nat} {slotSize : UInt32} {m : SwitchModel}
    (hReach : SwitchReach (SwitchModel.init slotCount slotSize) m)
    (hExited : m.phase = .exited) :
    m.pendingFibers = 0 ∧
    m.region.inFlightCount = 0 ∧
    ∀ (i : Nat) (h : i < m.region.states.size), isKernelOwned m.region.states[i] = false := by
  have hInv := hReach.inv
  have hF := hInv.cleanFibersZero (Or.inr hExited)
  have hB := hInv.cleanBufsZero (Or.inr hExited)
  exact ⟨hF, hB, (T5d_zero_inFlightCount_iff_no_kernel_slots m.region).mp hB⟩

/--
  **T12b (`Switch` LIFO Cleanup Ordering & No Premature Cleanup):**
  In every reachable `Switch` state:
    1. No cleanup hook runs while `phase` is `running` or `draining`.
    2. Once `exited`, `executedCleanups` equals `registeredHooks` (exact LIFO reverse of
       registration order, since `registeredHooks` stores the most recently registered hook first).
-/
theorem T12b_switch_cleanup_lifo_order
    {slotCount : Nat} {slotSize : UInt32} {m : SwitchModel}
    (hReach : SwitchReach (SwitchModel.init slotCount slotSize) m) :
    ((m.phase = .running ∨ m.phase = .draining) → m.executedCleanups = []) ∧
    (m.phase = .exited → m.executedCleanups = m.registeredHooks) := by
  have hInv := hReach.inv
  refine ⟨hInv.noEarlyCleanup, fun hEx => ?_⟩
  have hNil := hInv.exitedNoPending hEx
  have hL := hInv.lifoOrder
  rw [hNil, List.append_nil] at hL
  exact hL

/-- Helper: lift `DrainSteps` from `RegionState` (`Ownership.lean`) into `SwitchReach` during `draining`. -/
private theorem lift_drainSteps {n : Nat} {r₁ r₂ : RegionState} (hSteps : DrainSteps n r₁ r₂)
    (m : SwitchModel) (hPhase : m.phase = .draining) (hReg : m.region = r₁) :
    SwitchReach m { m with region := r₂ } := by
  induction hSteps generalizing m with
  | zero _ =>
    subst hReg
    exact .refl m
  | @succ _ _ rMid _ hOne _ ih =>
    cases hOne with
    | reclaim hRec =>
      subst hReg
      have hStep1 : SwitchStep m { m with region := rMid } :=
        .reclaimBuffer (Or.inr hPhase) hRec
      have hRest := ih { m with region := rMid } hPhase rfl
      exact .trans (.step (.refl m) hStep1) hRest

/-- Helper: drain `k` pending fibers down to `0` during `draining`. -/
private theorem drain_fibers (k : Nat) (m : SwitchModel)
    (hPhase : m.phase = .draining) (hFib : m.pendingFibers = k) :
    SwitchReach m { m with pendingFibers := 0 } := by
  induction k generalizing m with
  | zero =>
    have hEq : { m with pendingFibers := 0 } = m := by cases m; simp at hFib; simp [hFib]
    rw [hEq]
    exact .refl m
  | succ k' ih =>
    have hPos : 0 < m.pendingFibers := by omega
    have hStep1 : SwitchStep m { m with pendingFibers := m.pendingFibers - 1 } :=
      .finishFiber (Or.inr hPhase) hPos
    have hRest := ih { m with pendingFibers := m.pendingFibers - 1 } hPhase (by dsimp; omega)
    exact .trans (.step (.refl m) hStep1) hRest

/-- Helper: execute all remaining pending cleanup hooks during `cleaning` and exit,
    leaving `pendingFibers` and `region` unchanged. -/
private theorem run_all_cleanups (hooks : List Nat) (m : SwitchModel)
    (hPhase : m.phase = .cleaning) (hStack : m.pendingCleanups = hooks) :
    ∃ m', SwitchReach m m' ∧ m'.phase = .exited ∧
      m'.pendingFibers = m.pendingFibers ∧ m'.region = m.region := by
  induction hooks generalizing m with
  | nil =>
    exact ⟨{ m with phase := .exited }, .step (.refl m) (.exitSwitch hPhase hStack), rfl, rfl, rfl⟩
  | cons h rest ih =>
    let m1 : SwitchModel := {
      m with
      pendingCleanups  := rest
      executedCleanups := m.executedCleanups ++ [h]
    }
    have hStep1 : SwitchStep m m1 := .runCleanup hPhase hStack
    obtain ⟨m', hRest, hEx, hFib, hReg⟩ := ih m1 hPhase rfl
    exact ⟨m', .trans (.step (.refl m) hStep1) hRest, hEx, hFib, hReg⟩

/--
  **T12c (`Switch` Bounded Drain & Cleanup Termination Theorem):**
  From ANY `draining` `SwitchModel` whose buffer pool fits in `UInt32` (`m.region.states.size ≤ UInt32.size`),
  under weak fairness (fibers finish and in-flight CQEs arrive), there exists a finite execution
  trace reaching a cleanly exited state `m'` (`m'.phase = .exited`, zero fibers, zero kernel DMA buffers).
-/
theorem T12c_switch_bounded_drain_termination (m : SwitchModel)
    (hDrain : m.phase = .draining)
    (hBound : m.region.states.size ≤ UInt32.size) :
    ∃ m', SwitchReach m m' ∧
      m'.phase = .exited ∧
      m'.pendingFibers = 0 ∧
      m'.region.inFlightCount = 0 := by
  -- Stage 1: Drain all kernel-owned pinned buffers via T7_drain_terminates
  obtain ⟨rClean, hDrainSteps, hBufZero, _⟩ := T7_drain_terminates m.region hBound
  let m1 : SwitchModel := { m with region := rClean }
  have hR1 : SwitchReach m m1 := lift_drainSteps hDrainSteps m hDrain rfl
  -- Stage 2: Wait for all forked child fibers to finish
  let m2 : SwitchModel := { m1 with pendingFibers := 0 }
  have hR2 : SwitchReach m1 m2 := drain_fibers m1.pendingFibers m1 hDrain rfl
  -- Stage 3: Transition draining → cleaning
  let m3 : SwitchModel := { m2 with phase := .cleaning }
  have hS3 : SwitchStep m2 m3 := .finishDrain hDrain rfl hBufZero
  -- Stage 4: Execute all LIFO cleanups and exit
  obtain ⟨m4, hR4, hEx, hF4, hReg4⟩ := run_all_cleanups m3.pendingCleanups m3 rfl rfl
  exact ⟨m4, .trans (.trans hR1 (.step hR2 hS3)) hR4, hEx, hF4, by rw [hReg4]; exact hBufZero⟩

end Uring.Spec
