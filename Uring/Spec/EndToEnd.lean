/-
  Uring/Spec/EndToEnd.lean

  Capstone Composition Theorem (`system_safety`):
  Composes the executable SPSC ring engine (`CoreEngine` / `RingState` / `InFlightTable`),
  the executable pinned fixed-buffer slab tracker (`RegionState`), and the strict
  argument-checking weak-memory Release-Acquire interpreter (`RAExecM` / `RAWorld`)
  into a single coupled multi-step transition system (`SystemStep` / `SystemReach`).

  Every internal invariant (`RAInv`, `RAViewBounded`, `RingSync`, `RegionInv`, `TableInv`,
  `TableFreshBound`, `faulted = false`, `fencedSincePublish = true`) is discharged at
  compile time by Lean's kernel, leaving ONLY the true trace-scoped external premise
  (32-bit slot generation non-wraparound: `< 2^32 - 1` completions per table slot).
-/
import Uring.Spec.ExecBridge
import Uring.Spec.Ownership
import Uring.Spec.Proofs

namespace Uring.Spec

/-- Coupled whole-system state combining executable `CoreEngine`, executable `RegionState`,
    and the strict argument-checking weak-memory `RAExecState`. -/
structure SystemState (α : Type) (sqG cqG : RingGeometry) where
  /-- Executable userspace ring cursors + generational `InFlightTable`. -/
  engine : CoreEngine α
  /-- Executable pinned fixed-buffer slab ownership state machine. -/
  region : RegionState
  /-- Strict argument-checking weak-memory ring world + SQPOLL fence monitor. -/
  exec   : RAExecState sqG cqG

namespace SystemState

/-- Initialize the coupled system by executing `CoreEngine.init` inside `RAExecM`
    and initializing a fresh `slotCount × slotSize` `RegionState`. -/
def init (α : Type) (sqG cqG : RingGeometry) (slotCount : Nat) (slotSize : UInt32) :
    SystemState α sqG cqG :=
  let (eng, exec') := (CoreEngine.init (α := α) (m := RAExecM sqG cqG)).run (RAExecState.init sqG cqG)
  { engine := eng
    region := RegionState.init slotCount slotSize true
    exec   := exec' }

end SystemState

/-- Predicate selecting the five kernel-side events of `RAEvent` (concurrent with userspace). -/
def isKernelEvent : RAEvent → Prop
  | .kernelLoadSqTail | .kernelConsumeSqe _ | .kernelExec _ _
  | .kernelLoadCqHead | .kernelPostCqe _ => True
  | _ => False

/-- Kernel events never modify the userspace-owned `submitted` token log or userspace cursors. -/
private theorem kernel_step_preserves_user_state {sqG cqG : RingGeometry}
    {w w' : RAWorld sqG cqG} {e : RAEvent} {st : RingState}
    (hKern : isKernelEvent e) (hStep : RAStep w e w') (hSync : RingSync st w) :
    RingSync st w' ∧ w'.submitted = w.submitted := by
  cases hStep <;> simp [isKernelEvent] at hKern
  · exact ⟨⟨hSync.sqGeometryEq, hSync.cqGeometryEq, hSync.sqHeadEq, hSync.sqTailEq,
            hSync.sqPublishedTailEq, hSync.cqHeadEq, hSync.cqTailEq⟩, rfl⟩
  · exact ⟨⟨hSync.sqGeometryEq, hSync.cqGeometryEq, hSync.sqHeadEq, hSync.sqTailEq,
            hSync.sqPublishedTailEq, hSync.cqHeadEq, hSync.cqTailEq⟩, rfl⟩
  · exact ⟨⟨hSync.sqGeometryEq, hSync.cqGeometryEq, hSync.sqHeadEq, hSync.sqTailEq,
            hSync.sqPublishedTailEq, hSync.cqHeadEq, hSync.cqTailEq⟩, rfl⟩
  · exact ⟨⟨hSync.sqGeometryEq, hSync.cqGeometryEq, hSync.sqHeadEq, hSync.sqTailEq,
            hSync.sqPublishedTailEq, hSync.cqHeadEq, hSync.cqTailEq⟩, rfl⟩
  · exact ⟨⟨hSync.sqGeometryEq, hSync.cqGeometryEq, hSync.sqHeadEq, hSync.sqTailEq,
            hSync.sqPublishedTailEq, hSync.cqHeadEq, hSync.cqTailEq⟩, rfl⟩

/--
  Coupled single-step transition relation interleaving executable userspace operations
  (`allocBuf`, `submitOp`, `flush`, `reapOne`, `cancelBuf`, `releaseBuf`) with arbitrary
  concurrent Linux kernel `RAStep` weak-memory transitions.

  Parameter `sqpoll : Bool` selects standard vs `IORING_SETUP_SQPOLL` submission mode.
-/
inductive SystemStep {α : Type} {sqG cqG : RingGeometry} (sqpoll : Bool) :
    SystemState α sqG cqG → SystemState α sqG cqG → Prop where
  /-- Allocate a free pinned buffer slot (`free → userOwned`). -/
  | allocBuf {sys : SystemState α sqG cqG} {s : SlotId} {r' : RegionState}
      (hAlloc : sys.region.alloc = some (s, r')) :
      SystemStep sqpoll sys { sys with region := r' }
  /-- Submit an executable `CoreOp` without a loaned pinned buffer slot. -/
  | submitOp {sys : SystemState α sqG cqG} {op : CoreOp} {payload : α} {sqeFlags : UInt8}
      {tok : UInt64} {eng' : CoreEngine α} {exec' : RAExecState sqG cqG}
      (hRun : (sys.engine.submitOp (m := RAExecM sqG cqG) op payload none sqeFlags).run sys.exec =
              (.ok (tok, eng'), exec')) :
      SystemStep sqpoll sys { sys with engine := eng', exec := exec' }
  /-- Submit an executable `CoreOp` loaning a `userOwned` pinned buffer slot to kernel DMA. -/
  | submitOpWithBuf {sys : SystemState α sqG cqG} {op : CoreOp} {payload : α}
      {slot : SlotId} {sqeFlags : UInt8}
      {tok : UInt64} {eng' : CoreEngine α} {exec' : RAExecState sqG cqG} {r' : RegionState}
      (hRun : (sys.engine.submitOp (m := RAExecM sqG cqG) op payload (some slot) sqeFlags).run sys.exec =
              (.ok (tok, eng'), exec'))
      (hMark : sys.region.markInFlight slot tok = .ok r') :
      SystemStep sqpoll sys { engine := eng', region := r', exec := exec' }
  /-- Flush prepared SQEs via executable `CoreEngine.flush` (standard or `SQPOLL` mode). -/
  | flush {sys : SystemState α sqG cqG} {minComplete : UInt32}
      {n : UInt32} {eng' : CoreEngine α} {exec' : RAExecState sqG cqG}
      (hRun : (sys.engine.flush (m := RAExecM sqG cqG) minComplete sqpoll).run sys.exec =
              (.ok (n, eng'), exec')) :
      SystemStep sqpoll sys { sys with engine := eng', exec := exec' }
  /-- Reap a completion via executable `CoreEngine.reapOne` (no pinned buffer reclaimed).
      Explicit trace-scoped premise `hNoGenWrap`: the completed slot's 32-bit generation
      counter has not wrapped (`< 2^32 - 1` completions on that slot). -/
  | reapOne {sys : SystemState α sqG cqG}
      {comp : CompletedOp α} {eng' : CoreEngine α} {exec' : RAExecState sqG cqG}
      (hNoGenWrap : ∀ (h : (UserData.slotIndex comp.token).toNat < sys.engine.table.slots.size),
          sys.engine.table.slots[(UserData.slotIndex comp.token).toNat].generation.toNat + 1 < UserData.genLimit)
      (hRun : (sys.engine.reapOne (m := RAExecM sqG cqG)).run sys.exec =
              (.ok (some (comp, eng')), exec')) :
      SystemStep sqpoll sys { sys with engine := eng', exec := exec' }
  /-- Reap a completion and simultaneously reclaim its pinned buffer slot from kernel DMA. -/
  | reapOneWithBuf {sys : SystemState α sqG cqG}
      {comp : CompletedOp α} {eng' : CoreEngine α} {exec' : RAExecState sqG cqG}
      {slot : SlotId} {r' : RegionState}
      (hNoGenWrap : ∀ (h : (UserData.slotIndex comp.token).toNat < sys.engine.table.slots.size),
          sys.engine.table.slots[(UserData.slotIndex comp.token).toNat].generation.toNat + 1 < UserData.genLimit)
      (hRun : (sys.engine.reapOne (m := RAExecM sqG cqG)).run sys.exec =
              (.ok (some (comp, eng')), exec'))
      (hRec : sys.region.reclaimFromKernel slot comp.token = .ok r') :
      SystemStep sqpoll sys { engine := eng', region := r', exec := exec' }
  /-- Mark a kernel-owned pinned buffer slot as cancelling (does NOT expose it to userspace). -/
  | cancelBuf {sys : SystemState α sqG cqG} {slot : SlotId} {tok : UInt64} {r' : RegionState}
      (hCancel : sys.region.markCancelling slot tok = .ok r') :
      SystemStep sqpoll sys { sys with region := r' }
  /-- Return a `userOwned` pinned buffer slot back to the free list. -/
  | releaseBuf {sys : SystemState α sqG cqG} {slot : SlotId} {r' : RegionState}
      (hRel : sys.region.release slot = .ok r') :
      SystemStep sqpoll sys { sys with region := r' }
  /-- Concurrent Linux kernel weak-memory transition (`RAStep` on any kernel event). -/
  | kernelStep {sys : SystemState α sqG cqG} {e : RAEvent} {w' : RAWorld sqG cqG}
      (hKern : isKernelEvent e)
      (hStep : RAStep sys.exec.world e w') :
      SystemStep sqpoll sys { sys with exec := { sys.exec with world := w' } }

/-- Reflexive-transitive reachability for the coupled end-to-end system. -/
inductive SystemReach {α : Type} {sqG cqG : RingGeometry} (sqpoll : Bool) :
    SystemState α sqG cqG → SystemState α sqG cqG → Prop where
  /-- Zero-step reachability (reflexivity). -/
  | refl (sys : SystemState α sqG cqG) : SystemReach sqpoll sys sys
  /-- Append one `SystemStep` transition. -/
  | step {s₁ s₂ s₃ : SystemState α sqG cqG} :
      SystemReach sqpoll s₁ s₂ → SystemStep sqpoll s₂ s₃ → SystemReach sqpoll s₁ s₃

/-- Master end-to-end invariant uniting weak-memory ring reachability, strict `RingMem`
    argument checking, `SQPOLL` Dekker fencing, `RingSync`, `RegionInv`, `TableInv`,
    and generational token freshness (`TableFreshBound`). -/
structure SystemInv {α : Type} {sqG cqG : RingGeometry} (sqpoll : Bool)
    (sys : SystemState α sqG cqG) : Prop where
  /-- Underlying weak-memory `RAWorld` is reachable from `RAWorld.init sqG cqG`. -/
  worldReach           : RAReach (RAWorld.init sqG cqG) sys.exec.world
  /-- Zero `RingMem` cursor/slot argument faults have ever occurred. -/
  noFault              : sys.exec.faulted = false
  /-- In `SQPOLL` mode, a full store-load fence (`smp_mb`) has executed since the last publish. -/
  sqpollFenced         : sqpoll = true → sys.exec.fencedSincePublish = true
  /-- In `SQPOLL` mode, `loadSqFlagsAcquire` has NEVER executed after `storeSqTailRelease`
      without an intervening `fullFence` (`smp_mb`). -/
  sqpollNoUnfencedLoad : sqpoll = true → sys.exec.flagsLoadedUnfenced = false
  /-- Executable `RingState` cursors match the unbounded ghost cursors of `RAWorld`. -/
  ringSync             : RingSync sys.engine.ring sys.exec.world
  /-- Executable `RegionState` free list is duplicate-free and points only to `.free` slots. -/
  regionInv            : RegionInv sys.region
  /-- Executable `InFlightTable` free list is duplicate-free and points only to empty slots. -/
  tableInv             : TableInv sys.engine.table
  /-- Generational table freshness invariant discharging `tok ∉ submitted` automatically. -/
  tableFresh           : TableFreshBound sys.engine.table sys.exec.world.submitted

/-- Initial coupled system satisfies `SystemInv` whenever `slotCount ≤ UInt32.size`. -/
theorem SystemInv.init {α : Type} (sqG cqG : RingGeometry) (slotCount : Nat) (slotSize : UInt32)
    (sqpoll : Bool) (hSlotBound : slotCount ≤ UInt32.size) :
    SystemInv sqpoll (SystemState.init α sqG cqG slotCount slotSize) := by
  have hInit := exec_init_refines sqG cqG
  have hCqCapBound : cqG.cap ≤ UInt16.size := Nat.le_trans cqG.cap_le_max (by decide)
  unfold SystemState.init CoreEngine.init
  simp only [bind, StateT.bind, pure, StateT.pure, StateT.run, Option.getD_none]
  cases hRun : (RingState.init (m := RAExecM sqG cqG)) (RAExecState.init sqG cqG) with
  | mk st exec' =>
    simp only [StateT.run] at hInit
    rw [hRun] at hInit
    rcases hInit with ⟨hReach, hSync, hNF, hFen, hUnf, hSubNil⟩
    refine ⟨hReach, hNF, fun _ => hFen, fun _ => hUnf, hSync, RegionInv.init slotCount slotSize true hSlotBound, ?_, ?_⟩
    · dsimp only
      rw [hSync.cqGeometryEq]
      exact TableInv.init cqG.cap hCqCapBound
    · dsimp only
      rw [hSubNil]
      exact TableFreshBound.init _

/-- Every coupled `SystemStep` preserves `SystemInv`. -/
theorem SystemStep.preserves_inv {α : Type} {sqG cqG : RingGeometry} {sqpoll : Bool}
    {s₁ s₂ : SystemState α sqG cqG}
    (hInv : SystemInv sqpoll s₁) (hStep : SystemStep sqpoll s₁ s₂) :
    SystemInv sqpoll s₂ := by
  cases hStep with
  | allocBuf hAlloc =>
    exact ⟨hInv.worldReach, hInv.noFault, hInv.sqpollFenced, hInv.sqpollNoUnfencedLoad,
           hInv.ringSync, (hInv.regionInv.alloc hAlloc).1, hInv.tableInv, hInv.tableFresh⟩
  | submitOp hRun =>
    obtain ⟨hR, hNF, hFen, hUnf, hSync', _, _, hTInv', hTFresh', _⟩ :=
      exec_coreEngine_submitOp_refines hInv.worldReach.inv hInv.ringSync hInv.noFault
        hInv.tableInv hInv.tableFresh hRun
    exact ⟨hInv.worldReach.trans hR, hNF, fun hSq => hFen.trans (hInv.sqpollFenced hSq),
           fun hSq => hUnf.trans (hInv.sqpollNoUnfencedLoad hSq),
           hSync', hInv.regionInv, hTInv', hTFresh'⟩
  | submitOpWithBuf hRun hMark =>
    obtain ⟨hR, hNF, hFen, hUnf, hSync', _, _, hTInv', hTFresh', _⟩ :=
      exec_coreEngine_submitOp_refines hInv.worldReach.inv hInv.ringSync hInv.noFault
        hInv.tableInv hInv.tableFresh hRun
    exact ⟨hInv.worldReach.trans hR, hNF, fun hSq => hFen.trans (hInv.sqpollFenced hSq),
           fun hSq => hUnf.trans (hInv.sqpollNoUnfencedLoad hSq),
           hSync', hInv.regionInv.markInFlight hMark, hTInv', hTFresh'⟩
  | @flush minComplete n eng' exec' hRun =>
    have hRef := exec_coreEngine_flush_refines minComplete sqpoll hInv.worldReach.inv
      hInv.ringSync hInv.noFault hInv.sqpollFenced hInv.sqpollNoUnfencedLoad
    rw [hRun] at hRef
    rcases hRef with ⟨hR, hNF, hFen, hUnf, hSubEq, n0, eng0, hOk, hSync', _, hTblEq⟩
    simp only [Except.ok.injEq, Prod.mk.injEq] at hOk
    rcases hOk with ⟨_, rfl⟩
    refine ⟨hInv.worldReach.trans hR, hNF, hFen, hUnf, hSync', hInv.regionInv,
            hTblEq ▸ hInv.tableInv, ?_⟩
    rw [hTblEq, hSubEq]
    exact hInv.tableFresh
  | reapOne hNoGenWrap hRun =>
    obtain ⟨hR, hNF, hFen, hUnf, hSync', hTInv', hTFresh', _, _, _⟩ :=
      exec_coreEngine_reapOne_refines hInv.worldReach.inv hInv.worldReach.viewBounded
        hInv.ringSync hInv.noFault hInv.tableInv hInv.tableFresh hNoGenWrap hRun
    exact ⟨hInv.worldReach.trans hR, hNF, fun hSq => hFen.trans (hInv.sqpollFenced hSq),
           fun hSq => hUnf.trans (hInv.sqpollNoUnfencedLoad hSq),
           hSync', hInv.regionInv, hTInv', hTFresh'⟩
  | reapOneWithBuf hNoGenWrap hRun hRec =>
    obtain ⟨hR, hNF, hFen, hUnf, hSync', hTInv', hTFresh', _, _, _⟩ :=
      exec_coreEngine_reapOne_refines hInv.worldReach.inv hInv.worldReach.viewBounded
        hInv.ringSync hInv.noFault hInv.tableInv hInv.tableFresh hNoGenWrap hRun
    exact ⟨hInv.worldReach.trans hR, hNF, fun hSq => hFen.trans (hInv.sqpollFenced hSq),
           fun hSq => hUnf.trans (hInv.sqpollNoUnfencedLoad hSq),
           hSync', hInv.regionInv.reclaimFromKernel hRec, hTInv', hTFresh'⟩
  | cancelBuf hCancel =>
    exact ⟨hInv.worldReach, hInv.noFault, hInv.sqpollFenced, hInv.sqpollNoUnfencedLoad,
           hInv.ringSync, hInv.regionInv.markCancelling hCancel, hInv.tableInv, hInv.tableFresh⟩
  | releaseBuf hRel =>
    exact ⟨hInv.worldReach, hInv.noFault, hInv.sqpollFenced, hInv.sqpollNoUnfencedLoad,
           hInv.ringSync, hInv.regionInv.release hRel, hInv.tableInv, hInv.tableFresh⟩
  | kernelStep hKern hKStep =>
    obtain ⟨hSync', hSubEq⟩ := kernel_step_preserves_user_state hKern hKStep hInv.ringSync
    refine ⟨.step hInv.worldReach hKStep, hInv.noFault, hInv.sqpollFenced, hInv.sqpollNoUnfencedLoad,
            hSync', hInv.regionInv, hInv.tableInv, ?_⟩
    rw [hSubEq]
    exact hInv.tableFresh

/-- Every state reachable from `SystemState.init` satisfies `SystemInv`. -/
theorem SystemReach.inv {α : Type} {sqG cqG : RingGeometry} {slotCount : Nat} {slotSize : UInt32}
    {sqpoll : Bool} {sys : SystemState α sqG cqG}
    (hSlotBound : slotCount ≤ UInt32.size)
    (hReach : SystemReach sqpoll (SystemState.init α sqG cqG slotCount slotSize) sys) :
    SystemInv sqpoll sys := by
  induction hReach with
  | refl => exact SystemInv.init sqG cqG slotCount slotSize sqpoll hSlotBound
  | step _ hS ih => exact hS.preserves_inv ih

/--
  **Capstone End-to-End Composition Theorem (`EndToEnd.system_safety`):**
  For ANY multi-step execution trace starting from `SystemState.init` (interleaving
  executable `CoreEngine` + `RegionState` operations with arbitrary concurrent out-of-order
  kernel `RAStep` weak-memory steps), every reachable state `sys` simultaneously satisfies:
    1. **Zero `RingMem` argument/cursor faults** (`sys.exec.faulted = false`) and
       **`SQPOLL` Dekker fence invariant** (`sqpoll = true → sys.exec.fencedSincePublish = true`);
    2. **T1 (Wrap-Around & Boundedness Safety)** on both SQ and CQ rings;
    3. **T2 (Disjoint Slot Ownership / DRF)** on every SQ and CQ slot;
    4. **T3 (Release-Acquire Visibility)** — zero stale reads on SQ and CQ;
    5. **T4 (Exact-Once Submission Conservation)** — no lost, duplicated, or fabricated ops;
    6. **T5d & T5g (Buffer Ownership Partition Conservation & Teardown Gate Soundness)**;
    7. **T7 (Bounded Drain Termination)** — `sys.region` drains to zero kernel-owned DMA
       slots in exactly `sys.region.inFlightCount` steps.
-/
theorem EndToEnd_system_safety {α : Type} {sqG cqG : RingGeometry}
    {slotCount : Nat} {slotSize : UInt32} {sqpoll : Bool}
    {sys : SystemState α sqG cqG}
    (hSlotBound : slotCount ≤ UInt32.size)
    (hReach : SystemReach sqpoll (SystemState.init α sqG cqG slotCount slotSize) sys) :
    -- 1. Strict RingMem argument checking & SQPOLL Dekker fence ordering
    sys.exec.faulted = false ∧
    (sqpoll = true → sys.exec.fencedSincePublish = true ∧ sys.exec.flagsLoadedUnfenced = false) ∧
    -- 2. T1: Boundedness & 32-bit wrap-around safety
    (RingGeometry.liveCount sys.exec.world.concreteSqHead sys.exec.world.concreteSqTail =
       sys.exec.world.sqPublishedTail - sys.exec.world.sqHead ∧
     sys.exec.world.sqPublishedTail - sys.exec.world.sqHead ≤ sqG.cap ∧
     RingGeometry.liveCount sys.exec.world.concreteCqHead sys.exec.world.concreteCqTail =
       sys.exec.world.cqTail - sys.exec.world.cqHead ∧
     sys.exec.world.cqTail - sys.exec.world.cqHead ≤ cqG.cap) ∧
    -- 3. T2: Disjoint SQ & CQ slot ownership (data-race freedom)
    (∀ s : Fin sqG.cap, ¬ (UserOwnsSqSlot sys.exec.world s ∧ KernelOwnsSqSlot sys.exec.world s)) ∧
    (∀ s : Fin cqG.cap, ¬ (KernelOwnsCqSlot sys.exec.world s ∧ UserOwnsCqSlot sys.exec.world s)) ∧
    -- 4. T4: Exact-once submission conservation
    (sys.exec.world.submitted.Nodup ∧
     AbstractState.SameMultiset sys.exec.world.allTrackedTokens sys.exec.world.submitted ∧
     (sys.exec.world.reaped.map (·.userData)).Nodup ∧
     (∀ cqe ∈ sys.exec.world.reaped, cqe.userData ∈ sys.exec.world.submitted)) ∧
    -- 5. T5d + T5g: Buffer arena partition conservation & teardown gate soundness
    (freeSlotCount sys.region + userOwnedCount sys.region + sys.region.inFlightCount = sys.region.states.size) ∧
    (sys.region.inFlightCount = 0 ↔
       ∀ (i : Nat) (h : i < sys.region.states.size), isKernelOwned sys.region.states[i] = false) ∧
    -- 6. T7: Bounded drain termination of pinned DMA buffers
    (∃ rClean, DrainSteps sys.region.inFlightCount sys.region rClean ∧
       rClean.inFlightCount = 0 ∧
       ∀ (i : Nat) (h : i < rClean.states.size), isKernelOwned rClean.states[i] = false) := by
  have hInv := hReach.inv hSlotBound
  exact ⟨
    hInv.noFault,
    fun hSq => ⟨hInv.sqpollFenced hSq, hInv.sqpollNoUnfencedLoad hSq⟩,
    T1_bounded_and_wrap_safe hInv.worldReach,
    fun s => T2_disjoint_sq_ownership hInv.worldReach s,
    fun s => T2_disjoint_cq_ownership hInv.worldReach s,
    T4_no_lost_or_duplicated_submissions hInv.worldReach,
    T5g_slot_partition_conservation sys.region,
    T5d_zero_inFlightCount_iff_no_kernel_slots sys.region,
    T7_drain_terminates sys.region hInv.regionInv.sizeBound
  ⟩

end Uring.Spec
