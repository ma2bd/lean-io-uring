/-
  Uring/Spec/ExecBridge.lean

  Closing the Spec-to-Implementation Gap (Executable `RingState` & `CoreEngine` → `RAStep` Refinement):

  Instantiates the exact same polymorphic `RingMem` interface used by the production
  Linux backend (`Uring/RingMem.lean`) on a **strict argument-checking** weak-memory
  `RAWorld` interpreter (`RAExecM`), and proves directly on the executable functions
  `RingState.{init, tryPushSqe, tryPopCqe, submitAndWait}` and
  `CoreEngine.{submitOp, flush, reapOne}` that every execution step:
    1. Passes the exact expected `UInt32` cursor/slot arguments to `writeSqe`,
       `storeSqTailRelease`, `readCqe`, and `storeCqHeadRelease` (`s'.faulted = false`);
    2. Emits `fullFence` (`smp_mb`) between `storeSqTailRelease` and `loadSqFlagsAcquire`
       whenever `sqpoll = true` (`s'.fencedSincePublish = true`, linking T11 to executable code);
    3. Produces a valid `RAReach` trace preserving `RingSync`, `TableInv`, and `TableFreshBound`;
    4. Automatically discharges token freshness (`tok ∉ w.submitted`) from `InFlightTable`
       generational tracking (zero ad-hoc freshness axioms!).
-/
import Uring.RingMem
import Uring.Core
import Uring.Spec.Proofs
import Uring.Spec.Ownership
import Uring.Spec.Multishot

namespace Uring.Spec

/-- Causality upper-bound invariant: no agent or atomic fence view can ever exceed
    a slot's `latestTimestamp` (no reading from the future). -/
structure RAViewBounded {sqG cqG : RingGeometry} (w : RAWorld sqG cqG) : Prop where
  /-- Userspace CQ view never exceeds any slot's latest write timestamp. -/
  userCqLe    : ∀ s, w.userCqView s ≤ (w.cqMem s).latestTimestamp
  /-- Kernel CQ view never exceeds any slot's latest write timestamp. -/
  kernelCqLe  : ∀ s, w.kernelCqView s ≤ (w.cqMem s).latestTimestamp
  /-- Released `cqTailReleaseView` never exceeds any slot's latest write timestamp. -/
  cqTailReleaseLe : ∀ s, w.cqTailReleaseView s ≤ (w.cqMem s).latestTimestamp
  /-- Released `cqHeadReleaseView` never exceeds any slot's latest write timestamp. -/
  cqHeadReleaseLe : ∀ s, w.cqHeadReleaseView s ≤ (w.cqMem s).latestTimestamp

theorem RAViewBounded.init (sqG cqG : RingGeometry) : RAViewBounded (RAWorld.init sqG cqG) where
  userCqLe    := fun _ => Nat.le_refl 0
  kernelCqLe  := fun _ => Nat.le_refl 0
  cqTailReleaseLe := fun _ => Nat.le_refl 0
  cqHeadReleaseLe := fun _ => Nat.le_refl 0

theorem RAStep.preserves_viewBounded {sqG cqG : RingGeometry} {w w' : RAWorld sqG cqG} {e : RAEvent}
    (hB : RAViewBounded w) (hStep : RAStep w e w') : RAViewBounded w' := by
  cases hStep with
  | userLoadSqHead => exact ⟨hB.userCqLe, hB.kernelCqLe, hB.cqTailReleaseLe, hB.cqHeadReleaseLe⟩
  | userWriteSqe _ _ => exact ⟨hB.userCqLe, hB.kernelCqLe, hB.cqTailReleaseLe, hB.cqHeadReleaseLe⟩
  | userPublishSqTail _ => exact ⟨hB.userCqLe, hB.kernelCqLe, hB.cqTailReleaseLe, hB.cqHeadReleaseLe⟩
  | kernelLoadSqTail => exact ⟨hB.userCqLe, hB.kernelCqLe, hB.cqTailReleaseLe, hB.cqHeadReleaseLe⟩
  | kernelConsumeSqe _ _ => exact ⟨hB.userCqLe, hB.kernelCqLe, hB.cqTailReleaseLe, hB.cqHeadReleaseLe⟩
  | kernelExec _ _ => exact ⟨hB.userCqLe, hB.kernelCqLe, hB.cqTailReleaseLe, hB.cqHeadReleaseLe⟩
  | kernelLoadCqHead =>
    refine ⟨hB.userCqLe, ?_, hB.cqTailReleaseLe, hB.cqHeadReleaseLe⟩
    intro s
    exact Nat.max_le.mpr ⟨hB.kernelCqLe s, hB.cqHeadReleaseLe s⟩
  | @kernelPostCqe _ _ cqe _ _ =>
    let s0 := cqG.slot (UInt32.ofNat w.cqTail)
    have hUpd : ∀ s,
        (w.kernelCqView.update s0 ((w.cqMem s0).latestTimestamp + 1)) s ≤
          (w.writeCqMem s0 cqe s).latestTimestamp := by
      intro s
      dsimp only [RAWorld.writeCqMem]
      by_cases hs : s = s0
      · subst hs; simp [SlotHistory.write]
      · rw [SlotView.update_other _ _ hs, ite_eq_right_iff.mpr (fun h => absurd h hs)]
        exact hB.kernelCqLe s
    have hMono : ∀ s, (w.cqMem s).latestTimestamp ≤ (w.writeCqMem s0 cqe s).latestTimestamp := by
      intro s
      dsimp only [RAWorld.writeCqMem]
      by_cases hs : s = s0
      · subst hs; simp [SlotHistory.write]
      · rw [ite_eq_right_iff.mpr (fun h => absurd h hs)]; exact Nat.le_refl _
    exact ⟨fun s => Nat.le_trans (hB.userCqLe s) (hMono s),
           hUpd,
           hUpd,
           fun s => Nat.le_trans (hB.cqHeadReleaseLe s) (hMono s)⟩
  | userLoadCqTail =>
    refine ⟨?_, hB.kernelCqLe, hB.cqTailReleaseLe, hB.cqHeadReleaseLe⟩
    intro s
    exact Nat.max_le.mpr ⟨hB.userCqLe s, hB.cqTailReleaseLe s⟩
  | userReapCqe _ _ =>
    exact ⟨hB.userCqLe, hB.kernelCqLe, hB.cqTailReleaseLe, hB.userCqLe⟩

theorem RAReach.viewBounded {sqG cqG : RingGeometry} {w : RAWorld sqG cqG}
    (hReach : RAReach (RAWorld.init sqG cqG) w) : RAViewBounded w := by
  induction hReach with
  | refl => exact RAViewBounded.init sqG cqG
  | step _ hStep ih => exact hStep.preserves_viewBounded ih

theorem RAReach.trans {sqG cqG : RingGeometry} {w₁ w₂ w₃ : RAWorld sqG cqG}
    (h1 : RAReach w₁ w₂) (h2 : RAReach w₂ w₃) : RAReach w₁ w₃ := by
  induction h2 with
  | refl => exact h1
  | step _ hS ih => exact .step ih hS

/-- Synchronization invariant tying the executable `RingState` cursors (`UInt32`)
    to the unbounded ghost cursors of the weak-memory `RAWorld`. -/
structure RingSync {sqG cqG : RingGeometry} (st : RingState) (w : RAWorld sqG cqG) : Prop where
  /-- Executable SQ geometry matches the weak-memory model's `sqG`. -/
  sqGeometryEq   : st.sqGeometry = sqG
  /-- Executable CQ geometry matches the weak-memory model's `cqG`. -/
  cqGeometryEq   : st.cqGeometry = cqG
  /-- Executable cached `sqHead` equals `UInt32.ofNat w.userCachedSqHead`. -/
  sqHeadEq   : st.sqHead = UInt32.ofNat w.userCachedSqHead
  /-- Executable local `sqTail` equals `UInt32.ofNat w.userSqTail`. -/
  sqTailEq   : st.sqTail = UInt32.ofNat w.userSqTail
  /-- Executable published `sqPublishedTail` equals `UInt32.ofNat w.sqPublishedTail`. -/
  sqPublishedTailEq    : st.sqPublishedTail = UInt32.ofNat w.sqPublishedTail
  /-- Executable `cqHead` equals `UInt32.ofNat w.cqHead`. -/
  cqHeadEq   : st.cqHead = UInt32.ofNat w.cqHead
  /-- Executable cached `cqTail` equals `UInt32.ofNat w.userCachedCqTail`. -/
  cqTailEq   : st.cqTail = UInt32.ofNat w.userCachedCqTail

/--
  Strict argument-checking interpreter state wrapping `RAWorld`:
    - `faulted` becomes `true` if userspace ever passes a wrong `UInt32` slot or cursor
      argument to `writeSqe`, `storeSqTailRelease`, `readCqe`, or `storeCqHeadRelease`.
    - `fencedSincePublish` becomes `false` upon `storeSqTailRelease` and is restored to
      `true` only by `fullFence` (`smp_mb`), verifying `SQPOLL` Dekker ordering directly on
      executable `RingState.submitAndWait`.
-/
structure RAExecState (sqG cqG : RingGeometry) where
  /-- Underlying weak-memory Release-Acquire ring world. -/
  world               : RAWorld sqG cqG
  /-- Sticky fault flag set if any `RingMem` call receives a mismatched cursor/slot argument. -/
  faulted             : Bool := false
  /-- True iff a `fullFence` (`smp_mb`) has executed since the most recent `storeSqTailRelease`. -/
  fencedSincePublish  : Bool := true
  /-- Sticky monitor latching `true` if `loadSqFlagsAcquire` ever executes while
      `fencedSincePublish = false` (detects missing or misordered `SQPOLL` Dekker `smp_mb`). -/
  flagsLoadedUnfenced : Bool := false

namespace RAExecState

/-- Initial unfaulted, fenced execution state over `RAWorld.init sqG cqG`. -/
def init (sqG cqG : RingGeometry) : RAExecState sqG cqG :=
  { world := RAWorld.init sqG cqG
    faulted := false
    fencedSincePublish := true
    flagsLoadedUnfenced := false }

end RAExecState

/-- Strict argument-checking weak-memory `RingMem` execution monad. -/
abbrev RAExecM (sqG cqG : RingGeometry) := StateT (RAExecState sqG cqG) Id

/--
  Strict weak-memory `RingMem` instance directly driving `RAWorld` transitions while
  checking every passed `UInt32` cursor/slot argument against the ghost world.
  Passing an incorrect cursor to `writeSqe`, `storeSqTailRelease`, `readCqe`, or
  `storeCqHeadRelease` latches `faulted := true` and refuses to advance `world`.
-/
instance (sqG cqG : RingGeometry) : RingMem (RAExecM sqG cqG) where
  sqGeometry := return sqG
  cqGeometry := return cqG
  loadSqHeadAcquire := do
    modify fun s => {
      s with
      world := {
        s.world with
        userCachedSqHead := s.world.sqHead
        userSqView       := s.world.userSqView.merge s.world.sqHeadReleaseView
      }
    }
    return UInt32.ofNat (← get).world.sqHead
  storeSqTailRelease val := modify fun s =>
    if val == UInt32.ofNat s.world.userSqTail then
      { s with
        world := {
          s.world with
          sqPublishedTail   := s.world.userSqTail
          sqTailReleaseView := s.world.userSqView
        }
        fencedSincePublish := false }
    else
      { s with faulted := true }
  fullFence := modify fun s => { s with fencedSincePublish := true }
  loadSqFlagsAcquire := do
    modify fun s => { s with flagsLoadedUnfenced := s.flagsLoadedUnfenced || !s.fencedSincePublish }
    let s ← get
    return if s.world.overflow.isEmpty then 0 else SqFlags.cqOverflow
  loadCqTailAcquire := do
    modify fun s => {
      s with
      world := {
        s.world with
        userCachedCqTail := s.world.cqTail
        userCqView       := s.world.userCqView.merge s.world.cqTailReleaseView
      }
    }
    return UInt32.ofNat (← get).world.cqTail
  storeCqHeadRelease val := modify fun s =>
    if val == UInt32.ofNat (s.world.cqHead + 1) then
      let cqe := (s.world.cqMem (cqG.slot (UInt32.ofNat s.world.cqHead))).latestValue
      { s with
        world := {
          s.world with
          cqHead            := s.world.cqHead + 1
          cqHeadReleaseView := s.world.userCqView
          reaped            := cqe :: s.world.reaped
        } }
    else
      { s with faulted := true }
  writeSqe slotIdx sqe := modify fun s =>
    if slotIdx == UInt32.ofNat s.world.userSqTail then
      let slot := sqG.slot (UInt32.ofNat s.world.userSqTail)
      { s with
        world := {
          s.world with
          sqMem      := s.world.writeSqMem slot sqe
          userSqView := s.world.userSqView.update slot ((s.world.sqMem slot).latestTimestamp + 1)
          userSqTail := s.world.userSqTail + 1
          submitted  := sqe.userData :: s.world.submitted
        } }
    else
      { s with faulted := true }
  readCqe slotIdx := do
    let s ← get
    if slotIdx == UInt32.ofNat s.world.cqHead then
      return (s.world.cqMem (cqG.slot slotIdx)).latestValue
    else
      set { s with faulted := true }
      return default
  enter _ _ _ := return .ok 0

/-- Helper: `UInt32.ofNat n + 1 = UInt32.ofNat (n + 1)`. -/
private theorem uint32_ofNat_add_one (n : Nat) :
    UInt32.ofNat n + 1 = UInt32.ofNat (n + 1) := by
  apply UInt32.toNat_inj.mp
  simp [UInt32.toNat_add]

/-- Sanity check (non-vacuity of strict argument checking): writing an SQE to a mismatched
    slot index (`userSqTail + 1` instead of `userSqTail`) immediately trips `faulted = true`. -/
theorem raExec_rejects_bad_sqe_slot (sqG cqG : RingGeometry) (sqe : RawSqe) :
    ((RingMem.writeSqe (m := RAExecM sqG cqG) 1 sqe).run (RAExecState.init sqG cqG)).2.faulted = true := by
  rfl

/-- Sanity check (non-vacuity of `SQPOLL` Dekker fence ordering): issuing `fullFence` *after*
    `loadSqFlagsAcquire` instead of *between* `storeSqTailRelease` and `loadSqFlagsAcquire`
    latches `flagsLoadedUnfenced = true` even though `fencedSincePublish = true` at the end. -/
theorem raExec_detects_unfenced_sq_flags_load (sqG cqG : RingGeometry) :
    let act : RAExecM sqG cqG UInt32 := do
      RingMem.storeSqTailRelease 0
      let fl ← RingMem.loadSqFlagsAcquire
      RingMem.fullFence
      return fl
    (act.run (RAExecState.init sqG cqG)).2.flagsLoadedUnfenced = true := by
  rfl

private theorem raExec_writeSqe_eq {sqG cqG : RingGeometry} (s : RAExecState sqG cqG)
    {slotIdx : UInt32} (sqe : RawSqe) (h : slotIdx = UInt32.ofNat s.world.userSqTail) :
    (RingMem.writeSqe (m := RAExecM sqG cqG) slotIdx sqe) s =
      ((), { s with
        world := {
          s.world with
          sqMem      := s.world.writeSqMem (sqG.slot (UInt32.ofNat s.world.userSqTail)) sqe
          userSqView := s.world.userSqView.update (sqG.slot (UInt32.ofNat s.world.userSqTail))
                          ((s.world.sqMem (sqG.slot (UInt32.ofNat s.world.userSqTail))).latestTimestamp + 1)
          userSqTail := s.world.userSqTail + 1
          submitted  := sqe.userData :: s.world.submitted
        } }) := by
  simp [RingMem.writeSqe, modify, modifyGet, MonadStateOf.modifyGet, StateT.modifyGet, h]; rfl

private theorem raExec_storeSqTail_eq {sqG cqG : RingGeometry} (s : RAExecState sqG cqG)
    {val : UInt32} (h : val = UInt32.ofNat s.world.userSqTail) :
    (RingMem.storeSqTailRelease (m := RAExecM sqG cqG) val) s =
      ((), { s with
        world := {
          s.world with
          sqPublishedTail   := s.world.userSqTail
          sqTailReleaseView := s.world.userSqView
        }
        fencedSincePublish := false }) := by
  simp [RingMem.storeSqTailRelease, modify, modifyGet, MonadStateOf.modifyGet, StateT.modifyGet, h]; rfl

private theorem raExec_readCqe_eq {sqG cqG : RingGeometry} (s : RAExecState sqG cqG)
    {slotIdx : UInt32} (h : slotIdx = UInt32.ofNat s.world.cqHead) :
    (RingMem.readCqe (m := RAExecM sqG cqG) slotIdx) s =
      ((s.world.cqMem (cqG.slot slotIdx)).latestValue, s) := by
  simp [RingMem.readCqe, bind, StateT.bind, pure, StateT.pure, get, getThe, MonadStateOf.get,
        StateT.get, h]

private theorem raExec_storeCqHead_eq {sqG cqG : RingGeometry} (s : RAExecState sqG cqG)
    {val : UInt32} (h : val = UInt32.ofNat (s.world.cqHead + 1)) :
    (RingMem.storeCqHeadRelease (m := RAExecM sqG cqG) val) s =
      ((), { s with
        world := {
          s.world with
          cqHead            := s.world.cqHead + 1
          cqHeadReleaseView := s.world.userCqView
          reaped            := (s.world.cqMem (cqG.slot (UInt32.ofNat s.world.cqHead))).latestValue :: s.world.reaped
        } }) := by
  simp [RingMem.storeCqHeadRelease, modify, modifyGet, MonadStateOf.modifyGet, StateT.modifyGet, h]; rfl

/-- Helper: `RingState.cachedSqFree` matches the exact ghost free space `sqCap - (userSqTail - userCachedSqHead)`. -/
theorem RingSync.cachedSqFree_eq {sqG cqG : RingGeometry} {st : RingState} {w : RAWorld sqG cqG}
    (hInv : RAInv w) (hSync : RingSync st w) :
    st.cachedSqFree = sqG.cap - (w.userSqTail - w.userCachedSqHead) := by
  unfold RingState.cachedSqFree
  rw [hSync.sqGeometryEq, hSync.sqHeadEq, hSync.sqTailEq]
  have hLe : w.userCachedSqHead ≤ w.userSqTail := by
    have := hInv.sqCachedLeHead; have := hInv.sqHeadLeKernel
    have := hInv.sqKernelLePub; have := hInv.sqPublishedLeUser; omega
  have hBd : w.userSqTail - w.userCachedSqHead ≤ sqG.cap := by
    have := hInv.sqBounded; omega
  rw [liveCount_ofNat_eq sqG hLe hBd]

/-- Helper: `RingState.cachedCqReady` matches the exact ghost ready count `userCachedCqTail - cqHead`. -/
theorem RingSync.cachedCqReady_eq {sqG cqG : RingGeometry} {st : RingState} {w : RAWorld sqG cqG}
    (hInv : RAInv w) (hSync : RingSync st w) :
    st.cachedCqReady = w.userCachedCqTail - w.cqHead := by
  unfold RingState.cachedCqReady
  rw [hSync.cqHeadEq, hSync.cqTailEq]
  have hLe : w.cqHead ≤ w.userCachedCqTail := hInv.cqHeadLeUser
  have hBd : w.userCachedCqTail - w.cqHead ≤ cqG.cap := by
    have := hInv.cqCachedLeHead; have := hInv.cqUserLeTail; have := hInv.cqBounded; omega
  rw [liveCount_ofNat_eq cqG hLe hBd]

/--
  **Executable Initialization Refinement:**
  Running the executable `RingState.init` on `RAExecState.init sqG cqG` produces a synchronized,
  unfaulted, fenced `(st, s')` whose world is reachable via `RAReach` and has `submitted = []`.
-/
theorem exec_init_refines (sqG cqG : RingGeometry) :
    let (st, s') := (RingState.init (m := RAExecM sqG cqG)).run (RAExecState.init sqG cqG)
    RAReach (RAWorld.init sqG cqG) s'.world ∧
    RingSync st s'.world ∧
    s'.faulted = false ∧
    s'.fencedSincePublish = true ∧
    s'.flagsLoadedUnfenced = false ∧
    s'.world.submitted = [] := by
  let w0 := RAWorld.init sqG cqG
  let w1 : RAWorld sqG cqG := {
    w0 with
    userCachedSqHead := w0.sqHead
    userSqView       := w0.userSqView.merge w0.sqHeadReleaseView
  }
  let w2 : RAWorld sqG cqG := {
    w1 with
    userCachedCqTail := w1.cqTail
    userCqView       := w1.userCqView.merge w1.cqTailReleaseView
  }
  have h1 : RAStep w0 .userLoadSqHead w1 := .userLoadSqHead
  have h2 : RAStep w1 .userLoadCqTail w2 := .userLoadCqTail
  refine ⟨.step (.step (.refl w0) h1) h2, ?_, rfl, rfl, rfl, rfl⟩
  exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

/--
  **Executable `tryPushSqe` Refinement Theorem (Strict Argument-Checked):**
  Running the actual executable `RingState.tryPushSqe` from any well-formed synchronized,
  unfaulted state `(st, s)` with a fresh token produces a valid `RAReach s.world s'.world`
  trace, verifies the passed SQE slot index (`s'.faulted = false`), preserves
  `fencedSincePublish` and `flagsLoadedUnfenced`, and preserves `RingSync`.
-/
theorem exec_tryPushSqe_refines {sqG cqG : RingGeometry}
    {st : RingState} {s : RAExecState sqG cqG} {sqe : RawSqe}
    (hInv : RAInv s.world) (hSync : RingSync st s.world)
    (hNoFault : s.faulted = false) (hFresh : sqe.userData ∉ s.world.submitted) :
    let (res, s') := (st.tryPushSqe (m := RAExecM sqG cqG) sqe).run s
    RAReach s.world s'.world ∧
    s'.faulted = false ∧
    s'.fencedSincePublish = s.fencedSincePublish ∧
    s'.flagsLoadedUnfenced = s.flagsLoadedUnfenced ∧
    match res with
    | none     => RingSync { st with sqHead := UInt32.ofNat s.world.sqHead } s'.world ∧
                  s'.world.userSqTail = s'.world.sqHead + sqG.cap ∧
                  s'.world.submitted = s.world.submitted
    | some st' => RingSync st' s'.world ∧
                  s'.world.userSqTail = s.world.userSqTail + 1 ∧
                  s'.world.submitted = sqe.userData :: s.world.submitted := by
  let w := s.world
  have hFreeEq := hSync.cachedSqFree_eq hInv
  have hBd : w.userSqTail ≤ w.userCachedSqHead + sqG.cap := hInv.sqBounded
  by_cases hZero : (st.cachedSqFree == 0) = true
  · let w1 : RAWorld sqG cqG := {
      w with
      userCachedSqHead := w.sqHead
      userSqView       := w.userSqView.merge w.sqHeadReleaseView
    }
    let s1 : RAExecState sqG cqG := { s with world := w1 }
    let st1 : RingState := { st with sqHead := UInt32.ofNat w.sqHead }
    have hStep1 : RAStep w .userLoadSqHead w1 := .userLoadSqHead
    have hInv1 : RAInv w1 := hStep1.preserves_inv hInv
    have hSync1 : RingSync st1 w1 :=
      ⟨hSync.sqGeometryEq, hSync.cqGeometryEq, rfl, hSync.sqTailEq, hSync.sqPublishedTailEq, hSync.cqHeadEq, hSync.cqTailEq⟩
    have hFree1 := hSync1.cachedSqFree_eq hInv1
    by_cases hZero1 : (st1.cachedSqFree == 0) = true
    · have hFull : w1.userSqTail = w1.sqHead + sqG.cap := by
        have hEq0 : st1.cachedSqFree = 0 := beq_iff_eq.mp hZero1
        have hB1 := hInv1.sqBounded
        have hLe1 : w1.sqHead ≤ w1.userSqTail := by
          have := hInv1.sqHeadLeKernel; have := hInv1.sqKernelLePub
          have := hInv1.sqPublishedLeUser; omega
        dsimp [w1] at hFree1 hB1 hLe1 ⊢
        omega
      have hRun : (st.tryPushSqe (m := RAExecM sqG cqG) sqe).run s = (none, s1) := by
        unfold RingState.tryPushSqe
        simp only [bind, StateT.bind, pure, StateT.pure, StateT.run,
                   RingMem.loadSqHeadAcquire, modify, modifyGet, MonadStateOf.modifyGet,
                   StateT.modifyGet, get, getThe, MonadStateOf.get, StateT.get,
                   hZero, ↓reduceIte]
        dsimp only [st1, w] at hZero1
        simp only [hZero1, ↓reduceIte]
        rfl
      rw [hRun]
      exact ⟨.step (.refl w) hStep1, hNoFault, rfl, rfl, hSync1, hFull, rfl⟩
    · have hSpace1 : w1.userSqTail < w1.userCachedSqHead + sqG.cap := by
        have hNe0 : st1.cachedSqFree ≠ 0 := by intro hE; apply hZero1; simp [hE]
        have := hInv1.sqBounded
        omega
      let slot1 := sqG.slot (UInt32.ofNat w1.userSqTail)
      let w2 : RAWorld sqG cqG := {
        w1 with
        sqMem      := w1.writeSqMem slot1 sqe
        userSqView := w1.userSqView.update slot1 ((w1.sqMem slot1).latestTimestamp + 1)
        userSqTail := w1.userSqTail + 1
        submitted  := sqe.userData :: w1.submitted
      }
      let s2 : RAExecState sqG cqG := { s1 with world := w2 }
      have hStep2 : RAStep w1 (.userWriteSqe sqe) w2 := .userWriteSqe hSpace1 hFresh
      have hSync2 : RingSync { st1 with sqTail := st1.sqTail + 1 } w2 := {
        sqGeometryEq := hSync1.sqGeometryEq
        cqGeometryEq := hSync1.cqGeometryEq
        sqHeadEq := hSync1.sqHeadEq
        sqTailEq := by dsimp [w2, st1, w1, w]; rw [hSync.sqTailEq, uint32_ofNat_add_one]
        sqPublishedTailEq  := hSync1.sqPublishedTailEq
        cqHeadEq := hSync1.cqHeadEq
        cqTailEq := hSync1.cqTailEq
      }
      have hRun : (st.tryPushSqe (m := RAExecM sqG cqG) sqe).run s =
                  (some { st1 with sqTail := st1.sqTail + 1 }, s2) := by
        unfold RingState.tryPushSqe
        simp only [bind, StateT.bind, pure, StateT.pure, StateT.run,
                   RingMem.loadSqHeadAcquire, modify, modifyGet, MonadStateOf.modifyGet,
                   StateT.modifyGet, get, getThe, MonadStateOf.get, StateT.get,
                   hZero, ↓reduceIte]
        dsimp only [st1, w] at hZero1
        simp only [hZero1, Bool.false_eq_true, ↓reduceIte]
        change (let x := (RingMem.writeSqe (m := RAExecM sqG cqG) st1.sqTail sqe) s1
                (some { st1 with sqTail := st1.sqTail + 1 }, x.2)) = _
        rw [raExec_writeSqe_eq s1 sqe hSync1.sqTailEq]
      rw [hRun]
      exact ⟨.step (.step (.refl w) hStep1) hStep2, hNoFault, rfl, rfl, hSync2, rfl, rfl⟩
  · have hSpace : w.userSqTail < w.userCachedSqHead + sqG.cap := by
      have hNe0 : st.cachedSqFree ≠ 0 := by intro hE; apply hZero; simp [hE]
      dsimp only [w] at hFreeEq hBd ⊢
      omega
    let slot := sqG.slot (UInt32.ofNat w.userSqTail)
    let w1 : RAWorld sqG cqG := {
      w with
      sqMem      := w.writeSqMem slot sqe
      userSqView := w.userSqView.update slot ((w.sqMem slot).latestTimestamp + 1)
      userSqTail := w.userSqTail + 1
      submitted  := sqe.userData :: w.submitted
    }
    let s1 : RAExecState sqG cqG := { s with world := w1 }
    have hStep : RAStep w (.userWriteSqe sqe) w1 := .userWriteSqe hSpace hFresh
    have hSync1 : RingSync { st with sqTail := st.sqTail + 1 } w1 := {
      sqGeometryEq := hSync.sqGeometryEq
      cqGeometryEq := hSync.cqGeometryEq
      sqHeadEq := hSync.sqHeadEq
      sqTailEq := by dsimp [w1, w]; rw [hSync.sqTailEq, uint32_ofNat_add_one]
      sqPublishedTailEq  := hSync.sqPublishedTailEq
      cqHeadEq := hSync.cqHeadEq
      cqTailEq := hSync.cqTailEq
    }
    have hRun : (st.tryPushSqe (m := RAExecM sqG cqG) sqe).run s =
                (some { st with sqTail := st.sqTail + 1 }, s1) := by
      unfold RingState.tryPushSqe
      simp only [bind, StateT.bind, pure, StateT.pure, StateT.run, hZero, Bool.false_eq_true, ↓reduceIte]
      change (let x := (RingMem.writeSqe (m := RAExecM sqG cqG) st.sqTail sqe) s
              (some { st with sqTail := st.sqTail + 1 }, x.2)) = _
      rw [raExec_writeSqe_eq s sqe hSync.sqTailEq]
    rw [hRun]
    exact ⟨.step (.refl w) hStep, hNoFault, rfl, rfl, hSync1, rfl, rfl⟩

/--
  **Executable `tryPopCqe` Refinement Theorem (Strict Argument-Checked):**
  Running the actual executable `RingState.tryPopCqe` from any well-formed, causally bounded,
  synchronized, unfaulted state `(st, s)` verifies both the `readCqe` slot index and the
  `storeCqHeadRelease` head cursor (`s'.faulted = false`), produces a valid `RAReach` trace,
  and preserves `RingSync`, `fencedSincePublish`, and `submitted`.
-/
theorem exec_tryPopCqe_refines {sqG cqG : RingGeometry}
    {st : RingState} {s : RAExecState sqG cqG}
    (hInv : RAInv s.world) (hB : RAViewBounded s.world)
    (hSync : RingSync st s.world) (hNoFault : s.faulted = false) :
    let (res, s') := (st.tryPopCqe (m := RAExecM sqG cqG)).run s
    RAReach s.world s'.world ∧
    s'.faulted = false ∧
    s'.fencedSincePublish = s.fencedSincePublish ∧
    s'.flagsLoadedUnfenced = s.flagsLoadedUnfenced ∧
    s'.world.submitted = s.world.submitted ∧
    match res with
    | none            => RingSync { st with cqTail := UInt32.ofNat s.world.cqTail } s'.world ∧
                         s'.world.cqHead = s'.world.cqTail ∧
                         s'.world.cqHead = s.world.cqHead ∧
                         s'.world.cqTail = s.world.cqTail
    | some (cqe, st') => RingSync st' s'.world ∧
                         cqe = (s.world.cqMem (cqG.slot (UInt32.ofNat s.world.cqHead))).latestValue ∧
                         s'.world.cqHead = s.world.cqHead + 1 ∧
                         s'.world.reaped = cqe :: s.world.reaped := by
  let w := s.world
  have hReadyEq := hSync.cachedCqReady_eq hInv
  by_cases hZero : (st.cachedCqReady == 0) = true
  · let w1 : RAWorld sqG cqG := {
      w with
      userCachedCqTail := w.cqTail
      userCqView       := w.userCqView.merge w.cqTailReleaseView
    }
    let s1 : RAExecState sqG cqG := { s with world := w1 }
    let st1 : RingState := { st with cqTail := UInt32.ofNat w.cqTail }
    have hStep1 : RAStep w .userLoadCqTail w1 := .userLoadCqTail
    have hInv1 : RAInv w1 := hStep1.preserves_inv hInv
    have hB1 : RAViewBounded w1 := hStep1.preserves_viewBounded hB
    have hSync1 : RingSync st1 w1 :=
      ⟨hSync.sqGeometryEq, hSync.cqGeometryEq, hSync.sqHeadEq, hSync.sqTailEq, hSync.sqPublishedTailEq, hSync.cqHeadEq, rfl⟩
    have hReady1 := hSync1.cachedCqReady_eq hInv1
    by_cases hZero1 : (st1.cachedCqReady == 0) = true
    · have hEmpty : w1.cqHead = w1.cqTail := by
        have hEq0 : st1.cachedCqReady = 0 := beq_iff_eq.mp hZero1
        have hLe1 : w1.cqHead ≤ w1.cqTail := by
          have := hInv1.cqHeadLeUser; have := hInv1.cqUserLeTail; omega
        dsimp [w1] at hReady1 hLe1 ⊢
        omega
      have hRun : (st.tryPopCqe (m := RAExecM sqG cqG)).run s = (none, s1) := by
        unfold RingState.tryPopCqe
        simp only [bind, StateT.bind, pure, StateT.pure, StateT.run,
                   RingMem.loadCqTailAcquire, modify, modifyGet, MonadStateOf.modifyGet,
                   StateT.modifyGet, get, getThe, MonadStateOf.get, StateT.get,
                   hZero, ↓reduceIte]
        dsimp only [st1, w] at hZero1
        simp only [hZero1, ↓reduceIte]
        rfl
      rw [hRun]
      exact ⟨.step (.refl w) hStep1, hNoFault, rfl, rfl, rfl, hSync1, hEmpty, rfl, rfl⟩
    · have hAvail1 : w1.cqHead < w1.userCachedCqTail := by
        have hNe0 : st1.cachedCqReady ≠ 0 := by intro hE; apply hZero1; simp [hE]
        omega
      let slot := cqG.slot (UInt32.ofNat w1.cqHead)
      let cqe := (w1.cqMem slot).latestValue
      have hCanRead : (w1.cqMem slot).CanRead (w1.userCqView slot) cqe :=
        ⟨(w1.cqMem slot).latestTimestamp, List.mem_cons_self, hB1.userCqLe slot⟩
      let w2 : RAWorld sqG cqG := {
        w1 with
        cqHead            := w1.cqHead + 1
        cqHeadReleaseView := w1.userCqView
        reaped            := cqe :: w1.reaped
      }
      let s2 : RAExecState sqG cqG := { s1 with world := w2 }
      have hStep2 : RAStep w1 (.userReapCqe cqe) w2 := .userReapCqe hAvail1 hCanRead
      have hNextHeadEq : st1.cqHead + 1 = UInt32.ofNat (w1.cqHead + 1) := by
        dsimp only [st1, w1, w]; rw [hSync.cqHeadEq, uint32_ofNat_add_one]
      have hSync2 : RingSync { st1 with cqHead := st1.cqHead + 1 } w2 := {
        sqGeometryEq := hSync1.sqGeometryEq
        cqGeometryEq := hSync1.cqGeometryEq
        sqHeadEq := hSync1.sqHeadEq
        sqTailEq := hSync1.sqTailEq
        sqPublishedTailEq  := hSync1.sqPublishedTailEq
        cqHeadEq := hNextHeadEq
        cqTailEq := hSync1.cqTailEq
      }
      have hRun : (st.tryPopCqe (m := RAExecM sqG cqG)).run s =
                  (some ((w1.cqMem (cqG.slot st1.cqHead)).latestValue, { st1 with cqHead := st1.cqHead + 1 }), s2) := by
        unfold RingState.tryPopCqe
        simp only [bind, StateT.bind, pure, StateT.pure, StateT.run,
                   RingMem.loadCqTailAcquire,
                   modify, modifyGet, MonadStateOf.modifyGet, StateT.modifyGet,
                   get, getThe, MonadStateOf.get, StateT.get,
                   hZero, ↓reduceIte]
        dsimp only [st1, w] at hZero1
        simp only [hZero1, Bool.false_eq_true, ↓reduceIte]
        change (let r := (RingMem.readCqe (m := RAExecM sqG cqG) st1.cqHead) s1
                let u := (RingMem.storeCqHeadRelease (m := RAExecM sqG cqG) (st1.cqHead + 1)) r.2
                (some (r.1, { st1 with cqHead := st1.cqHead + 1 }), u.2)) = _
        rw [raExec_readCqe_eq s1 hSync1.cqHeadEq]
        dsimp only
        rw [raExec_storeCqHead_eq s1 hNextHeadEq]
      rw [hRun]
      refine ⟨.step (.step (.refl w) hStep1) hStep2, hNoFault, rfl, rfl, rfl, hSync2, ?_, rfl, ?_⟩
      · dsimp only [st1, w1, w]; rw [hSync.cqHeadEq]
      · dsimp only [s2, st1, w2, w1, w]; rw [hSync.cqHeadEq]
  · have hAvail : w.cqHead < w.userCachedCqTail := by
      have hNe0 : st.cachedCqReady ≠ 0 := by intro hE; apply hZero; simp [hE]
      dsimp only [w] at hReadyEq ⊢
      omega
    let slot := cqG.slot (UInt32.ofNat w.cqHead)
    let cqe := (w.cqMem slot).latestValue
    have hCanRead : (w.cqMem slot).CanRead (w.userCqView slot) cqe :=
      ⟨(w.cqMem slot).latestTimestamp, List.mem_cons_self, hB.userCqLe slot⟩
    let w1 : RAWorld sqG cqG := {
      w with
      cqHead            := w.cqHead + 1
      cqHeadReleaseView := w.userCqView
      reaped            := cqe :: w.reaped
    }
    let s1 : RAExecState sqG cqG := { s with world := w1 }
    have hStep : RAStep w (.userReapCqe cqe) w1 := .userReapCqe hAvail hCanRead
    have hNextHeadEq : st.cqHead + 1 = UInt32.ofNat (w.cqHead + 1) := by
      dsimp only [w]; rw [hSync.cqHeadEq, uint32_ofNat_add_one]
    have hSync1 : RingSync { st with cqHead := st.cqHead + 1 } w1 := {
      sqGeometryEq := hSync.sqGeometryEq
      cqGeometryEq := hSync.cqGeometryEq
      sqHeadEq := hSync.sqHeadEq
      sqTailEq := hSync.sqTailEq
      sqPublishedTailEq  := hSync.sqPublishedTailEq
      cqHeadEq := hNextHeadEq
      cqTailEq := hSync.cqTailEq
    }
    have hRun : (st.tryPopCqe (m := RAExecM sqG cqG)).run s =
                (some ((w.cqMem (cqG.slot st.cqHead)).latestValue, { st with cqHead := st.cqHead + 1 }), s1) := by
      unfold RingState.tryPopCqe
      simp only [bind, StateT.bind, pure, StateT.pure, StateT.run, hZero, Bool.false_eq_true, ↓reduceIte]
      change (let r := (RingMem.readCqe (m := RAExecM sqG cqG) st.cqHead) s
              let u := (RingMem.storeCqHeadRelease (m := RAExecM sqG cqG) (st.cqHead + 1)) r.2
              (some (r.1, { st with cqHead := st.cqHead + 1 }), u.2)) = _
      rw [raExec_readCqe_eq s hSync.cqHeadEq]
      dsimp only
      rw [raExec_storeCqHead_eq s hNextHeadEq]
    rw [hRun]
    refine ⟨.step (.refl w) hStep, hNoFault, rfl, rfl, rfl, hSync1, ?_, rfl, ?_⟩
    · rw [hSync.cqHeadEq]
    · dsimp only [s1, w1, w]; rw [hSync.cqHeadEq]

/--
  **Executable `submitAndWait` Refinement Theorem (Strict Argument & `SQPOLL` Fence Checked):**
  Running the actual executable `RingState.submitAndWait` (standard or `SQPOLL` mode)
  from any well-formed synchronized, unfaulted state `(st, s)`:
    1. Verifies the `sq_tail` argument passed to `storeSqTailRelease` (`s'.faulted = false`);
    2. Produces a valid `RAReach s.world s'.world` trace preserving `RingSync` and `submitted`;
    3. Publishes all locally prepared SQEs (`s'.world.sqPublishedTail = s'.world.userSqTail`);
    4. In `SQPOLL` mode (`sqpoll = true`, starting from `s.fencedSincePublish = true`), proves
       `s'.fencedSincePublish = true` (guaranteeing `fullFence` / `smp_mb` executed between
       `storeSqTailRelease` and `loadSqFlagsAcquire`, discharging T11a on executable code!).
-/
theorem exec_submitAndWait_refines {sqG cqG : RingGeometry}
    {st : RingState} {s : RAExecState sqG cqG} (minComplete : UInt32) (sqpoll : Bool)
    (hInv : RAInv s.world) (hSync : RingSync st s.world)
    (hNoFault : s.faulted = false)
    (hFenced : sqpoll = true → s.fencedSincePublish = true)
    (hNoUnfenced : sqpoll = true → s.flagsLoadedUnfenced = false) :
    let (res, s') := (st.submitAndWait (m := RAExecM sqG cqG) minComplete sqpoll).run s
    RAReach s.world s'.world ∧
    s'.faulted = false ∧
    (sqpoll = true → s'.fencedSincePublish = true) ∧
    (sqpoll = true → s'.flagsLoadedUnfenced = false) ∧
    s'.world.submitted = s.world.submitted ∧
    ∃ n st', res = .ok (n, st') ∧ RingSync st' s'.world ∧
      s'.world.sqPublishedTail = s'.world.userSqTail := by
  let w := s.world
  have hPubLe : w.sqPublishedTail ≤ w.userSqTail := hInv.sqPublishedLeUser
  have hPubBd : w.userSqTail - w.sqPublishedTail ≤ sqG.cap := by
    have := hInv.sqCachedLeHead; have := hInv.sqHeadLeKernel
    have := hInv.sqKernelLePub; have := hInv.sqBounded
    dsimp only [w] at *; omega
  have hPend : st.pendingSubmit.toNat = w.userSqTail - w.sqPublishedTail := by
    unfold RingState.pendingSubmit
    rw [hSync.sqTailEq, hSync.sqPublishedTailEq]
    exact liveCount_ofNat_eq sqG hPubLe hPubBd
  -- Phase 1: publish sqPublishedTail if pendingSubmit > 0 (+ fullFence if sqpoll), then loadSqFlagsAcquire
  let w1 : RAWorld sqG cqG :=
    if st.pendingSubmit > 0 then
      { w with sqPublishedTail := w.userSqTail, sqTailReleaseView := w.userSqView }
    else w
  let f1 : Bool :=
    if st.pendingSubmit > 0 then (if sqpoll then true else false) else s.fencedSincePublish
  let u1 : Bool := s.flagsLoadedUnfenced || !f1
  let s1 : RAExecState sqG cqG :=
    { s with world := w1, fencedSincePublish := f1, flagsLoadedUnfenced := u1 }
  let st1 : RingState :=
    if st.pendingSubmit > 0 then { st with sqPublishedTail := st.sqTail } else st
  have hReach1 : RAReach w w1 := by
    by_cases hP : st.pendingSubmit > 0
    · have hLt : w.sqPublishedTail < w.userSqTail := by
        have hPos : 0 < st.pendingSubmit.toNat := hP
        omega
      simp only [w1, hP, ↓reduceIte]
      exact .step (.refl w) (.userPublishSqTail hLt)
    · simp only [w1, hP, ↓reduceIte]
      exact .refl w
  have hPubEq1 : w1.sqPublishedTail = w1.userSqTail := by
    by_cases hP : st.pendingSubmit > 0
    · simp [w1, hP]
    · have hZero : st.pendingSubmit.toNat = 0 := by
        have : ¬ (0 < st.pendingSubmit.toNat) := hP
        omega
      simp only [w1, hP, ↓reduceIte]
      omega
  have hFenced1 : sqpoll = true → f1 = true := by
    intro hSq
    by_cases hP : st.pendingSubmit > 0
    · simp [f1, hP, hSq]
    · simp [f1, hP, hFenced hSq]
  have hUnfenced1 : sqpoll = true → u1 = false := by
    intro hSq
    simp [u1, hNoUnfenced hSq, hFenced1 hSq]
  have hSubEq1 : w1.submitted = w.submitted := by
    by_cases hP : st.pendingSubmit > 0 <;> simp [w1, hP]
  have hSync1 : RingSync st1 w1 := by
    by_cases hP : st.pendingSubmit > 0
    · simp only [st1, w1, hP, ↓reduceIte]
      exact ⟨hSync.sqGeometryEq, hSync.cqGeometryEq, hSync.sqHeadEq, hSync.sqTailEq,
             hSync.sqTailEq, hSync.cqHeadEq, hSync.cqTailEq⟩
    · simp only [st1, w1, hP, ↓reduceIte]
      exact hSync
  -- Phase 2: either enter (loads sqHead + cqTail) or no-enter (loads cqTail)
  let sqFlags : UInt32 := if w1.overflow.isEmpty then 0 else SqFlags.cqOverflow
  let cqOverflow : Bool := (sqFlags &&& SqFlags.cqOverflow) != 0
  let needWakeup : Bool := sqpoll && ((sqFlags &&& SqFlags.needWakeup) != 0)
  let needEnter : Bool :=
    if sqpoll then needWakeup || minComplete > 0 || cqOverflow
    else st.pendingSubmit > 0 || minComplete > 0 || cqOverflow
  cases hEnter : needEnter with
  | true =>
    let w2 : RAWorld sqG cqG := {
      w1 with
      userCachedSqHead := w1.sqHead
      userSqView       := w1.userSqView.merge w1.sqHeadReleaseView
    }
    let w3 : RAWorld sqG cqG := {
      w2 with
      userCachedCqTail := w2.cqTail
      userCqView       := w2.userCqView.merge w2.cqTailReleaseView
    }
    let s3 : RAExecState sqG cqG := { s1 with world := w3 }
    let st3 : RingState := { st1 with sqHead := UInt32.ofNat w1.sqHead, cqTail := UInt32.ofNat w2.cqTail }
    have hReach3 : RAReach w w3 :=
      .step (.step hReach1 .userLoadSqHead) .userLoadCqTail
    have hSync3 : RingSync st3 w3 :=
      ⟨hSync1.sqGeometryEq, hSync1.cqGeometryEq, rfl, hSync1.sqTailEq, hSync1.sqPublishedTailEq, hSync1.cqHeadEq, rfl⟩
    have hRun : (st.submitAndWait (m := RAExecM sqG cqG) minComplete sqpoll).run s = (.ok (0, st3), s3) := by
      unfold RingState.submitAndWait
      by_cases hP : st.pendingSubmit > 0
      · have hPub : (RingMem.storeSqTailRelease (m := RAExecM sqG cqG) st.sqTail) s =
            ((), { s with world := w1, fencedSincePublish := false }) := by
          simpa [w1, hP, w] using raExec_storeSqTail_eq s hSync.sqTailEq
        cases sqpoll
        · simp only [hP, ↓reduceIte, Bool.false_eq_true, bind, StateT.bind, StateT.run]
          rw [hPub]
          dsimp only [RingMem.loadSqFlagsAcquire, RingMem.loadSqHeadAcquire,
                      RingMem.loadCqTailAcquire, RingMem.enter, bind, StateT.bind,
                      pure, StateT.pure, modify, modifyGet, MonadStateOf.modifyGet,
                      StateT.modifyGet, get, getThe, MonadStateOf.get, StateT.get]
          simp only [decide_true, Bool.true_or, Bool.not_true, Bool.false_eq_true, ↓reduceIte, ite_self]
          simp only [s3, s1, f1, u1, st3, st1, w3, w2, w1, w, hP, ↓reduceIte, Bool.false_eq_true]; rfl
        · simp only [hP, ↓reduceIte, bind, StateT.bind, StateT.run]
          rw [hPub]
          dsimp only [RingMem.fullFence, RingMem.loadSqFlagsAcquire,
                      RingMem.loadSqHeadAcquire, RingMem.loadCqTailAcquire, RingMem.enter,
                      bind, StateT.bind, pure, StateT.pure, modify, modifyGet,
                      MonadStateOf.modifyGet, StateT.modifyGet, get, getThe, MonadStateOf.get, StateT.get]
          dsimp only [needEnter, cqOverflow, needWakeup, sqFlags] at hEnter
          simp only [↓reduceIte] at hEnter
          rw [hEnter]
          simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte, ite_self]
          simp only [s3, s1, f1, u1, st3, st1, w3, w2, w1, w, hP, ↓reduceIte]; rfl
      · simp only [hP, ↓reduceIte, bind, StateT.bind, pure, StateT.pure, StateT.run,
                   RingMem.loadSqFlagsAcquire,
                   RingMem.loadSqHeadAcquire, RingMem.loadCqTailAcquire, RingMem.enter,
                   modify, modifyGet, MonadStateOf.modifyGet, StateT.modifyGet,
                   get, getThe, MonadStateOf.get, StateT.get]
        dsimp only [needEnter, cqOverflow, needWakeup, sqFlags, w1, w] at hEnter
        simp only [hP, ↓reduceIte] at hEnter
        simp only [hEnter, Bool.not_true, Bool.false_eq_true, ↓reduceIte, ite_self]
        simp only [s3, s1, f1, u1, st3, st1, w3, w2, w1, w, hP, ↓reduceIte]
        rfl
    rw [hRun]
    exact ⟨hReach3, hNoFault, hFenced1, hUnfenced1, hSubEq1, 0, st3, rfl, hSync3, hPubEq1⟩
  | false =>
    let w2 : RAWorld sqG cqG := {
      w1 with
      userCachedCqTail := w1.cqTail
      userCqView       := w1.userCqView.merge w1.cqTailReleaseView
    }
    let s2 : RAExecState sqG cqG := { s1 with world := w2 }
    let st2 : RingState := { st1 with cqTail := UInt32.ofNat w1.cqTail }
    have hReach2 : RAReach w w2 := .step hReach1 .userLoadCqTail
    have hSync2 : RingSync st2 w2 :=
      ⟨hSync1.sqGeometryEq, hSync1.cqGeometryEq, hSync1.sqHeadEq, hSync1.sqTailEq, hSync1.sqPublishedTailEq, hSync1.cqHeadEq, rfl⟩
    have hRun : (st.submitAndWait (m := RAExecM sqG cqG) minComplete sqpoll).run s = (.ok (0, st2), s2) := by
      unfold RingState.submitAndWait
      by_cases hP : st.pendingSubmit > 0
      · have hPub : (RingMem.storeSqTailRelease (m := RAExecM sqG cqG) st.sqTail) s =
            ((), { s with world := w1, fencedSincePublish := false }) := by
          simpa [w1, hP, w] using raExec_storeSqTail_eq s hSync.sqTailEq
        cases sqpoll
        · exfalso
          dsimp only [needEnter] at hEnter
          simp [hP] at hEnter
        · simp only [hP, ↓reduceIte, bind, StateT.bind, StateT.run]
          rw [hPub]
          dsimp only [RingMem.fullFence, RingMem.loadSqFlagsAcquire,
                      RingMem.loadCqTailAcquire,
                      bind, StateT.bind, pure, StateT.pure, modify, modifyGet,
                      MonadStateOf.modifyGet, StateT.modifyGet, get, getThe, MonadStateOf.get, StateT.get]
          dsimp only [needEnter, cqOverflow, needWakeup, sqFlags] at hEnter
          simp only [↓reduceIte] at hEnter
          rw [hEnter]
          simp only [Bool.not_false, ↓reduceIte]
          simp only [s2, s1, f1, u1, st2, st1, w2, w1, w, hP, ↓reduceIte]; rfl
      · simp only [hP, ↓reduceIte, bind, StateT.bind, pure, StateT.pure, StateT.run,
                   RingMem.loadSqFlagsAcquire,
                   RingMem.loadCqTailAcquire,
                   modify, modifyGet, MonadStateOf.modifyGet, StateT.modifyGet,
                   get, getThe, MonadStateOf.get, StateT.get]
        dsimp only [needEnter, cqOverflow, needWakeup, sqFlags, w1, w] at hEnter
        simp only [hP, ↓reduceIte] at hEnter
        simp only [hEnter, Bool.not_false, ↓reduceIte]
        simp only [s2, s1, f1, u1, st2, st1, w2, w1, w, hP, ↓reduceIte]
        rfl
    rw [hRun]
    exact ⟨hReach2, hNoFault, hFenced1, hUnfenced1, hSubEq1, 0, st2, rfl, hSync2, hPubEq1⟩

/-- Helper: `RingState.submitAndWait` in `RAExecM` never alters kernel-owned cursors or queues. -/
theorem exec_submitAndWait_preserves_queues {sqG cqG : RingGeometry}
    {st : RingState} {s : RAExecState sqG cqG} (minComplete : UInt32) (sqpoll : Bool)
    (hSync : RingSync st s.world) :
    let s' := ((st.submitAndWait (m := RAExecM sqG cqG) minComplete sqpoll).run s).2
    s'.world.sqHead = s.world.sqHead ∧
    s'.world.userSqTail = s.world.userSqTail ∧
    s'.world.cqHead = s.world.cqHead ∧
    s'.world.cqTail = s.world.cqTail ∧
    s'.world.inKernel = s.world.inKernel ∧
    s'.world.overflow = s.world.overflow ∧
    s'.world.reaped = s.world.reaped := by
  dsimp only
  unfold RingState.submitAndWait
  by_cases hP : st.pendingSubmit > 0
  · have hPub := raExec_storeSqTail_eq s hSync.sqTailEq
    cases sqpoll
    · simp only [hP, ↓reduceIte, Bool.false_eq_true, bind, StateT.bind, StateT.run]
      rw [hPub]
      dsimp only [RingMem.loadSqFlagsAcquire, RingMem.loadSqHeadAcquire,
                  RingMem.loadCqTailAcquire, RingMem.enter, bind, StateT.bind,
                  pure, StateT.pure, modify, modifyGet, MonadStateOf.modifyGet,
                  StateT.modifyGet, get, getThe, MonadStateOf.get, StateT.get]
      simp only [decide_true, Bool.true_or, Bool.not_true, Bool.false_eq_true, ↓reduceIte, ite_self]
      exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
    · simp only [hP, ↓reduceIte, bind, StateT.bind, StateT.run]
      rw [hPub]
      dsimp only [RingMem.fullFence, RingMem.loadSqFlagsAcquire,
                  RingMem.loadSqHeadAcquire, RingMem.loadCqTailAcquire, RingMem.enter,
                  bind, StateT.bind, pure, StateT.pure, modify, modifyGet,
                  MonadStateOf.modifyGet, StateT.modifyGet, get, getThe, MonadStateOf.get, StateT.get]
      split <;> split <;> (try split) <;> (try split) <;> exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  · simp only [hP, ↓reduceIte, bind, StateT.bind, StateT.run]
    dsimp only [RingMem.loadSqFlagsAcquire, RingMem.loadSqHeadAcquire,
                RingMem.loadCqTailAcquire, RingMem.enter, bind, StateT.bind,
                pure, StateT.pure, modify, modifyGet, MonadStateOf.modifyGet,
                StateT.modifyGet, get, getThe, MonadStateOf.get, StateT.get]
    split <;> split <;> (try split) <;> (try split) <;> exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

/--
  **End-to-End Executable Soundness Corollary:**
  Starting from any reachable synchronized, unfaulted state `(st, s)`, executing
  `RingState.tryPushSqe` (with a fresh token) yields a state `s'` that remains unfaulted,
  reachable in `RAReach (RAWorld.init sqG cqG)`, and satisfies **T1–T4**.
-/
theorem exec_tryPushSqe_preserves_exact_once {sqG cqG : RingGeometry}
    {st : RingState} {s : RAExecState sqG cqG} {sqe : RawSqe}
    (hReach : RAReach (RAWorld.init sqG cqG) s.world)
    (hSync : RingSync st s.world) (hNoFault : s.faulted = false)
    (hFresh : sqe.userData ∉ s.world.submitted) :
    let (_, s') := (st.tryPushSqe (m := RAExecM sqG cqG) sqe).run s
    s'.faulted = false ∧
    s'.world.submitted.Nodup ∧
    AbstractState.SameMultiset s'.world.allTrackedTokens s'.world.submitted ∧
    (s'.world.reaped.map (·.userData)).Nodup := by
  have hRef := exec_tryPushSqe_refines hReach.inv hSync hNoFault hFresh
  have hReach' : RAReach (RAWorld.init sqG cqG) ((st.tryPushSqe (m := RAExecM sqG cqG) sqe).run s).2.world :=
    hReach.trans hRef.1
  have hT4 := T4_no_lost_or_duplicated_submissions hReach'
  exact ⟨hRef.2.1, hT4.1, hT4.2.1, hT4.2.2.1⟩

/-! ### Coupled `CoreEngine` Refinement (`RingState` + `InFlightTable`) -/

/-- Every `CoreOp.toRawSqe` faithfully embeds `userData` without altering it. -/
theorem coreOp_toRawSqe_userData (op : CoreOp) (tok : UInt64) (flags : UInt8) :
    (op.toRawSqe tok flags).userData = tok := by
  cases op <;> rfl

/--
  **Coupled `CoreEngine.submitOp` Refinement Theorem (Zero Ad-Hoc Freshness Premise!):**
  Whenever `eng.submitOp op payload bufferSlot sqeFlags` succeeds in `RAExecM` returning
  `.ok (tok, eng')` under `TableInv eng.table` and `TableFreshBound eng.table s.world.submitted`,
  freshness `tok ∉ s.world.submitted` is **proved automatically** (not assumed!), and:
    1. produces a valid `RAReach s.world s'.world` trace with `s'.faulted = false` and `RingSync eng'.ring s'.world`;
    2. advances `s'.world.userSqTail = s.world.userSqTail + 1` and `eng'.table.inFlight = eng.table.inFlight + 1`;
    3. preserves `TableInv eng'.table`, `TableFreshBound eng'.table s'.world.submitted`, and `fencedSincePublish`;
    4. guarantees `eng'.table.peek tok = .ok { op, bufferSlot, payload }`.
-/
theorem exec_coreEngine_submitOp_refines {α : Type} {sqG cqG : RingGeometry}
    {eng eng' : CoreEngine α} {s s' : RAExecState sqG cqG}
    {op : CoreOp} {payload : α} {bufferSlot : Option SlotId} {sqeFlags : UInt8} {tok : UInt64}
    (hInv : RAInv s.world) (hSync : RingSync eng.ring s.world)
    (hNoFault : s.faulted = false)
    (hTInv : TableInv eng.table) (hTFresh : TableFreshBound eng.table s.world.submitted)
    (hRun : (eng.submitOp (m := RAExecM sqG cqG) op payload bufferSlot sqeFlags).run s =
            (.ok (tok, eng'), s')) :
    RAReach s.world s'.world ∧
    s'.faulted = false ∧
    s'.fencedSincePublish = s.fencedSincePublish ∧
    s'.flagsLoadedUnfenced = s.flagsLoadedUnfenced ∧
    RingSync eng'.ring s'.world ∧
    s'.world.userSqTail = s.world.userSqTail + 1 ∧
    eng'.table.inFlight = eng.table.inFlight + 1 ∧
    TableInv eng'.table ∧
    TableFreshBound eng'.table s'.world.submitted ∧
    eng'.table.peek tok = .ok { op := op, bufferSlot := bufferSlot, payload := payload } := by
  unfold CoreEngine.submitOp at hRun
  by_cases hCap : eng.table.inFlight ≥ eng.ring.cqGeometry.cap
  · simp only [hCap, ↓reduceIte, pure, StateT.pure, StateT.run] at hRun
    cases hRun
  · simp only [hCap, ↓reduceIte] at hRun
    cases hIns : eng.table.insert { op := op, bufferSlot := bufferSlot, payload := payload } with
    | none =>
      simp only [hIns, pure, StateT.pure, StateT.run] at hRun
      cases hRun
    | some p =>
      rcases p with ⟨tok0, table'⟩
      simp only [hIns, bind, StateT.bind, StateT.run] at hRun
      cases hPush : (eng.ring.tryPushSqe (m := RAExecM sqG cqG) (op.toRawSqe tok0 sqeFlags)) s with
      | mk pushRes s1 =>
        rw [hPush] at hRun
        cases pushRes with
        | none =>
          simp only [pure, StateT.pure] at hRun
          cases hRun
        | some ring' =>
          simp only [pure, StateT.pure] at hRun
          cases hRun
          obtain ⟨hTokFresh, hTInv', hTFresh'⟩ := hTInv.insert_fresh hTFresh hIns
          have hFreshSqe : (op.toRawSqe tok sqeFlags).userData ∉ s.world.submitted := by
            simpa [coreOp_toRawSqe_userData] using hTokFresh
          have hRef := exec_tryPushSqe_refines hInv hSync hNoFault hFreshSqe
          simp only [StateT.run] at hRef
          rw [hPush] at hRef
          rcases hRef with ⟨hReach, hNF', hFen', hUnf', hSync', hTail', hSub'⟩
          have hSubEq : s'.world.submitted = tok :: s.world.submitted := by
            simpa [coreOp_toRawSqe_userData] using hSub'
          have hTFresh'' : TableFreshBound table' s'.world.submitted := by
            rw [hSubEq]; exact hTFresh'
          have hInf : table'.inFlight = eng.table.inFlight + 1 := by
            unfold InFlightTable.insert at hIns
            cases hFl : eng.table.freeList with
            | nil => simp [hFl] at hIns
            | cons idx rest =>
              simp only [hFl] at hIns
              split at hIns
              · simp only [Option.some.injEq, Prod.mk.injEq] at hIns
                rcases hIns with ⟨_, rfl⟩
                rfl
              · simp at hIns
          exact ⟨hReach, hNF', hFen', hUnf', hSync', hTail', hInf, hTInv', hTFresh'',
                 T8b_table_peek_preserves_multishot hIns⟩

/--
  **Coupled `CoreEngine.flush` Refinement Theorem:**
  Running `eng.flush` in `RAExecM` always succeeds without protocol faults, produces a valid
  `RAReach` trace preserving `RingSync`, `TableInv`, `TableFreshBound`, publishes all pending
  SQEs, and guarantees both `s'.fencedSincePublish = true` and `s'.flagsLoadedUnfenced = false`
  in `SQPOLL` mode (proving `fullFence` executed strictly before `loadSqFlagsAcquire`).
-/
theorem exec_coreEngine_flush_refines {α : Type} {sqG cqG : RingGeometry}
    {eng : CoreEngine α} {s : RAExecState sqG cqG} (minComplete : UInt32) (sqpoll : Bool)
    (hInv : RAInv s.world) (hSync : RingSync eng.ring s.world)
    (hNoFault : s.faulted = false)
    (hFenced : sqpoll = true → s.fencedSincePublish = true)
    (hNoUnfenced : sqpoll = true → s.flagsLoadedUnfenced = false) :
    let (res, s') := (eng.flush (m := RAExecM sqG cqG) minComplete sqpoll).run s
    RAReach s.world s'.world ∧
    s'.faulted = false ∧
    (sqpoll = true → s'.fencedSincePublish = true) ∧
    (sqpoll = true → s'.flagsLoadedUnfenced = false) ∧
    s'.world.submitted = s.world.submitted ∧
    ∃ n eng', res = .ok (n, eng') ∧ RingSync eng'.ring s'.world ∧
      s'.world.sqPublishedTail = s'.world.userSqTail ∧ eng'.table = eng.table := by
  have hRef := exec_submitAndWait_refines minComplete sqpoll hInv hSync hNoFault hFenced hNoUnfenced
  simp only [StateT.run] at hRef
  cases hSub : (eng.ring.submitAndWait (m := RAExecM sqG cqG) minComplete sqpoll) s with
  | mk subRes s' =>
    rw [hSub] at hRef
    rcases hRef with ⟨hReach, hNF', hFen', hUnf', hSubEq, n, ring', hOk, hSync', hPub⟩
    subst hOk
    dsimp only [CoreEngine.flush, bind, StateT.bind, StateT.run, pure, StateT.pure]
    rw [hSub]
    exact ⟨hReach, hNF', hFen', hUnf', hSubEq, n, { eng with ring := ring' }, rfl, hSync', hPub, rfl⟩

/--
  **Coupled `CoreEngine.reapOne` Refinement Theorem (Multishot + 1-Shot):**
  Whenever `eng.reapOne` returns `.ok (some (comp, eng'))` in `RAExecM`:
    1. Produces a valid `RAReach` trace with `s'.faulted = false` preserving `RingSync`,
       `fencedSincePublish`, and `flagsLoadedUnfenced`.
    2. `comp.cqe` equals the exact latest kernel-posted CQE at `s.world.cqHead` and `cqHead` advances by 1.
    3. If `comp.cqe.hasMore = true` (`IORING_CQE_F_MORE`), `eng'.table = eng.table` (keeping multishot live).
    4. If `comp.cqe.hasMore = false`, `eng'.table` retired `comp.token`, rejects duplicate/ABA re-completion,
       and preserves `TableInv` + `TableFreshBound` under the trace-scoped non-wraparound bound `hNoGenWrap`.
-/
theorem exec_coreEngine_reapOne_refines {α : Type} {sqG cqG : RingGeometry}
    {eng eng' : CoreEngine α} {s s' : RAExecState sqG cqG} {comp : CompletedOp α}
    (hInv : RAInv s.world) (hB : RAViewBounded s.world)
    (hSync : RingSync eng.ring s.world) (hNoFault : s.faulted = false)
    (hTInv : TableInv eng.table) (hTFresh : TableFreshBound eng.table s.world.submitted)
    (hNoGenWrap : ∀ (h : (UserData.slotIndex comp.token).toNat < eng.table.slots.size),
        eng.table.slots[(UserData.slotIndex comp.token).toNat].generation.toNat + 1 < UserData.genLimit)
    (hRun : (eng.reapOne (m := RAExecM sqG cqG)).run s = (.ok (some (comp, eng')), s')) :
    RAReach s.world s'.world ∧
    s'.faulted = false ∧
    s'.fencedSincePublish = s.fencedSincePublish ∧
    s'.flagsLoadedUnfenced = s.flagsLoadedUnfenced ∧
    RingSync eng'.ring s'.world ∧
    TableInv eng'.table ∧
    TableFreshBound eng'.table s'.world.submitted ∧
    comp.cqe = (s.world.cqMem (cqG.slot (UInt32.ofNat s.world.cqHead))).latestValue ∧
    s'.world.cqHead = s.world.cqHead + 1 ∧
    (if comp.cqe.hasMore then
       eng'.table = eng.table
     else
       ∃ msg, eng'.table.complete comp.token = .error msg) := by
  unfold CoreEngine.reapOne at hRun
  simp only [bind, StateT.bind, StateT.run] at hRun
  have hRef := exec_tryPopCqe_refines hInv hB hSync hNoFault
  simp only [StateT.run] at hRef
  cases hPop : (eng.ring.tryPopCqe (m := RAExecM sqG cqG)) s with
  | mk popRes s1 =>
    rw [hPop] at hRef hRun
    cases popRes with
    | none =>
      simp only [pure, StateT.pure] at hRun
      cases hRun
    | some p =>
      rcases p with ⟨cqe, ring'⟩
      rcases hRef with ⟨hReach, hNF', hFen', hUnf', hSubEq, hSync', hCqeEq, hHeadInc, _⟩
      by_cases hMore : cqe.hasMore = true
      · simp only [hMore, ↓reduceIte] at hRun
        cases hPeek : eng.table.peek cqe.userData with
        | error e =>
          simp only [hPeek, pure, StateT.pure] at hRun
          cases hRun
        | ok entry =>
          simp only [hPeek, pure, StateT.pure] at hRun
          cases hRun
          refine ⟨hReach, hNF', hFen', hUnf', hSync', hTInv, ?_, hCqeEq, hHeadInc, by simp [hMore]⟩
          rw [hSubEq]; exact hTFresh
      · simp only [hMore] at hRun
        cases hComp : eng.table.complete cqe.userData with
        | error e =>
          simp only [hComp, pure] at hRun
          cases hRun
        | ok p2 =>
          rcases p2 with ⟨entry, table'⟩
          simp only [hComp, pure] at hRun
          cases hRun
          obtain ⟨hTInv', hTFresh'⟩ := hTInv.complete_preserves hTFresh hComp hNoGenWrap
          refine ⟨hReach, hNF', hFen', hUnf', hSync', hTInv', ?_, hCqeEq, hHeadInc,
                  by simp [hMore, T5f_table_complete_rejects_duplicate_or_aba hComp]⟩
          rw [hSubEq]; exact hTFresh'

end Uring.Spec
