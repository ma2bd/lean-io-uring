/-
  Uring/Spec/Witnesses.lean

  Non-Vacuity Reachability Witnesses for Every Transition System in `Uring.Spec`:
  Proves concrete, non-trivial reachable traces for:
    1. `RAReach` (full SQE write → publish → kernel consume/exec/post → user reap round-trip)
    2. `SystemReach` (full `SQPOLL` coupled `CoreEngine` + `RegionState` + `RAExecM` round-trip)
    3. `MultishotReach` (multishot token emitting 2 intermediate `F_MORE` CQEs + final retirement)
    4. `PBufReach` (register fresh `bid` → kernel acquire/consume → userspace recycle)
    5. `SqpollFencedReach` (kernel park asleep → user publish → observe `mustWakeup` → wake & consume)
    6. `SwitchReach` (fork 2 fibers → register 2 LIFO cleanups → drain → execute `[2, 1]` → exit)

  Together with our mechanized negative counterexamples (`relaxed_sq_tail_loses_visibility`,
  `T10d_relaxed_pbuf_tail_loses_descriptor`, `T11b_sqpoll_without_barrier_loses_wakeup`,
  `raExec_rejects_bad_sqe_slot`), these witnesses guarantee every specification is both
  inhabited (non-vacuous) and non-trivial (rules out real bugs).
-/
import Uring.Spec.Proofs
import Uring.Spec.Multishot
import Uring.Spec.BufferRing
import Uring.Spec.Sqpoll
import Uring.Spec.Switch
import Uring.Spec.EndToEnd

namespace Uring.Spec

/-- Non-vacuity witness 1: concrete 8-step `RAReach` round-trip reaching a non-empty `reaped` state. -/
theorem witness_raReach_roundtrip :
    let g : RingGeometry := ⟨2, by decide, by decide⟩
    let cqe : RawCqe := { userData := 42, res := 0, flags := 0 }
    ∃ w : RAWorld g g, RAReach (RAWorld.init g g) w ∧ w.reaped = [cqe] := by
  let g : RingGeometry := ⟨2, by decide, by decide⟩
  let sqe : RawSqe := RawSqe.nop 42
  let cqe : RawCqe := { userData := 42, res := 0, flags := 0 }
  let w0 := RAWorld.init g g
  let s0 := g.slot (UInt32.ofNat 0)
  -- Step 1: userWriteSqe sqe
  let w1 : RAWorld g g := {
    w0 with
    sqMem      := w0.writeSqMem s0 sqe
    userSqView := w0.userSqView.update s0 ((w0.sqMem s0).latestTimestamp + 1)
    userSqTail := 1
    submitted  := [42]
  }
  have h1 : RAStep w0 (.userWriteSqe sqe) w1 :=
    .userWriteSqe (by decide) (by simp [w0, RAWorld.init])
  -- Step 2: userPublishSqTail
  let w2 : RAWorld g g := {
    w1 with
    sqPublishedTail   := 1
    sqTailReleaseView := w1.userSqView
  }
  have h2 : RAStep w1 .userPublishSqTail w2 := .userPublishSqTail (by decide)
  -- Step 3: kernelLoadSqTail
  let w3 : RAWorld g g := {
    w2 with
    kernelCachedSqTail := 1
    kernelSqView       := w2.kernelSqView.merge w2.sqTailReleaseView
  }
  have h3 : RAStep w2 .kernelLoadSqTail w3 := .kernelLoadSqTail
  -- Step 4: kernelConsumeSqe sqe
  have hReadSqe : (w3.sqMem s0).CanRead (w3.kernelSqView s0) sqe := by
    refine ⟨1, ?_, ?_⟩
    · simp [w3, w2, w1, w0, RAWorld.writeSqMem, RAWorld.init, SlotHistory.write, SlotHistory.init, SlotHistory.entries]
    · simp [w3, w2, w1, w0, RAWorld.init, SlotView.merge, SlotView.update, SlotView.zero, SlotHistory.init]
  let w4 : RAWorld g g := {
    w3 with
    sqHead            := 1
    sqHeadReleaseView := w3.kernelSqView
    inKernel          := [sqe]
  }
  have h4 : RAStep w3 (.kernelConsumeSqe sqe) w4 := .kernelConsumeSqe (by decide) hReadSqe
  -- Step 5: kernelExec sqe cqe
  let w5 : RAWorld g g := {
    w4 with
    inKernel := []
    overflow := [cqe]
  }
  have h5 : RAStep w4 (.kernelExec sqe cqe) w5 := .kernelExec (pre := []) (post := []) rfl rfl
  -- Step 6: kernelPostCqe cqe
  let w6 : RAWorld g g := {
    w5 with
    cqMem             := w5.writeCqMem s0 cqe
    kernelCqView      := w5.kernelCqView.update s0 ((w5.cqMem s0).latestTimestamp + 1)
    cqTail            := 1
    cqTailReleaseView := w5.kernelCqView.update s0 ((w5.cqMem s0).latestTimestamp + 1)
    overflow          := []
  }
  have h6 : RAStep w5 (.kernelPostCqe cqe) w6 :=
    .kernelPostCqe (pre := []) (post := []) (by decide) rfl
  -- Step 7: userLoadCqTail
  let w7 : RAWorld g g := {
    w6 with
    userCachedCqTail := 1
    userCqView       := w6.userCqView.merge w6.cqTailReleaseView
  }
  have h7 : RAStep w6 .userLoadCqTail w7 := .userLoadCqTail
  -- Step 8: userReapCqe cqe
  have hReadCqe : (w7.cqMem s0).CanRead (w7.userCqView s0) cqe := by
    refine ⟨1, ?_, ?_⟩
    · simp [w7, w6, w5, w4, w3, w2, w1, w0, RAWorld.writeCqMem, RAWorld.init, SlotHistory.write, SlotHistory.init, SlotHistory.entries]
    · simp [w7, w6, w5, w4, w3, w2, w1, w0, RAWorld.init, SlotView.merge, SlotView.update, SlotView.zero, SlotHistory.init]
  let w8 : RAWorld g g := {
    w7 with
    cqHead            := 1
    cqHeadReleaseView := w7.userCqView
    reaped            := [cqe]
  }
  have h8 : RAStep w7 (.userReapCqe cqe) w8 := .userReapCqe (by decide) hReadCqe
  refine ⟨w8, ?_, rfl⟩
  exact .step (.step (.step (.step (.step (.step (.step (.step (.refl w0) h1) h2) h3) h4) h5) h6) h7) h8

/-- Helper: causal upper bound on SQ views (`view ≤ latestTimestamp`) for all reachable worlds. -/
private theorem raReach_sqViewBounded {sqG cqG : RingGeometry} {w : RAWorld sqG cqG}
    (hReach : RAReach (RAWorld.init sqG cqG) w) :
    (∀ s, w.userSqView s ≤ (w.sqMem s).latestTimestamp) ∧
    (∀ s, w.sqTailReleaseView s ≤ (w.sqMem s).latestTimestamp) ∧
    (∀ s, w.sqHeadReleaseView s ≤ (w.sqMem s).latestTimestamp) ∧
    (∀ s, w.kernelSqView s ≤ (w.sqMem s).latestTimestamp) := by
  induction hReach with
  | refl =>
    exact ⟨fun _ => Nat.le_refl 0, fun _ => Nat.le_refl 0,
           fun _ => Nat.le_refl 0, fun _ => Nat.le_refl 0⟩
  | @step w0 _ _ _ hSt ih =>
    rcases ih with ⟨hu, ht, hh, hk⟩
    cases hSt with
    | userLoadSqHead => exact ⟨fun s => Nat.max_le.mpr ⟨hu s, hh s⟩, ht, hh, hk⟩
    | @userWriteSqe sqe0 _ _ =>
      let s0 := sqG.slot (UInt32.ofNat w0.userSqTail)
      have hMono : ∀ s, (w0.sqMem s).latestTimestamp ≤ (w0.writeSqMem s0 sqe0 s).latestTimestamp := by
        intro s; dsimp [RAWorld.writeSqMem]; split
        · rename_i hs; subst hs; simp [SlotHistory.write]
        · exact Nat.le_refl _
      refine ⟨?_, fun s => Nat.le_trans (ht s) (hMono s),
              fun s => Nat.le_trans (hh s) (hMono s),
              fun s => Nat.le_trans (hk s) (hMono s)⟩
      intro s; dsimp [RAWorld.writeSqMem]
      by_cases hs : s = s0
      · subst hs; simp [SlotHistory.write, s0]
      · rw [SlotView.update_other _ _ hs, ite_eq_right_iff.mpr (fun h => absurd h hs)]; exact hu s
    | userPublishSqTail _ => exact ⟨hu, hu, hh, hk⟩
    | kernelLoadSqTail => exact ⟨hu, ht, hh, fun s => Nat.max_le.mpr ⟨hk s, ht s⟩⟩
    | kernelConsumeSqe _ _ => exact ⟨hu, ht, hk, hk⟩
    | kernelExec _ _ => exact ⟨hu, ht, hh, hk⟩
    | kernelLoadCqHead => exact ⟨hu, ht, hh, hk⟩
    | kernelPostCqe _ _ => exact ⟨hu, ht, hh, hk⟩
    | userLoadCqTail => exact ⟨hu, ht, hh, hk⟩
    | userReapCqe _ _ => exact ⟨hu, ht, hh, hk⟩

/-- Non-vacuity witness 2: concrete `SystemReach true` (`SQPOLL`) trace exercising executable
    `RegionState.alloc`, `CoreEngine.submitOp`, `CoreEngine.flush`, kernel execution,
    `CoreEngine.reapOne` + `reclaimFromKernel`, and `RegionState.release`. -/
theorem witness_systemReach_sqpoll_roundtrip :
    let g : RingGeometry := ⟨2, by decide, by decide⟩
    ∃ sys : SystemState Unit g g,
      SystemReach true (SystemState.init Unit g g 2 4096) sys ∧
      sys.exec.world.reaped.length = 1 ∧
      sys.region.inFlightCount = 0 ∧
      sys.exec.faulted = false ∧
      sys.exec.fencedSincePublish = true := by
  let g : RingGeometry := ⟨2, by decide, by decide⟩
  let tok : UInt64 := UserData.pack 1 0
  let sys0 : SystemState Unit g g := SystemState.init Unit g g 2 4096
  -- Step 1: alloc buffer slot 0
  let r1 : RegionState := { sys0.region with
      states := sys0.region.states.set 0 .userOwned (by decide)
      freeList := [1] }
  let sys1 : SystemState Unit g g := { sys0 with region := r1 }
  have hs1 : SystemStep true sys0 sys1 := .allocBuf rfl
  -- Step 2: executable submitOpWithBuf (.nop) loaning slot 0
  let subPair := (sys1.engine.submitOp (m := RAExecM g g) .nop () (some ⟨0⟩) SqeFlags.none).run sys1.exec
  have hSubOk : subPair.1.isOk = true := by decide
  cases hSub : subPair.1 with
  | error _ => rw [hSub] at hSubOk; cases hSubOk
  | ok p2 =>
    rcases p2 with ⟨tok2, eng2⟩
    have hTokEq : tok2 = tok := by
      have hEval : subPair.1.toOption.map Prod.fst = some tok := by decide
      rw [hSub] at hEval
      simp only [Except.toOption, Option.map_some, Option.some.injEq] at hEval
      exact hEval
    have hSubRun : (sys1.engine.submitOp (m := RAExecM g g) .nop () (some ⟨0⟩) SqeFlags.none).run sys1.exec =
        (.ok (tok2, eng2), subPair.2) := by
      change (subPair.1, subPair.2) = _
      rw [hSub]
    let r2 : RegionState := { r1 with states := r1.states.set 0 (.kernelInFlight tok2) (by decide) }
    let sys2 : SystemState Unit g g := { engine := eng2, region := r2, exec := subPair.2 }
    have hs2 : SystemStep true sys1 sys2 := .submitOpWithBuf hSubRun rfl
    have hInv1 := (SystemReach.step (.refl sys0) hs1).inv (by decide)
    have hSubRef := exec_coreEngine_submitOp_refines hInv1.worldReach.inv hInv1.ringSync
      hInv1.noFault hInv1.tableInv hInv1.tableFresh hSubRun
    have hInv2 := (SystemReach.step (.step (.refl sys0) hs1) hs2).inv (by decide)
    -- Step 3: executable flush in SQPOLL mode (emits fullFence!)
    have hFlRef := exec_coreEngine_flush_refines (eng := sys2.engine) (s := sys2.exec) 0 true
      hInv2.worldReach.inv hInv2.ringSync hInv2.noFault hInv2.sqpollFenced hInv2.sqpollNoUnfencedLoad
    cases hFlEq : (sys2.engine.flush (m := RAExecM g g) 0 true).run sys2.exec with
    | mk flRes exec3 =>
      rw [hFlEq] at hFlRef
      rcases hFlRef with ⟨_, _, _, _, hSubEq3, n3, eng3, hFlOk, _, hPub3, hTblEq3⟩
      subst hFlOk
      let sys3 : SystemState Unit g g := { sys2 with engine := eng3, exec := exec3 }
      have hs3 : SystemStep true sys2 sys3 := .flush hFlEq
      have hSubWorld : subPair.2.world.sqHead = 0 ∧ subPair.2.world.userSqTail = 1 ∧
          subPair.2.world.cqHead = 0 ∧ subPair.2.world.cqTail = 0 ∧
          subPair.2.world.inKernel = [] ∧ subPair.2.world.overflow = [] ∧
          subPair.2.world.reaped = [] ∧ subPair.2.world.submitted = [tok] := by decide
      have hFlPres : exec3.world.sqHead = subPair.2.world.sqHead ∧
          exec3.world.userSqTail = subPair.2.world.userSqTail ∧
          exec3.world.cqHead = subPair.2.world.cqHead ∧
          exec3.world.cqTail = subPair.2.world.cqTail ∧
          exec3.world.inKernel = subPair.2.world.inKernel ∧
          exec3.world.overflow = subPair.2.world.overflow ∧
          exec3.world.reaped = subPair.2.world.reaped := by
        have hQ := exec_submitAndWait_preserves_queues (st := eng2.ring) (s := subPair.2) 0 true hInv2.ringSync
        have hEq2 : exec3 = ((eng2.ring.submitAndWait (m := RAExecM g g) 0 true).run subPair.2).2 := by
          have hSnd : exec3 = ((sys2.engine.flush (m := RAExecM g g) 0 true).run sys2.exec).2 := by
            rw [hFlEq]
          rw [hSnd]
          unfold CoreEngine.flush
          simp only [bind, StateT.bind, StateT.run, pure]
          cases (eng2.ring.submitAndWait (m := RAExecM g g) 0 true) subPair.2 with
          | mk res st' => cases res <;> rfl
        rw [hEq2]; exact hQ
      -- Step 4: kernelLoadSqTail
      let w3 := sys3.exec.world
      let w4 : RAWorld g g := {
        w3 with
        kernelCachedSqTail := w3.sqPublishedTail
        kernelSqView       := w3.kernelSqView.merge w3.sqTailReleaseView
      }
      let sys4 : SystemState Unit g g := { sys3 with exec := { sys3.exec with world := w4 } }
      have hs4 : SystemStep true sys3 sys4 := .kernelStep (e := .kernelLoadSqTail) trivial .kernelLoadSqTail
      have hInv4 := (SystemReach.step (.step (.step (.step (.refl sys0) hs1) hs2) hs3) hs4).inv (by decide)
      -- Step 5: kernelConsumeSqe
      let sqe4 := (w4.sqMem (g.slot (UInt32.ofNat w4.sqHead))).latestValue
      have hAvail4 : w4.sqHead < w4.kernelCachedSqTail := by
        have h1 : w4.sqHead = 0 := hFlPres.1.trans hSubWorld.1
        have h2 : w4.kernelCachedSqTail = 1 := hPub3.trans (hFlPres.2.1.trans hSubWorld.2.1)
        omega
      have hRead4 : (w4.sqMem (g.slot (UInt32.ofNat w4.sqHead))).CanRead
          (w4.kernelSqView (g.slot (UInt32.ofNat w4.sqHead))) sqe4 :=
        ⟨_, List.mem_cons_self, (raReach_sqViewBounded hInv4.worldReach).2.2.2 _⟩
      let w5 : RAWorld g g := {
        w4 with
        sqHead            := w4.sqHead + 1
        sqHeadReleaseView := w4.kernelSqView
        inKernel          := sqe4 :: w4.inKernel
      }
      let sys5 : SystemState Unit g g := { sys4 with exec := { sys4.exec with world := w5 } }
      have hs5 : SystemStep true sys4 sys5 :=
        .kernelStep (e := .kernelConsumeSqe sqe4) trivial (.kernelConsumeSqe hAvail4 hRead4)
      -- Step 6: kernelExec sqe4 → cqe4 (with cqe4.userData = tok2)
      have hSqe4Tok : sqe4.userData = tok2 := by
        have hT4 := T4_no_lost_or_duplicated_submissions hInv4.worldReach
        have hSub4 : w4.submitted = [tok2] := by
          have : w4.submitted = [tok] := hSubEq3.trans hSubWorld.2.2.2.2.2.2.2
          rw [this, hTokEq]
        have hCnt := hT4.2.1 sqe4.userData
        have hMem : sqe4.userData ∈ w4.allTrackedTokens := by
          unfold RAWorld.allTrackedTokens RAWorld.sqWindow
          have hLt : w4.sqHead < w4.userSqTail := by
            have h1 := hInv4.worldReach.inv.sqKernelLePub
            have h2 := hInv4.worldReach.inv.sqPublishedLeUser
            dsimp only [sys4] at h1 h2
            omega
          rw [windowVals_cons g w4.sqMem hLt]
          simp [sqe4]
        have hPos : 0 < w4.allTrackedTokens.count sqe4.userData := List.count_pos_iff.mpr hMem
        rw [hCnt, hSub4] at hPos
        simpa using List.count_pos_iff.mp hPos
      let cqe4 : RawCqe := { userData := tok2, res := 0, flags := 0 }
      let w6 : RAWorld g g := { w5 with inKernel := w4.inKernel, overflow := cqe4 :: w5.overflow }
      let sys6 : SystemState Unit g g := { sys5 with exec := { sys5.exec with world := w6 } }
      have hs6 : SystemStep true sys5 sys6 :=
        .kernelStep (e := .kernelExec sqe4 cqe4) trivial (.kernelExec (pre := []) (post := w4.inKernel) rfl hSqe4Tok.symm)
      -- Step 7: kernelPostCqe cqe4
      have hInv6 := (SystemReach.step (.step (.step (.step (.step (.step (.refl sys0) hs1) hs2) hs3) hs4) hs5) hs6).inv (by decide)
      have hCqSpace6 : w6.cqTail < w6.kernelCachedCqHead + g.cap := by
        have hCqLe6 := hInv6.worldReach.inv.cqCachedLeHead
        have hW6Head : w6.cqHead = 0 := hFlPres.2.2.1.trans hSubWorld.2.2.1
        have hW6Tail : w6.cqTail = 0 := hFlPres.2.2.2.1.trans hSubWorld.2.2.2.1
        have hCap4 : g.cap = 4 := by decide
        omega
      let w7 : RAWorld g g := {
        w6 with
        cqMem             := w6.writeCqMem (g.slot (UInt32.ofNat w6.cqTail)) cqe4
        kernelCqView      := w6.kernelCqView.update (g.slot (UInt32.ofNat w6.cqTail))
                               ((w6.cqMem (g.slot (UInt32.ofNat w6.cqTail))).latestTimestamp + 1)
        cqTail            := w6.cqTail + 1
        cqTailReleaseView := w6.kernelCqView.update (g.slot (UInt32.ofNat w6.cqTail))
                               ((w6.cqMem (g.slot (UInt32.ofNat w6.cqTail))).latestTimestamp + 1)
        overflow          := w5.overflow
      }
      let sys7 : SystemState Unit g g := { sys6 with exec := { sys6.exec with world := w7 } }
      have hs7 : SystemStep true sys6 sys7 :=
        .kernelStep (e := .kernelPostCqe cqe4) trivial (.kernelPostCqe (pre := []) (post := w5.overflow) hCqSpace6 rfl)
      -- Step 8: executable reapOneWithBuf!
      have hInv7 := (SystemReach.step (.step (.step (.step (.step (.step (.step (.refl sys0) hs1) hs2) hs3) hs4) hs5) hs6) hs7).inv (by decide)
      have hPopRef := exec_tryPopCqe_refines hInv7.worldReach.inv hInv7.worldReach.viewBounded hInv7.ringSync hInv7.noFault
      cases hPop : (sys7.engine.ring.tryPopCqe (m := RAExecM g g)).run sys7.exec with
      | mk popRes exec8 =>
        rw [hPop] at hPopRef
        rcases hPopRef with ⟨_, _, _, _, _, hPopSpec⟩
        cases popRes with
        | none =>
          exfalso
          rcases hPopSpec with ⟨_, hEmpty, hCh, hCt⟩
          dsimp only [sys7] at hCh hCt
          have hH7 : w7.cqHead = 0 := hFlPres.2.2.1.trans hSubWorld.2.2.1
          have hT7 : w7.cqTail = 1 := by
            have : w6.cqTail = 0 := hFlPres.2.2.2.1.trans hSubWorld.2.2.2.1
            dsimp [w7]; omega
          omega
        | some pPop =>
          rcases pPop with ⟨cqePop, ring8⟩
          rcases hPopSpec with ⟨_, hCqeEq, _, hReapedEq⟩
          have hCqePopEq : cqePop = cqe4 := by
            rw [hCqeEq]
            have hH6 : w6.cqHead = 0 := hFlPres.2.2.1.trans hSubWorld.2.2.1
            have hT6 : w6.cqTail = 0 := hFlPres.2.2.2.1.trans hSubWorld.2.2.2.1
            change ((w6.writeCqMem (g.slot (UInt32.ofNat w6.cqTail)) cqe4) (g.slot (UInt32.ofNat w6.cqHead))).latestValue = cqe4
            rw [hH6, hT6]
            simp [RAWorld.writeCqMem, SlotHistory.write]
          subst hCqePopEq
          have hHasMoreFalse : cqe4.hasMore = false := by simp [cqe4, RawCqe.hasMore, CqeFlags.more]
          have hPeekTok : sys7.engine.table.peek tok2 = .ok { op := .nop, bufferSlot := some ⟨0⟩, payload := () } := by
            change eng3.table.peek tok2 = _
            rw [hTblEq3]
            exact hSubRef.2.2.2.2.2.2.2.2.2
          have hCompEx : ∃ entry8 table8, sys7.engine.table.complete tok2 = .ok (entry8, table8) := by
            unfold InFlightTable.peek at hPeekTok
            unfold InFlightTable.complete
            dsimp only at hPeekTok ⊢
            split at hPeekTok
            · rename_i hLt
              simp only [hLt, ↓reduceDIte]
              split at hPeekTok
              · simp at hPeekTok
              · rename_i hGen
                simp only [hGen]
                cases hEnt : sys7.engine.table.slots[(UserData.slotIndex tok2).toNat].entry with
                | none => simp [hEnt] at hPeekTok
                | some e => exact ⟨e, _, rfl⟩
            · simp at hPeekTok
          obtain ⟨entry8, table8, hCompEq⟩ := hCompEx
          let comp8 : CompletedOp Unit := { token := tok2, cqe := cqe4, entry := entry8 }
          let eng8 : CoreEngine Unit := { ring := ring8, table := table8 }
          have hReapRun : (sys7.engine.reapOne (m := RAExecM g g)).run sys7.exec =
              (.ok (some (comp8, eng8)), exec8) := by
            unfold CoreEngine.reapOne
            simp only [bind, StateT.bind, StateT.run]
            simp only [StateT.run] at hPop
            rw [hPop]
            simp only [hHasMoreFalse, Bool.false_eq_true, ↓reduceIte, cqe4, hCompEq, pure, StateT.pure]
            rfl
          have hNoWrap : ∀ (h : (UserData.slotIndex comp8.token).toNat < sys7.engine.table.slots.size),
              sys7.engine.table.slots[(UserData.slotIndex comp8.token).toNat].generation.toNat + 1 < UserData.genLimit := by
            intro hLt
            have hLt2 : (UserData.slotIndex tok2).toNat < sys7.engine.table.slots.size := hLt
            have hGen1 : sys7.engine.table.slots[(UserData.slotIndex comp8.token).toNat].generation = 1 := by
              unfold InFlightTable.complete at hCompEq
              dsimp only at hCompEq
              simp only [hLt2, ↓reduceDIte] at hCompEq
              split at hCompEq
              · simp at hCompEq
              · rename_i hNotNe
                have hEqG : sys7.engine.table.slots[(UserData.slotIndex tok2).toNat].generation = UserData.generation tok2 := by
                  cases hB : (sys7.engine.table.slots[(UserData.slotIndex tok2).toNat].generation == UserData.generation tok2)
                  · exfalso; apply hNotNe; simp [bne, hB]
                  · exact beq_iff_eq.mp hB
                have hGenTok : UserData.generation tok2 = 1 := by rw [hTokEq]; decide
                simpa [comp8, hGenTok] using hEqG
            rw [hGen1]; decide
          have hSys0Reg : sys0.region = RegionState.init 2 4096 true := rfl
          have hR2Sz : 0 < r2.states.size := by simp [r2, r1, hSys0Reg, RegionState.init]
          let r8 : RegionState := { r2 with states := r2.states.set 0 .userOwned hR2Sz }
          have hRec8 : sys7.region.reclaimFromKernel ⟨0⟩ comp8.token = .ok r8 := by
            change r2.reclaimFromKernel ⟨0⟩ tok2 = .ok r8
            unfold RegionState.reclaimFromKernel
            simp [r2, r8, r1, hSys0Reg, RegionState.init]
          let sys8 : SystemState Unit g g := { engine := eng8, region := r8, exec := exec8 }
          have hs8 : SystemStep true sys7 sys8 := .reapOneWithBuf hNoWrap hReapRun hRec8
          -- Step 9: releaseBuf slot 0 back to .free
          have hR8Sz : 0 < r8.states.size := by simpa [r8] using hR2Sz
          let r9 : RegionState := { r8 with states := r8.states.set 0 .free hR8Sz, freeList := [0, 1] }
          let sys9 : SystemState Unit g g := { sys8 with region := r9 }
          have hRel9 : sys8.region.release ⟨0⟩ = .ok r9 := by
            change r8.release ⟨0⟩ = .ok r9
            unfold RegionState.release
            simp [r9, r8, r2, r1, hSys0Reg, RegionState.init]
          have hs9 : SystemStep true sys8 sys9 := .releaseBuf hRel9
          have hReach9 : SystemReach true sys0 sys9 :=
            .step (.step (.step (.step (.step (.step (.step (.step (.step (.refl sys0)
              hs1) hs2) hs3) hs4) hs5) hs6) hs7) hs8) hs9
          have hInv9 := hReach9.inv (by decide)
          have hReapedLen : exec8.world.reaped.length = 1 := by
            rw [hReapedEq]
            change (cqe4 :: w4.reaped).length = 1
            have hR4 : w4.reaped = [] := hFlPres.2.2.2.2.2.2.trans hSubWorld.2.2.2.2.2.2.1
            rw [hR4]; rfl
          have hInf0 : r9.inFlightCount = 0 := by
            rw [T5d_zero_inFlightCount_iff_no_kernel_slots]
            intro i hi
            have hi2 : i < 2 := by simpa [r9, r8, r2, r1, hSys0Reg, RegionState.init] using hi
            match i with
            | 0 => simp [r9, isKernelOwned]
            | 1 => simp [r9, r8, r2, r1, hSys0Reg, RegionState.init, isKernelOwned]
            | _ + 2 => omega
          exact ⟨sys9, hReach9, hReapedLen, hInf0, hInv9.noFault, hInv9.sqpollFenced rfl⟩

/-- Non-vacuity witness 3: concrete `MultishotReach` trace emitting 2 intermediate `F_MORE` CQEs
    and then retiring the multishot token with its final CQE. -/
theorem witness_multishotReach_stream :
    ∃ s : MultishotState,
      MultishotReach MultishotState.empty s ∧
      s.emitted = [⟨99, false⟩, ⟨99, true⟩, ⟨99, true⟩] ∧
      s.retired = [99] := by
  let s0 := MultishotState.empty
  let s1 : MultishotState := { submitted := [99], active := [(99, .multishot)], emitted := [], retired := [] }
  have h1 : MultishotStep s0 none s1 := .submit (by simp [s0, MultishotState.empty])
  let s2 : MultishotState := { s1 with emitted := [⟨99, true⟩] }
  have h2 : MultishotStep s1 (some ⟨99, true⟩) s2 := .emitMore (by simp [s1])
  let s3 : MultishotState := { s2 with emitted := [⟨99, true⟩, ⟨99, true⟩] }
  have h3 : MultishotStep s2 (some ⟨99, true⟩) s3 := .emitMore (by simp [s2, s1])
  let s4 : MultishotState := {
    submitted := [99], active := [], emitted := [⟨99, false⟩, ⟨99, true⟩, ⟨99, true⟩], retired := [99]
  }
  have h4 : MultishotStep s3 (some ⟨99, false⟩) s4 := .emitFinal (pre := []) (post := []) rfl
  exact ⟨s4, .step (.step (.step (.step (.refl s0) h1) h2) h3) h4, rfl, rfl⟩

/-- Non-vacuity witness 4: concrete `PBufReach` trace registering `bid = 7`, kernel consuming it,
    and userspace recycling `bid = 7` back into the ring. -/
theorem witness_pbufReach_register_consume_recycle :
    let g : RingGeometry := ⟨2, by decide, by decide⟩
    ∃ w : PBufWorld g,
      PBufReach (PBufWorld.init g) w ∧
      w.pbufHead = 1 ∧
      w.pbufTail = 2 ∧
      w.activeBids = [7] ∧
      w.userHeldBids = [] := by
  let g : RingGeometry := ⟨2, by decide, by decide⟩
  let desc : BufferDesc := { addr := 0x1000, len := 2048, bid := 7 }
  let w0 := PBufWorld.init g
  let s0 := g.slot (UInt32.ofNat 0)
  let s1 := g.slot (UInt32.ofNat 1)
  -- Step 1: userRegister desc
  let w1 : PBufWorld g := {
    w0 with
    mem             := w0.writeMem s0 desc
    userView        := w0.userView.update s0 ((w0.mem s0).latestTimestamp + 1)
    tailReleaseView := w0.userView.update s0 ((w0.mem s0).latestTimestamp + 1)
    pbufTail        := 1
  }
  have h1 : PBufStep w0 (.userRegister desc) w1 :=
    .userRegister (by decide) (by simp [w0, PBufWorld.init, PBufWorld.activeBids, PBufWorld.activeWindow, windowVals_empty])
      (by simp [w0, PBufWorld.init])
  -- Step 2: kernelAcquireTail
  let w2 : PBufWorld g := {
    w1 with
    kernelCachedTail := 1
    kernelView       := w1.kernelView.merge w1.tailReleaseView
  }
  have h2 : PBufStep w1 .kernelAcquireTail w2 := .kernelAcquireTail
  -- Step 3: kernelConsume desc
  have hRead : (w2.mem s0).CanRead (w2.kernelView s0) desc := by
    refine ⟨1, ?_, ?_⟩
    · simp [w2, w1, w0, PBufWorld.writeMem, PBufWorld.init, SlotHistory.write, SlotHistory.init, SlotHistory.entries]
    · simp [w2, w1, w0, PBufWorld.init, SlotView.merge, SlotView.update, SlotView.zero, SlotHistory.init]
  let w3 : PBufWorld g := { w2 with pbufHead := 1, userHeldBids := [7] }
  have h3 : PBufStep w2 (.kernelConsume desc) w3 := .kernelConsume (by decide) hRead
  -- Step 4: userRecycle desc
  let w4 : PBufWorld g := {
    w3 with
    mem             := w3.writeMem s1 desc
    userView        := w3.userView.update s1 ((w3.mem s1).latestTimestamp + 1)
    tailReleaseView := w3.userView.update s1 ((w3.mem s1).latestTimestamp + 1)
    pbufTail        := 2
    userHeldBids    := []
  }
  have h4 : PBufStep w3 (.userRecycle desc) w4 :=
    .userRecycle (pre := []) (post := []) (by decide) rfl
  refine ⟨w4, .step (.step (.step (.step (.refl w0) h1) h2) h3) h4, rfl, rfl, ?_, rfl⟩
  decide

/-- Non-vacuity witness 5: concrete `SqpollFencedReach` trace exercising sleep, `mustWakeup`,
    `userEnterWakeup`, and kernel consumption. -/
theorem witness_sqpollFencedReach_sleep_wakeup :
    ∃ s : SqpollState,
      SqpollFencedReach SqpollState.init s ∧
      s.sqHead = 1 ∧
      s.sqTail = 1 ∧
      s.kPhase = .polling ∧
      s.uPhase = .idle := by
  let s0 := SqpollState.init
  let s1 : SqpollState := { s0 with needWakeup := true, kPhase := .armedWakeup }
  have h1 : SqpollFencedStep s0 .kernelArmWakeup s1 := .kernelArmWakeup rfl
  let s2 : SqpollState := { s1 with kPhase := .sleeping }
  have h2 : SqpollFencedStep s1 .kernelSleepIfEmpty s2 := .kernelSleepIfEmpty rfl rfl
  let s3 : SqpollState := { s2 with sqTail := 1, uPhase := .publishedTail }
  have h3 : SqpollFencedStep s2 .userPublishSqe s3 := .userPublishSqe
  let s4 : SqpollState := { s3 with uPhase := .mustWakeup }
  have h4 : SqpollFencedStep s3 .userCheckFlags s4 := .userCheckFlags rfl
  let s5 : SqpollState := { s4 with needWakeup := false, kPhase := .polling, uPhase := .idle }
  have h5 : SqpollFencedStep s4 .userEnterWakeup s5 := .userEnterWakeup rfl
  let s6 : SqpollState := { s5 with sqHead := 1 }
  have h6 : SqpollFencedStep s5 .kernelConsumeSqe s6 := .kernelConsumeSqe rfl (by decide)
  exact ⟨s6, .step (.step (.step (.step (.step (.step (.refl s0) h1) h2) h3) h4) h5) h6,
         rfl, rfl, rfl, rfl⟩

/-- Non-vacuity witness 6: concrete `SwitchReach` trace forking 2 fibers, registering 2 LIFO
    cleanup hooks, draining, executing cleanups in exact LIFO order `[2, 1]`, and exiting. -/
theorem witness_switchReach_full_lifecycle :
    ∃ m : SwitchModel,
      SwitchReach (SwitchModel.init 2 4096) m ∧
      m.phase = .exited ∧
      m.executedCleanups = [2, 1] ∧
      m.pendingFibers = 0 ∧
      m.region.inFlightCount = 0 := by
  let m0 := SwitchModel.init 2 4096
  let m1 := { m0 with pendingFibers := 1 }
  have h1 : SwitchStep m0 m1 := .forkFiber rfl
  let m2 := { m1 with pendingFibers := 2 }
  have h2 : SwitchStep m1 m2 := .forkFiber rfl
  let m3 := { m2 with pendingCleanups := [1], registeredHooks := [1] }
  have h3 : SwitchStep m2 m3 := .registerCleanup 1 rfl
  let m4 := { m3 with pendingCleanups := [2, 1], registeredHooks := [2, 1] }
  have h4 : SwitchStep m3 m4 := .registerCleanup 2 rfl
  let m5 := { m4 with phase := .draining }
  have h5 : SwitchStep m4 m5 := .beginDrain rfl
  let m6 := { m5 with pendingFibers := 1 }
  have h6 : SwitchStep m5 m6 := .finishFiber (Or.inr rfl) (by decide)
  let m7 := { m6 with pendingFibers := 0 }
  have h7 : SwitchStep m6 m7 := .finishFiber (Or.inr rfl) (by decide)
  let m8 := { m7 with phase := .cleaning }
  have h8 : SwitchStep m7 m8 := .finishDrain rfl rfl rfl
  let m9 := { m8 with pendingCleanups := [1], executedCleanups := [2] }
  have h9 : SwitchStep m8 m9 := .runCleanup rfl rfl
  let m10 := { m9 with pendingCleanups := [], executedCleanups := [2, 1] }
  have h10 : SwitchStep m9 m10 := .runCleanup rfl rfl
  let m11 := { m10 with phase := .exited }
  have h11 : SwitchStep m10 m11 := .exitSwitch rfl rfl
  exact ⟨m11, .step (.step (.step (.step (.step (.step (.step (.step (.step (.step (.step (.refl m0)
         h1) h2) h3) h4) h5) h6) h7) h8) h9) h10) h11, rfl, rfl, rfl, rfl⟩

end Uring.Spec
