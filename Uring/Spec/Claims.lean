/-
  Uring/Spec/Claims.lean

  Compiler-Checked Traceability Index of All Formal Claims (`T1–T12`, Executable Bridges,
  Capstone `EndToEnd_system_safety`, Negative Counterexamples, and Non-Vacuity Witnesses).

  Each declaration restates the EXACT theorem signature and assigns the corresponding
  proved theorem. If any future refactor weakens a conclusion or adds a hidden premise,
  this file fails to typecheck at compile time.
-/
import Uring.Spec.Proofs
import Uring.Spec.Ownership
import Uring.Spec.ExecBridge
import Uring.Spec.Multishot
import Uring.Spec.BufferRing
import Uring.Spec.Sqpoll
import Uring.Spec.Switch
import Uring.Spec.EndToEnd
import Uring.Spec.Witnesses

namespace Uring.Spec.Claims

/-- **T1:** Boundedness & 32-bit modular wrap-around safety for SQ and CQ rings. -/
theorem claim_T1 :
    ∀ {sqG cqG : RingGeometry} {w : RAWorld sqG cqG},
      RAReach (RAWorld.init sqG cqG) w →
      RingGeometry.liveCount w.concreteSqHead w.concreteSqTail = w.sqPublishedTail - w.sqHead ∧
      w.sqPublishedTail - w.sqHead ≤ sqG.cap ∧
      RingGeometry.liveCount w.concreteCqHead w.concreteCqTail = w.cqTail - w.cqHead ∧
      w.cqTail - w.cqHead ≤ cqG.cap :=
  @T1_bounded_and_wrap_safe

/-- **T2a:** Disjoint SQ slot ownership (data-race freedom). -/
theorem claim_T2a :
    ∀ {sqG cqG : RingGeometry} {w : RAWorld sqG cqG},
      RAReach (RAWorld.init sqG cqG) w → ∀ s : Fin sqG.cap,
      ¬ (UserOwnsSqSlot w s ∧ KernelOwnsSqSlot w s) :=
  @T2_disjoint_sq_ownership

/-- **T2b:** Disjoint CQ slot ownership (data-race freedom). -/
theorem claim_T2b :
    ∀ {sqG cqG : RingGeometry} {w : RAWorld sqG cqG},
      RAReach (RAWorld.init sqG cqG) w → ∀ s : Fin cqG.cap,
      ¬ (KernelOwnsCqSlot w s ∧ UserOwnsCqSlot w s) :=
  @T2_disjoint_cq_ownership

/-- **T3a:** Release-Acquire SQ visibility (zero stale reads by kernel). -/
theorem claim_T3a :
    ∀ {sqG cqG : RingGeometry} {w : RAWorld sqG cqG},
      RAInv w → ∀ {sqe : RawSqe},
      w.sqHead < w.kernelCachedSqTail →
      (w.sqMem (sqG.slot (UInt32.ofNat w.sqHead))).CanRead
        (w.kernelSqView (sqG.slot (UInt32.ofNat w.sqHead))) sqe →
      sqe = (w.sqMem (sqG.slot (UInt32.ofNat w.sqHead))).latestValue :=
  @T3_kernel_consume_exact_sqe

/-- **T3b:** Release-Acquire CQ visibility (zero stale reads by userspace). -/
theorem claim_T3b :
    ∀ {sqG cqG : RingGeometry} {w : RAWorld sqG cqG},
      RAInv w → ∀ {cqe : RawCqe},
      w.cqHead < w.userCachedCqTail →
      (w.cqMem (cqG.slot (UInt32.ofNat w.cqHead))).CanRead
        (w.userCqView (cqG.slot (UInt32.ofNat w.cqHead))) cqe →
      cqe = (w.cqMem (cqG.slot (UInt32.ofNat w.cqHead))).latestValue :=
  @T3_user_reap_exact_cqe

/-- **T3 (Negative):** Relaxed `sq_tail` store allows kernel to read a stale SQE. -/
theorem claim_T3_neg :
    ∀ (sqG cqG : RingGeometry),
      let w0 := RAWorld.init sqG cqG
      let sqe := RawSqe.nop 42
      let s0 := sqG.slot (UInt32.ofNat 0)
      let w1 : RAWorld sqG cqG := {
        w0 with
        sqMem      := w0.writeSqMem s0 sqe
        userSqView := w0.userSqView.update s0 1
        userSqTail := 1
        submitted  := [42]
      }
      let w2 := buggyRelaxedPublishSqTail w1
      let w3 : RAWorld sqG cqG := {
        w2 with
        kernelCachedSqTail := w2.sqPublishedTail
        kernelSqView       := w2.kernelSqView.merge w2.sqTailReleaseView
      }
      w3.sqHead < w3.kernelCachedSqTail ∧
      (w3.sqMem s0).CanRead (w3.kernelSqView s0) (default : RawSqe) ∧
      (default : RawSqe).userData ≠ sqe.userData :=
  @relaxed_sq_tail_loses_visibility

/-- **T4:** Exact-once submission conservation (no lost, duplicated, or fabricated ops). -/
theorem claim_T4 :
    ∀ {sqG cqG : RingGeometry} {w : RAWorld sqG cqG},
      RAReach (RAWorld.init sqG cqG) w →
      w.submitted.Nodup ∧
      AbstractState.SameMultiset w.allTrackedTokens w.submitted ∧
      (w.reaped.map (·.userData)).Nodup ∧
      (∀ cqe ∈ w.reaped, cqe.userData ∈ w.submitted) :=
  @T4_no_lost_or_duplicated_submissions

/-- **T5a–T5g:** Pinned fixed-buffer DMA ownership, teardown gate, ABA rejection, and conservation. -/
theorem claim_T5d :
    ∀ (rs : RegionState),
      rs.inFlightCount = 0 ↔
        ∀ (i : Nat) (h : i < rs.states.size), isKernelOwned rs.states[i] = false :=
  @T5d_zero_inFlightCount_iff_no_kernel_slots

theorem claim_T5f :
    ∀ {α : Type} {t t' : InFlightTable α} {entry : InFlightEntry α} {tok : UInt64},
      t.complete tok = .ok (entry, t') →
      ∃ msg, t'.complete tok = .error msg :=
  @T5f_table_complete_rejects_duplicate_or_aba

theorem claim_T5g :
    ∀ (rs : RegionState),
      freeSlotCount rs + userOwnedCount rs + rs.inFlightCount = rs.states.size :=
  @T5g_slot_partition_conservation

/-- **T7:** Bounded drain termination of pinned fixed-buffer arena. -/
theorem claim_T7 :
    ∀ (rs : RegionState), rs.states.size ≤ UInt32.size →
      ∃ rs', DrainSteps rs.inFlightCount rs rs' ∧
        rs'.inFlightCount = 0 ∧
        ∀ (i : Nat) (h : i < rs'.states.size), isKernelOwned rs'.states[i] = false :=
  @T7_drain_terminates

/-- **T8a:** Multishot 1-to-many CQE stream retirement safety. -/
theorem claim_T8a :
    ∀ {s : MultishotState},
      MultishotReach MultishotState.empty s →
      s.retired.Nodup ∧
      (∀ tok, tok ∈ s.retired → tok ∉ s.activeTokens) ∧
      (∀ c ∈ s.emitted, c.token ∈ s.submitted) :=
  @T8a_multishot_safety

/-- **T8b:** Executable `InFlightTable.peek` preserves multishot liveness. -/
theorem claim_T8b :
    ∀ {α : Type} {t t1 : InFlightTable α} {entry : InFlightEntry α} {tok : UInt64},
      t.insert entry = some (tok, t1) → t1.peek tok = .ok entry :=
  @T8b_table_peek_preserves_multishot

/-- **T9a & T9b:** Linked SQE chain exact CQE count preservation & `-ECANCELED` cascade. -/
theorem claim_T9a :
    ∀ (outcomes : List Int32), (evalLinkedChain outcomes).length = outcomes.length :=
  @T9a_linked_chain_length_preserved

theorem claim_T9b :
    ∀ (pre post : List Int32) (err : Int32),
      (∀ x ∈ pre, ¬ (x < 0)) → err < 0 →
      evalLinkedChain (pre ++ err :: post) =
        pre ++ err :: List.replicate post.length negEcanceled :=
  @T9b_linked_chain_error_cascade

/-- **T10a–T10d:** Provided Buffer Ring 16-bit `UInt16` wrap-around, `bid` non-duplication, RA visibility, and negative counterexample. -/
theorem claim_T10a :
    ∀ {g : RingGeometry}, g.log2Cap ≤ 15 → ∀ {w : PBufWorld g},
      PBufReach (PBufWorld.init g) w →
      w.pbufHead ≤ w.pbufTail ∧
      w.pbufTail - w.pbufHead ≤ g.cap ∧
      pbufLiveCount16 (UInt16.ofNat w.pbufHead) (UInt16.ofNat w.pbufTail) =
        w.pbufTail - w.pbufHead :=
  @T10a_pbuf_bounded_and_wrap_safe

theorem claim_T10b :
    ∀ {g : RingGeometry}, g.log2Cap ≤ 15 → ∀ {w : PBufWorld g},
      PBufReach (PBufWorld.init g) w →
      (w.pbufTail < w.pbufHead + g.cap →
        ∀ {k : Nat}, w.pbufHead ≤ k → k < w.pbufTail →
          pbufSlot16 g (UInt16.ofNat k) ≠ pbufSlot16 g (UInt16.ofNat w.pbufTail)) ∧
      w.activeBids.Nodup ∧
      w.userHeldBids.Nodup ∧
      (∀ b ∈ w.userHeldBids, b ∉ w.activeBids) :=
  @T10b_pbuf_disjoint_slot_ownership

theorem claim_T10c :
    ∀ {g : RingGeometry} {w : PBufWorld g},
      PBufReach (PBufWorld.init g) w →
      w.pbufHead < w.kernelCachedTail →
      ∀ {desc : BufferDesc},
      (w.mem (g.slot (UInt32.ofNat w.pbufHead))).CanRead
        (w.kernelView (g.slot (UInt32.ofNat w.pbufHead))) desc →
      desc = (w.mem (g.slot (UInt32.ofNat w.pbufHead))).latestValue :=
  @T10c_pbuf_ra_descriptor_visibility

theorem claim_T10d_neg :
    let g : RingGeometry := ⟨2, by decide, by decide⟩
    let desc : BufferDesc := { addr := 0x1000, len := 2048, bid := 7 }
    let w1 := buggyRelaxedRecycle (PBufWorld.init g) desc
    let w2 : PBufWorld g := {
      w1 with
      kernelCachedTail := w1.pbufTail
      kernelView       := w1.kernelView.merge w1.tailReleaseView
    }
    w2.pbufHead < w2.kernelCachedTail ∧
    (w2.mem (g.slot (UInt32.ofNat w2.pbufHead))).CanRead
      (w2.kernelView (g.slot (UInt32.ofNat w2.pbufHead))) default ∧
    (default : BufferDesc) ≠ desc :=
  T10d_relaxed_pbuf_tail_loses_descriptor

/-- **T11a & T11b:** `SQPOLL` Dekker no-lost-wakeup theorem & unfenced negative counterexample. -/
theorem claim_T11a :
    ∀ {s : SqpollState},
      SqpollFencedReach SqpollState.init s →
      s.sqHead < s.sqTail →
      s.kPhase = .sleeping →
      s.uPhase ≠ .skippedWakeup ∧ s.needWakeup = true :=
  @T11a_sqpoll_no_lost_wakeup

theorem claim_T11b_neg :
    ∃ s, UnfencedSqpollReach {} s ∧
      s.memSqHead < s.memSqTail ∧
      s.kSleeping = true ∧
      s.uSkipped = true :=
  T11b_sqpoll_without_barrier_loses_wakeup

/-- **T12a–T12c:** Structured concurrency `Switch` exit safety, LIFO cleanups, and bounded drain termination. -/
theorem claim_T12a :
    ∀ {slotCount : Nat} {slotSize : UInt32} {m : SwitchModel},
      SwitchReach (SwitchModel.init slotCount slotSize) m →
      m.phase = .exited →
      m.pendingFibers = 0 ∧
      m.region.inFlightCount = 0 ∧
      ∀ (i : Nat) (h : i < m.region.states.size), isKernelOwned m.region.states[i] = false :=
  @T12a_switch_exit_implies_zero_live_fibers_and_buffers

theorem claim_T12b :
    ∀ {slotCount : Nat} {slotSize : UInt32} {m : SwitchModel},
      SwitchReach (SwitchModel.init slotCount slotSize) m →
      ((m.phase = .running ∨ m.phase = .draining) → m.executedCleanups = []) ∧
      (m.phase = .exited → m.executedCleanups = m.registeredHooks) :=
  @T12b_switch_cleanup_lifo_order

theorem claim_T12c :
    ∀ (m : SwitchModel),
      m.phase = .draining →
      m.region.states.size ≤ UInt32.size →
      ∃ m', SwitchReach m m' ∧
        m'.phase = .exited ∧
        m'.pendingFibers = 0 ∧
        m'.region.inFlightCount = 0 :=
  @T12c_switch_bounded_drain_termination

/-- **Capstone Composition Claim:** End-to-end executable `CoreEngine` + `RegionState` + `RAExecM`
    safety uniting strict cursor checking, `SQPOLL` Dekker fence ordering, T1, T2, T4, T5d/g, and T7. -/
theorem claim_EndToEnd_system_safety :
    ∀ {α : Type} {sqG cqG : RingGeometry}
      {slotCount : Nat} {slotSize : UInt32} {sqpoll : Bool}
      {sys : SystemState α sqG cqG},
      slotCount ≤ UInt32.size →
      SystemReach sqpoll (SystemState.init α sqG cqG slotCount slotSize) sys →
      sys.exec.faulted = false ∧
      (sqpoll = true → sys.exec.fencedSincePublish = true ∧ sys.exec.flagsLoadedUnfenced = false) ∧
      (RingGeometry.liveCount sys.exec.world.concreteSqHead sys.exec.world.concreteSqTail =
         sys.exec.world.sqPublishedTail - sys.exec.world.sqHead ∧
       sys.exec.world.sqPublishedTail - sys.exec.world.sqHead ≤ sqG.cap ∧
       RingGeometry.liveCount sys.exec.world.concreteCqHead sys.exec.world.concreteCqTail =
         sys.exec.world.cqTail - sys.exec.world.cqHead ∧
       sys.exec.world.cqTail - sys.exec.world.cqHead ≤ cqG.cap) ∧
      (∀ s : Fin sqG.cap, ¬ (UserOwnsSqSlot sys.exec.world s ∧ KernelOwnsSqSlot sys.exec.world s)) ∧
      (∀ s : Fin cqG.cap, ¬ (KernelOwnsCqSlot sys.exec.world s ∧ UserOwnsCqSlot sys.exec.world s)) ∧
      (sys.exec.world.submitted.Nodup ∧
       AbstractState.SameMultiset sys.exec.world.allTrackedTokens sys.exec.world.submitted ∧
       (sys.exec.world.reaped.map (·.userData)).Nodup ∧
       (∀ cqe ∈ sys.exec.world.reaped, cqe.userData ∈ sys.exec.world.submitted)) ∧
      (freeSlotCount sys.region + userOwnedCount sys.region + sys.region.inFlightCount = sys.region.states.size) ∧
      (sys.region.inFlightCount = 0 ↔
         ∀ (i : Nat) (h : i < sys.region.states.size), isKernelOwned sys.region.states[i] = false) ∧
      (∃ rClean, DrainSteps sys.region.inFlightCount sys.region rClean ∧
         rClean.inFlightCount = 0 ∧
         ∀ (i : Nat) (h : i < rClean.states.size), isKernelOwned rClean.states[i] = false) :=
  @EndToEnd_system_safety

/-- **ExecBridge Negative Sanity Checks:** Strict cursor check and `SQPOLL` Dekker fence-order
    monitor both reject broken instruction sequences (proving neither check is vacuous). -/
theorem claim_execBridge_neg :
    (∀ (sqG cqG : RingGeometry) (sqe : RawSqe),
      ((RingMem.writeSqe (m := RAExecM sqG cqG) 1 sqe).run (RAExecState.init sqG cqG)).2.faulted = true) ∧
    (∀ (sqG cqG : RingGeometry),
      let act : RAExecM sqG cqG UInt32 := do
        RingMem.storeSqTailRelease 0
        let fl ← RingMem.loadSqFlagsAcquire
        RingMem.fullFence
        return fl
      (act.run (RAExecState.init sqG cqG)).2.flagsLoadedUnfenced = true) :=
  ⟨raExec_rejects_bad_sqe_slot, raExec_detects_unfenced_sq_flags_load⟩

/-- **Non-Vacuity Witnesses:** All six LTS models admit concrete non-trivial reachable traces. -/
theorem claim_witnesses :
    (let g : RingGeometry := ⟨2, by decide, by decide⟩
     ∃ w : RAWorld g g, RAReach (RAWorld.init g g) w ∧ w.reaped = [{ userData := 42, res := 0, flags := 0 }]) ∧
    (let g : RingGeometry := ⟨2, by decide, by decide⟩
     ∃ sys : SystemState Unit g g, SystemReach true (SystemState.init Unit g g 2 4096) sys ∧
       sys.exec.world.reaped.length = 1 ∧ sys.region.inFlightCount = 0 ∧
       sys.exec.faulted = false ∧ sys.exec.fencedSincePublish = true) ∧
    (∃ s : MultishotState, MultishotReach MultishotState.empty s ∧
       s.emitted = [⟨99, false⟩, ⟨99, true⟩, ⟨99, true⟩] ∧ s.retired = [99]) ∧
    (let g : RingGeometry := ⟨2, by decide, by decide⟩
     ∃ w : PBufWorld g, PBufReach (PBufWorld.init g) w ∧
       w.pbufHead = 1 ∧ w.pbufTail = 2 ∧ w.activeBids = [7] ∧ w.userHeldBids = []) ∧
    (∃ s : SqpollState, SqpollFencedReach SqpollState.init s ∧
       s.sqHead = 1 ∧ s.sqTail = 1 ∧ s.kPhase = .polling ∧ s.uPhase = .idle) ∧
    (∃ m : SwitchModel, SwitchReach (SwitchModel.init 2 4096) m ∧
       m.phase = .exited ∧ m.executedCleanups = [2, 1] ∧
       m.pendingFibers = 0 ∧ m.region.inFlightCount = 0) :=
  ⟨witness_raReach_roundtrip,
   witness_systemReach_sqpoll_roundtrip,
   witness_multishotReach_stream,
   witness_pbufReach_register_consume_recycle,
   witness_sqpollFencedReach_sleep_wakeup,
   witness_switchReach_full_lifecycle⟩

end Uring.Spec.Claims
