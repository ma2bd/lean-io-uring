import Uring.Spec.DaemonWalBridge
import Uring.Daemon.Reactor

/-!
# End-to-End Unified `io_uring` Network + WAL Reactor Safety (`Uring/Spec/DaemonReactorBridge.lean`)

Composes `lean-io-uring`'s Release-Acquire weak-memory capstone (`Uring.Spec.EndToEnd_system_safety`)
directly with the reusable pure Layer 2 reactor `Uring.Daemon.Reactor` across **both** isolated
DMA slabs (`walRegion` registered via `IORING_REGISTER_BUFFERS`, and `txRegion` for socket TX /
connect / timeout / signalfd) on a single unified `CoreEngine ReactorOpTag`.

Key proved properties (zero `sorry`, standard axioms only, zero `Uring.FFI` imports):
1. **Structural WAL anti-starvation (`allocTxSlot_preserves_walRegion`, `submitSendNoSignal_preserves_walRegion`,
   `peerBgid_ne_clientBgid`):** Client TX allocation and `IORING_OP_SEND (MSG_NOSIGNAL)` never modify
   `walRegion`; peer (`bgid = 0`) and client (`bgid = 1`) provided buffer rings are disjoint.
2. **Bounded `recvMultishot` backpressure (`connBackpressure_pauses_at_highWater`,
   `connBackpressure_resumes_below_lowWater`).**
3. **Overlapped WAL pipeline guards (`submitLinkedWalBatch_rejects_second_inflight`,
   `submitLinkedWalBatch_rejects_poisoned`, `walPipeline_fsync_eio_poisons`).**
4. **Coupled weak-memory + dual-slab safety (`ReactorSystemInv` & `uringReactor_unified_safety`):**
   Every unified reactor operation (`allocWalSlot`, `allocTxSlot`, `submitAcceptMultishot`,
   `submitRecvMultishot`, `submitSendNoSignal`, `submitConnectPeer`, `submitTickTimeout`,
   `submitSignalRead`, `submitCloseFd`, `submitLinkedWalBatch`, `flushTick`, `reapOneEvent`,
   `reapOneEventLinear`, `reapTickLoop`) preserves `SystemInv false` on `(engine, walRegion, exec)`
   AND `RegionInv txRegion` — inheriting all 7 theorems of `Uring.Spec.EndToEnd_system_safety` plus
   dual-slab `T5d/T5g/T7`.
5. **Kernel-checked non-vacuity witnesses (`nonvac_uringReactor_unified_tick` &
   `nonvac_uringReactor_unified_roundtrip`):**
   Exhibits a concrete single-ring tick simultaneously flushing a `MSG_NOSIGNAL` client `send`
   (`txRegion`) AND a linked `WRITE_FIXED (IOSQE_IO_LINK)` + `FSYNC (FsyncFlags.datasync)`
   (`walRegion`) in **one** `flushTick`, followed by weak-memory kernel `RAStep` execution and
   Perceus-linear `reapTickLoop` draining all 3 CQEs back to clean teardown!
-/

namespace Uring.Spec.Daemon

open Uring Uring.Spec Uring.Daemon.Reactor

/-! ### 1. Anti-Starvation, Buffer-Group Isolation, Backpressure & Pipeline Invariants -/

/-- Peer (`bgid = 0`) and client (`bgid = 1`) provided buffer rings are strictly disjoint. -/
theorem peerBgid_ne_clientBgid : peerBgid ≠ clientBgid := by decide

/-- Allocating a network/timer/signal TX DMA slot never touches the WAL DMA slab. -/
theorem allocTxSlot_preserves_walRegion {st st' : UringReactorState} {slot : SlotId}
    (h : st.allocTxSlot = .ok (slot, st')) :
    st'.walRegion = st.walRegion := by
  unfold UringReactorState.allocTxSlot at h
  cases hA : st.txRegion.alloc with
  | none => simp [hA] at h
  | some p =>
    simp [hA] at h
    rcases h with ⟨_, rfl⟩
    rfl

/-- Submitting `IORING_OP_SEND` (`MSG_NOSIGNAL`) never touches the WAL DMA slab. -/
theorem submitSendNoSignal_preserves_walRegion {sqG cqG : RingGeometry}
    {st st' : UringReactorState} {isPeer : Bool} {connId : UInt64} {fd : Int32}
    {slot : SlotId} {slotAddr : UInt64} {len : UInt32} {tok : UInt64}
    {exec exec' : RAExecState sqG cqG}
    (h : (st.submitSendNoSignal (m := RAExecM sqG cqG) isPeer connId fd slot slotAddr len).run exec =
         (.ok (tok, st'), exec')) :
    st'.walRegion = st.walRegion := by
  unfold UringReactorState.submitSendNoSignal at h
  simp only [bind, StateT.bind, Bind.bind, pure, StateT.run] at h
  cases hS : (st.engine.submitOp (m := RAExecM sqG cqG)
      (.send fd slotAddr len MsgFlags.nosignal) (.sendSock isPeer connId fd slot) (some slot) SqeFlags.none) exec with
  | mk r1 ex1 =>
    rw [hS] at h
    cases r1 with
    | error e => simp [StateT.pure, Pure.pure] at h; cases h
    | ok p1 =>
      rcases p1 with ⟨t1, eng1⟩
      dsimp only at h
      cases hM : st.txRegion.markInFlight slot t1 with
      | error e => simp [hM, StateT.pure, Pure.pure] at h; cases h
      | ok reg' =>
        simp [hM, StateT.pure, Pure.pure] at h
        rcases h with ⟨⟨_, rfl⟩, _⟩
        rfl

/-- Receiving bytes past `highWater` sets `paused = true` and disables `needsRearm`. -/
theorem connBackpressure_pauses_at_highWater (bp : ConnBackpressure) (n : Nat) (hasMore : Bool)
    (hOver : bp.bufferedBytes + n ≥ bp.highWater) :
    (bp.onRecv n hasMore).paused = true ∧ (bp.onRecv n hasMore).needsRearm = false := by
  simp [ConnBackpressure.onRecv, ConnBackpressure.needsRearm, hOver]

/-- Draining a non-armed connection to or below `lowWater` clears `paused` and enables `needsRearm`. -/
theorem connBackpressure_resumes_below_lowWater (bp : ConnBackpressure) (n : Nat)
    (hNotArmed : bp.recvArmed = false) (hLow : bp.bufferedBytes - n ≤ bp.lowWater) :
    (bp.onDrain n).paused = false ∧ (bp.onDrain n).needsRearm = true := by
  simp [ConnBackpressure.onDrain, ConnBackpressure.needsRearm, hNotArmed, hLow]

/-- Overlapped WAL pipeline enforces **at most 1** linked `WRITE_FIXED → FSYNC` chain in flight. -/
theorem submitLinkedWalBatch_rejects_second_inflight {m : Type → Type} [Monad m] [RingMem m]
    (st : UringReactorState) (b : InFlightWalBatch) (hBusy : st.wal.inFlight? = some b)
    (hHealthy : st.wal.poisoned? = none)
    (walFd : Int32) (slot : SlotId) (slotAddr : UInt64) (batchBytes : UInt32)
    (offset : UInt64) (reqIds : List UInt64) (sync : Bool) :
    st.submitLinkedWalBatch (m := m) walFd slot slotAddr batchBytes offset reqIds sync =
      pure (.error "UringReactor: WAL linked chain already in flight (max 1)") := by
  unfold UringReactorState.submitLinkedWalBatch
  simp [hHealthy, hBusy]

/-- Once poisoned, `submitLinkedWalBatch` permanently refuses new WAL submissions. -/
theorem submitLinkedWalBatch_rejects_poisoned {m : Type → Type} [Monad m] [RingMem m]
    (st : UringReactorState) (reason : String) (hPois : st.wal.poisoned? = some reason)
    (walFd : Int32) (slot : SlotId) (slotAddr : UInt64) (batchBytes : UInt32)
    (offset : UInt64) (reqIds : List UInt64) (sync : Bool) :
    st.submitLinkedWalBatch (m := m) walFd slot slotAddr batchBytes offset reqIds sync =
      pure (.error "UringReactor: WAL pipeline is poisoned (fail-closed)") := by
  unfold UringReactorState.submitLinkedWalBatch
  simp [hPois]

/-- A negative `fsync` CQE `errno` (e.g. `-EIO = -5`) after `writeFixed` immediately transitions
`WalPipelineState` to `.ioFailed`, clears `inFlight?`, and sets sticky `poisoned? = some reason`. -/
theorem walPipeline_fsync_eio_poisons
    (wp : WalPipelineState) (b : InFlightWalBatch) (fTok : UInt64) (fRes : Int32)
    (hIn : wp.inFlight? = some b) (hF : b.fsyncTok? = some fTok)
    (hNe : fTok ≠ b.writeTok)
    (hW : b.writeRes? = some b.expectedBytes.toInt32)
    (hWNonNeg : ¬ b.expectedBytes.toInt32 < 0)
    (hNeg : fRes < 0) :
    ∃ reason wp',
      wp.onWalCqe fTok fRes = (.ioFailed b.batchId reason, wp') ∧
      wp'.poisoned? = some reason ∧
      wp'.inFlight? = none := by
  have hNeB : (fTok == b.writeTok) = false := beq_false_of_ne hNe
  cases hPois : wp.poisoned? with
  | none =>
    refine ⟨s!"WAL batch {b.batchId} fsync errno={fRes}",
            { wp with inFlight? := none, poisoned? := some s!"WAL batch {b.batchId} fsync errno={fRes}" },
            ?_, rfl, rfl⟩
    unfold WalPipelineState.onWalCqe
    simp [hIn, hNeB, hF, hPois, hW, hWNonNeg, hNeg]
  | some prevReason =>
    refine ⟨prevReason, { wp with inFlight? := none }, ?_, hPois, rfl⟩
    unfold WalPipelineState.onWalCqe
    simp [hIn, hNeB, hF, hPois, hW]

/-- An unrecognized CQE token delivered to `WalPipelineState.onWalCqe` fails closed with `.ioFailed`
and poisons `wp` rather than silently returning `.stillPending`. -/
theorem walPipeline_unrecognized_token_poisons
    (wp : WalPipelineState) (b : InFlightWalBatch) (tok : UInt64) (res : Int32)
    (hIn : wp.inFlight? = some b)
    (hNeW : tok ≠ b.writeTok) (hNeF : b.fsyncTok? ≠ some tok) :
    ∃ reason wp',
      wp.onWalCqe tok res = (.ioFailed b.batchId reason, wp') ∧
      wp'.poisoned?.isSome = true := by
  refine ⟨s!"WAL batch {b.batchId}: unexpected CQE token={tok}",
          { wp with poisoned? := wp.poisoned?.orElse fun _ => some s!"WAL batch {b.batchId}: unexpected CQE token={tok}" },
          ?_, ?_⟩
  · unfold WalPipelineState.onWalCqe
    simp [hIn, hNeW, hNeF]
  · cases wp.poisoned? <;> rfl

/-- Once `WalPipelineState` is poisoned, `onWalCqe` never clears `poisoned?` and never commits. -/
theorem walPipeline_poisoned_sticky
    (wp : WalPipelineState) (prev : String) (tok : UInt64) (res : Int32)
    (hPois : wp.poisoned? = some prev) :
    (wp.onWalCqe tok res).2.poisoned? = some prev ∧
    ∀ bid w reqs, (wp.onWalCqe tok res).1 ≠ .committed bid w reqs := by
  unfold WalPipelineState.onWalCqe
  cases wp.inFlight? with
  | none =>
    simp [hPois]
  | some b =>
    dsimp only
    split
    · simp [hPois]
    · split <;> (simp only [hPois]; split <;> simp)

/-! ### 2. Coupled Weak-Memory + Dual-Slab Invariant (`ReactorSystemInv`) -/

/-- Project `UringReactorState` + `RAExecState` onto `Uring.Spec.SystemState` over `walRegion`. -/
@[inline] def reactorToSystem {sqG cqG : RingGeometry}
    (st : UringReactorState) (exec : RAExecState sqG cqG) :
    SystemState ReactorOpTag sqG cqG :=
  { engine := st.engine, region := st.walRegion, exec := exec }

/-- Master invariant for the unified network + WAL reactor:
1. `SystemInv false` over `(st.engine, st.walRegion, exec)` (weak-memory `RAReach`, zero `RingMem`
   cursor faults, `RingSync`, `RegionInv walRegion`, `TableInv`, `TableFreshBound`); and
2. Independent `RegionInv st.txRegion` on the network/timer/signal DMA slab. -/
structure ReactorSystemInv {sqG cqG : RingGeometry}
    (st : UringReactorState) (exec : RAExecState sqG cqG) : Prop where
  /-- Full `Uring.Spec.SystemInv` on the unified ring + registered WAL DMA slab. -/
  sysInv   : SystemInv false (reactorToSystem st exec)
  /-- Independent `RegionInv` on the isolated TX / timer / signalfd DMA slab. -/
  txRegInv : RegionInv st.txRegion

/-- Initial unified reactor state satisfies `ReactorSystemInv`. -/
theorem ReactorSystemInv.init (sqG cqG : RingGeometry) (walSlots txSlots : Nat)
    (walSlotSize txSlotSize : UInt32)
    (hWalBound : walSlots ≤ UInt32.size) (hTxBound : txSlots ≤ UInt32.size) :
    let (st, exec') := (UringReactorState.init (m := RAExecM sqG cqG) walSlots txSlots walSlotSize txSlotSize true).run
      (RAExecState.init sqG cqG)
    ReactorSystemInv st exec' := by
  have hS := SystemInv.init (α := ReactorOpTag) sqG cqG walSlots walSlotSize false hWalBound
  unfold UringReactorState.init
  unfold SystemState.init at hS
  simp only [bind, StateT.bind, pure, StateT.pure, StateT.run] at hS ⊢
  cases hC : (CoreEngine.init (α := ReactorOpTag) (m := RAExecM sqG cqG)) (RAExecState.init sqG cqG) with
  | mk eng exec' =>
    rw [hC] at hS
    exact ⟨hS, RegionInv.init txSlots txSlotSize false hTxBound⟩

/-- Helper: `CoreEngine.submitOp` preserves `SystemInv false` over `(engine, walRegion, exec)`. -/
private theorem reactor_submitOp_preserves_inv {sqG cqG : RingGeometry}
    {eng eng' : CoreEngine ReactorOpTag} {walReg : RegionState}
    {exec exec' : RAExecState sqG cqG}
    {op : CoreOp} {tag : ReactorOpTag} {bufSlot : Option SlotId} {sqeFlags : UInt8}
    {tok : UInt64}
    (hSys : SystemInv false { engine := eng, region := walReg, exec := exec })
    (hRun : (eng.submitOp (m := RAExecM sqG cqG) op tag bufSlot sqeFlags).run exec =
            (.ok (tok, eng'), exec')) :
    SystemInv false { engine := eng', region := walReg, exec := exec' } := by
  obtain ⟨hR, hNF, _, _, hSync', _, _, hTInv', hTFresh', _⟩ :=
    exec_coreEngine_submitOp_refines hSys.worldReach.inv hSys.ringSync
      hSys.noFault hSys.tableInv hSys.tableFresh hRun
  exact ⟨hSys.worldReach.trans hR, hNF, (fun h => nomatch h), (fun h => nomatch h),
         hSync', hSys.regionInv, hTInv', hTFresh'⟩

/-- `allocWalSlot` preserves `ReactorSystemInv`. -/
theorem reactor_allocWalSlot_preserves_inv {sqG cqG : RingGeometry}
    {st st' : UringReactorState} {exec : RAExecState sqG cqG} {slot : SlotId}
    (hInv : ReactorSystemInv st exec) (h : st.allocWalSlot = .ok (slot, st')) :
    ReactorSystemInv st' exec := by
  unfold UringReactorState.allocWalSlot at h
  cases hA : st.walRegion.alloc with
  | none => simp [hA] at h
  | some p =>
    simp [hA] at h
    rcases h with ⟨rfl, rfl⟩
    exact ⟨(SystemStep.allocBuf hA).preserves_inv hInv.sysInv, hInv.txRegInv⟩

/-- `allocTxSlot` preserves `ReactorSystemInv` (touching only `txRegion`). -/
theorem reactor_allocTxSlot_preserves_inv {sqG cqG : RingGeometry}
    {st st' : UringReactorState} {exec : RAExecState sqG cqG} {slot : SlotId}
    (hInv : ReactorSystemInv st exec) (h : st.allocTxSlot = .ok (slot, st')) :
    ReactorSystemInv st' exec := by
  unfold UringReactorState.allocTxSlot at h
  cases hA : st.txRegion.alloc with
  | none => simp [hA] at h
  | some p =>
    simp [hA] at h
    rcases h with ⟨rfl, rfl⟩
    exact ⟨hInv.sysInv, (hInv.txRegInv.alloc hA).1⟩

/-- `releaseWalSlot` preserves `ReactorSystemInv`. -/
theorem reactor_releaseWalSlot_preserves_inv {sqG cqG : RingGeometry}
    {st st' : UringReactorState} {exec : RAExecState sqG cqG} {slot : SlotId}
    (hInv : ReactorSystemInv st exec) (h : st.releaseWalSlot slot = .ok st') :
    ReactorSystemInv st' exec := by
  unfold UringReactorState.releaseWalSlot at h
  cases hR : st.walRegion.release slot with
  | error e => simp [hR, Except.map] at h
  | ok reg' =>
    simp [hR, Except.map] at h
    cases h
    exact ⟨(SystemStep.releaseBuf hR).preserves_inv hInv.sysInv, hInv.txRegInv⟩

/-- `releaseTxSlot` preserves `ReactorSystemInv` (touching only `txRegion`). -/
theorem reactor_releaseTxSlot_preserves_inv {sqG cqG : RingGeometry}
    {st st' : UringReactorState} {exec : RAExecState sqG cqG} {slot : SlotId}
    (hInv : ReactorSystemInv st exec) (h : st.releaseTxSlot slot = .ok st') :
    ReactorSystemInv st' exec := by
  unfold UringReactorState.releaseTxSlot at h
  cases hR : st.txRegion.release slot with
  | error e => simp [hR, Except.map] at h
  | ok reg' =>
    simp [hR, Except.map] at h
    cases h
    exact ⟨hInv.sysInv, hInv.txRegInv.release hR⟩

/-- `submitAcceptMultishot` preserves `ReactorSystemInv`. -/
theorem reactor_submitAcceptMultishot_preserves_inv {sqG cqG : RingGeometry}
    {st st' : UringReactorState} {exec exec' : RAExecState sqG cqG}
    {listenFd : Int32} {isPeer : Bool} {tok : UInt64}
    (hInv : ReactorSystemInv st exec)
    (h : (st.submitAcceptMultishot (m := RAExecM sqG cqG) listenFd isPeer).run exec =
         (.ok (tok, st'), exec')) :
    ReactorSystemInv st' exec' := by
  unfold UringReactorState.submitAcceptMultishot at h
  simp only [bind, StateT.bind, Bind.bind, pure, StateT.run] at h
  cases hS : (st.engine.submitOp (m := RAExecM sqG cqG)
      (.accept listenFd 0 AcceptFlags.multishot.toUInt16)
      (if isPeer then .acceptPeer else .acceptClient) none SqeFlags.none) exec with
  | mk r1 ex1 =>
    rw [hS] at h
    cases r1 with
    | error e => simp [StateT.pure, Pure.pure] at h; cases h
    | ok p1 =>
      rcases p1 with ⟨t1, eng1⟩
      simp only [StateT.pure, Pure.pure] at h
      rcases Prod.mk.inj h with ⟨hOk, rfl⟩
      rcases Prod.mk.inj (Except.ok.inj hOk) with ⟨_, rfl⟩
      exact ⟨reactor_submitOp_preserves_inv hInv.sysInv hS, hInv.txRegInv⟩

/-- `submitRecvMultishot` preserves `ReactorSystemInv`. -/
theorem reactor_submitRecvMultishot_preserves_inv {sqG cqG : RingGeometry}
    {st st' : UringReactorState} {exec exec' : RAExecState sqG cqG}
    {isPeer : Bool} {connId : UInt64} {fd : Int32} {tok : UInt64}
    (hInv : ReactorSystemInv st exec)
    (h : (st.submitRecvMultishot (m := RAExecM sqG cqG) isPeer connId fd).run exec =
         (.ok (tok, st'), exec')) :
    ReactorSystemInv st' exec' := by
  unfold UringReactorState.submitRecvMultishot at h
  simp only [bind, StateT.bind, Bind.bind, pure, StateT.run] at h
  cases hS : (st.engine.submitOp (m := RAExecM sqG cqG)
      (.recvMultishot fd (if isPeer then peerBgid else clientBgid) 0)
      (if isPeer then .recvPeer connId fd else .recvClient connId fd) none SqeFlags.none) exec with
  | mk r1 ex1 =>
    rw [hS] at h
    cases r1 with
    | error e => simp only [StateT.pure, Pure.pure] at h; cases h
    | ok p1 =>
      rcases p1 with ⟨t1, eng1⟩
      simp only [StateT.pure, Pure.pure] at h
      rcases Prod.mk.inj h with ⟨hOk, rfl⟩
      rcases Prod.mk.inj (Except.ok.inj hOk) with ⟨_, rfl⟩
      exact ⟨reactor_submitOp_preserves_inv hInv.sysInv hS, hInv.txRegInv⟩

/-- `submitSendNoSignal` (`MSG_NOSIGNAL` from `txRegion`) preserves `ReactorSystemInv`. -/
theorem reactor_submitSendNoSignal_preserves_inv {sqG cqG : RingGeometry}
    {st st' : UringReactorState} {exec exec' : RAExecState sqG cqG}
    {isPeer : Bool} {connId : UInt64} {fd : Int32} {slot : SlotId} {slotAddr : UInt64}
    {len : UInt32} {tok : UInt64}
    (hInv : ReactorSystemInv st exec)
    (h : (st.submitSendNoSignal (m := RAExecM sqG cqG) isPeer connId fd slot slotAddr len).run exec =
         (.ok (tok, st'), exec')) :
    ReactorSystemInv st' exec' := by
  unfold UringReactorState.submitSendNoSignal at h
  simp only [bind, StateT.bind, Bind.bind, pure, StateT.run] at h
  cases hS : (st.engine.submitOp (m := RAExecM sqG cqG)
      (.send fd slotAddr len MsgFlags.nosignal) (.sendSock isPeer connId fd slot) (some slot) SqeFlags.none) exec with
  | mk r1 ex1 =>
    rw [hS] at h
    cases r1 with
    | error e => simp only [StateT.pure, Pure.pure] at h; cases h
    | ok p1 =>
      rcases p1 with ⟨t1, eng1⟩
      dsimp only at h
      cases hM : st.txRegion.markInFlight slot t1 with
      | error e => simp only [hM, StateT.pure, Pure.pure] at h; cases h
      | ok reg' =>
        simp only [hM, StateT.pure, Pure.pure] at h
        rcases Prod.mk.inj h with ⟨hOk, rfl⟩
        rcases Prod.mk.inj (Except.ok.inj hOk) with ⟨_, rfl⟩
        exact ⟨reactor_submitOp_preserves_inv hInv.sysInv hS, hInv.txRegInv.markInFlight hM⟩

/-- `submitTickTimeout` (`IORING_OP_TIMEOUT` from `txRegion`) preserves `ReactorSystemInv`. -/
theorem reactor_submitTickTimeout_preserves_inv {sqG cqG : RingGeometry}
    {st st' : UringReactorState} {exec exec' : RAExecState sqG cqG}
    {slot : SlotId} {tsAddr : UInt64} {tok : UInt64}
    (hInv : ReactorSystemInv st exec)
    (h : (st.submitTickTimeout (m := RAExecM sqG cqG) slot tsAddr).run exec =
         (.ok (tok, st'), exec')) :
    ReactorSystemInv st' exec' := by
  unfold UringReactorState.submitTickTimeout at h
  simp only [bind, StateT.bind, Bind.bind, pure, StateT.run] at h
  cases hS : (st.engine.submitOp (m := RAExecM sqG cqG)
      (.timeout tsAddr 0 0) (.tickTimeout slot) (some slot) SqeFlags.none) exec with
  | mk r1 ex1 =>
    rw [hS] at h
    cases r1 with
    | error e => simp only [StateT.pure, Pure.pure] at h; cases h
    | ok p1 =>
      rcases p1 with ⟨t1, eng1⟩
      dsimp only at h
      cases hM : st.txRegion.markInFlight slot t1 with
      | error e => simp only [hM, StateT.pure, Pure.pure] at h; cases h
      | ok reg' =>
        simp only [hM, StateT.pure, Pure.pure] at h
        rcases Prod.mk.inj h with ⟨hOk, rfl⟩
        rcases Prod.mk.inj (Except.ok.inj hOk) with ⟨_, rfl⟩
        exact ⟨reactor_submitOp_preserves_inv hInv.sysInv hS, hInv.txRegInv.markInFlight hM⟩

/-- `submitSignalRead` (`SIGTERM`/`SIGINT` `IORING_OP_READ` from `txRegion`) preserves `ReactorSystemInv`. -/
theorem reactor_submitSignalRead_preserves_inv {sqG cqG : RingGeometry}
    {st st' : UringReactorState} {exec exec' : RAExecState sqG cqG}
    {sigFd : Int32} {slot : SlotId} {bufAddr : UInt64} {tok : UInt64}
    (hInv : ReactorSystemInv st exec)
    (h : (st.submitSignalRead (m := RAExecM sqG cqG) sigFd slot bufAddr).run exec =
         (.ok (tok, st'), exec')) :
    ReactorSystemInv st' exec' := by
  unfold UringReactorState.submitSignalRead at h
  simp only [bind, StateT.bind, Bind.bind, pure, StateT.run] at h
  cases hS : (st.engine.submitOp (m := RAExecM sqG cqG)
      (.read sigFd bufAddr 128 0) (.signalRead slot) (some slot) SqeFlags.none) exec with
  | mk r1 ex1 =>
    rw [hS] at h
    cases r1 with
    | error e => simp only [StateT.pure, Pure.pure] at h; cases h
    | ok p1 =>
      rcases p1 with ⟨t1, eng1⟩
      dsimp only at h
      cases hM : st.txRegion.markInFlight slot t1 with
      | error e => simp only [hM, StateT.pure, Pure.pure] at h; cases h
      | ok reg' =>
        simp only [hM, StateT.pure, Pure.pure] at h
        rcases Prod.mk.inj h with ⟨hOk, rfl⟩
        rcases Prod.mk.inj (Except.ok.inj hOk) with ⟨_, rfl⟩
        exact ⟨reactor_submitOp_preserves_inv hInv.sysInv hS, hInv.txRegInv.markInFlight hM⟩

/-- `submitWakeRead` (external `eventfd` `IORING_OP_READ` from `txRegion`) preserves `ReactorSystemInv`. -/
theorem reactor_submitWakeRead_preserves_inv {sqG cqG : RingGeometry}
    {st st' : UringReactorState} {exec exec' : RAExecState sqG cqG}
    {wakeFd : Int32} {slot : SlotId} {bufAddr : UInt64} {tok : UInt64}
    (hInv : ReactorSystemInv st exec)
    (h : (st.submitWakeRead (m := RAExecM sqG cqG) wakeFd slot bufAddr).run exec =
         (.ok (tok, st'), exec')) :
    ReactorSystemInv st' exec' := by
  unfold UringReactorState.submitWakeRead at h
  simp only [bind, StateT.bind, Bind.bind, pure, StateT.run] at h
  cases hS : (st.engine.submitOp (m := RAExecM sqG cqG)
      (.read wakeFd bufAddr 8 0) (.wakeRead slot) (some slot) SqeFlags.none) exec with
  | mk r1 ex1 =>
    rw [hS] at h
    cases r1 with
    | error e => simp only [StateT.pure, Pure.pure] at h; cases h
    | ok p1 =>
      rcases p1 with ⟨t1, eng1⟩
      dsimp only at h
      cases hM : st.txRegion.markInFlight slot t1 with
      | error e => simp only [hM, StateT.pure, Pure.pure] at h; cases h
      | ok reg' =>
        simp only [hM, StateT.pure, Pure.pure] at h
        rcases Prod.mk.inj h with ⟨hOk, rfl⟩
        rcases Prod.mk.inj (Except.ok.inj hOk) with ⟨_, rfl⟩
        exact ⟨reactor_submitOp_preserves_inv hInv.sysInv hS, hInv.txRegInv.markInFlight hM⟩

/-- `submitConnectPeer` (`IORING_OP_CONNECT` using `txRegion`) preserves `ReactorSystemInv`. -/
theorem reactor_submitConnectPeer_preserves_inv {sqG cqG : RingGeometry}
    {st st' : UringReactorState} {exec exec' : RAExecState sqG cqG}
    {peerId : UInt64} {fd : Int32} {slot : SlotId} {sockaddrAddr : UInt64} {sockaddrLen : UInt32}
    {tok : UInt64}
    (hInv : ReactorSystemInv st exec)
    (h : (st.submitConnectPeer (m := RAExecM sqG cqG) peerId fd slot sockaddrAddr sockaddrLen).run exec =
         (.ok (tok, st'), exec')) :
    ReactorSystemInv st' exec' := by
  unfold UringReactorState.submitConnectPeer at h
  simp only [bind, StateT.bind, Bind.bind, pure, StateT.run] at h
  cases hS : (st.engine.submitOp (m := RAExecM sqG cqG)
      (.connect fd sockaddrAddr sockaddrLen) (.connectPeer peerId fd slot) (some slot) SqeFlags.none) exec with
  | mk r1 ex1 =>
    rw [hS] at h
    cases r1 with
    | error e => simp only [StateT.pure, Pure.pure] at h; cases h
    | ok p1 =>
      rcases p1 with ⟨t1, eng1⟩
      dsimp only at h
      cases hM : st.txRegion.markInFlight slot t1 with
      | error e => simp only [hM, StateT.pure, Pure.pure] at h; cases h
      | ok reg' =>
        simp only [hM, StateT.pure, Pure.pure] at h
        rcases Prod.mk.inj h with ⟨hOk, rfl⟩
        rcases Prod.mk.inj (Except.ok.inj hOk) with ⟨_, rfl⟩
        exact ⟨reactor_submitOp_preserves_inv hInv.sysInv hS, hInv.txRegInv.markInFlight hM⟩

/-- `submitCloseFd` (`IORING_OP_CLOSE`) preserves `ReactorSystemInv`. -/
theorem reactor_submitCloseFd_preserves_inv {sqG cqG : RingGeometry}
    {st st' : UringReactorState} {exec exec' : RAExecState sqG cqG}
    {fd : Int32} {tok : UInt64}
    (hInv : ReactorSystemInv st exec)
    (h : (st.submitCloseFd (m := RAExecM sqG cqG) fd).run exec = (.ok (tok, st'), exec')) :
    ReactorSystemInv st' exec' := by
  unfold UringReactorState.submitCloseFd at h
  simp only [bind, StateT.bind, Bind.bind, pure, StateT.run] at h
  cases hS : (st.engine.submitOp (m := RAExecM sqG cqG)
      (.close fd) (.closeFd fd) none SqeFlags.none) exec with
  | mk r1 ex1 =>
    rw [hS] at h
    cases r1 with
    | error e => simp only [StateT.pure, Pure.pure] at h; cases h
    | ok p1 =>
      rcases p1 with ⟨t1, eng1⟩
      simp only [StateT.pure, Pure.pure] at h
      rcases Prod.mk.inj h with ⟨hOk, rfl⟩
      rcases Prod.mk.inj (Except.ok.inj hOk) with ⟨_, rfl⟩
      exact ⟨reactor_submitOp_preserves_inv hInv.sysInv hS, hInv.txRegInv⟩

/-- `submitLinkedWalBatch` (linked `WRITE_FIXED [IOSQE_IO_LINK]` + `FSYNC [FsyncFlags.datasync]`
on `walRegion`) preserves `ReactorSystemInv`. -/
theorem reactor_submitLinkedWalBatch_preserves_inv {sqG cqG : RingGeometry}
    {st st' : UringReactorState} {exec exec' : RAExecState sqG cqG}
    {walFd : Int32} {slot : SlotId} {slotAddr : UInt64} {batchBytes : UInt32}
    {offset : UInt64} {reqIds : List UInt64} {sync : Bool} {bid : UInt64}
    (hInv : ReactorSystemInv st exec)
    (h : (st.submitLinkedWalBatch (m := RAExecM sqG cqG) walFd slot slotAddr batchBytes offset reqIds sync).run exec =
         (.ok (bid, st'), exec')) :
    ReactorSystemInv st' exec' := by
  unfold UringReactorState.submitLinkedWalBatch at h
  simp only [bind, Bind.bind, pure, StateT.run] at h
  split at h
  · simp only [StateT.pure, Pure.pure] at h; cases h
  · split at h
    · simp only [StateT.pure, Pure.pure] at h; cases h
    · simp only [StateT.bind, Bind.bind] at h
      cases hS1 : (st.engine.submitOp (m := RAExecM sqG cqG)
          (.writeFixed walFd slot.index.toUInt16 slotAddr batchBytes offset)
          (.walWrite st.wal.nextBatchId slot) (some slot)
          (if sync then SqeFlags.ioLink else SqeFlags.none)) exec with
      | mk r1 ex1 =>
        rw [hS1] at h
        cases r1 with
        | error e => simp only [StateT.pure, Pure.pure] at h; cases h
        | ok p1 =>
          rcases p1 with ⟨wTok, eng1⟩
          dsimp only at h
          cases hM : st.walRegion.markInFlight slot wTok with
          | error e => simp only [hM, StateT.pure, Pure.pure] at h; cases h
          | ok reg1 =>
            simp only [hM] at h
            have hSys1 : SystemInv false { engine := eng1, region := reg1, exec := ex1 } :=
              (SystemStep.submitOpWithBuf (sys := reactorToSystem st exec) hS1 hM).preserves_inv hInv.sysInv
            cases sync with
            | false =>
              simp only [Bool.false_eq_true, ↓reduceIte, StateT.bind, StateT.pure, Pure.pure, Bind.bind] at h
              rcases Prod.mk.inj h with ⟨hOk, rfl⟩
              rcases Except.ok.inj hOk with hP
              rcases Prod.mk.inj hP with ⟨_, rfl⟩
              exact ⟨hSys1, hInv.txRegInv⟩
            | true =>
              simp only [↓reduceIte, StateT.bind, Bind.bind] at h
              cases hS2 : (eng1.submitOp (m := RAExecM sqG cqG)
                  (.fsync walFd FsyncFlags.datasync) (.walFsync st.wal.nextBatchId) none SqeFlags.none) ex1 with
              | mk r2 ex2 =>
                rw [hS2] at h
                cases r2 with
                | error e => simp only [StateT.pure, Pure.pure] at h; cases h
                | ok p2 =>
                  rcases p2 with ⟨fTok, eng2⟩
                  simp only [StateT.bind, StateT.pure, Pure.pure, Bind.bind] at h
                  rcases Prod.mk.inj h with ⟨hOk, rfl⟩
                  rcases Except.ok.inj hOk with hP
                  rcases Prod.mk.inj hP with ⟨_, rfl⟩
                  exact ⟨(SystemStep.submitOp (sys := { engine := eng1, region := reg1, exec := ex1 }) hS2).preserves_inv hSys1, hInv.txRegInv⟩

/-- `flushTick` (single `io_uring_enter(2)` flushing all queued network + timer + WAL SQEs)
preserves `ReactorSystemInv`. -/
theorem reactor_flushTick_preserves_inv {sqG cqG : RingGeometry}
    {st st' : UringReactorState} {exec exec' : RAExecState sqG cqG}
    {minComplete n : UInt32}
    (hInv : ReactorSystemInv st exec)
    (h : (st.flushTick (m := RAExecM sqG cqG) minComplete).run exec = (.ok (n, st'), exec')) :
    ReactorSystemInv st' exec' := by
  unfold UringReactorState.flushTick at h
  simp only [bind, StateT.bind, Bind.bind, pure, StateT.run] at h
  cases hF : (st.engine.flush (m := RAExecM sqG cqG) minComplete false) exec with
  | mk r1 ex1 =>
    rw [hF] at h
    cases r1 with
    | error e => simp [StateT.pure, Pure.pure] at h; cases h
    | ok p1 =>
      simp [StateT.pure, Pure.pure] at h
      rcases h with ⟨⟨_, rfl⟩, rfl⟩
      exact ⟨(SystemStep.flush (sys := reactorToSystem st exec) hF).preserves_inv hInv.sysInv, hInv.txRegInv⟩

/-- `reapOneEvent` preserves `ReactorSystemInv` across ALL `ReactorOpTag` variants (WAL write,
WAL fsync, signalfd read, socket send/connect/timeout, multishot accept/recv, close). -/
theorem reactor_reapOneEvent_preserves_inv {sqG cqG : RingGeometry}
    {st st' : UringReactorState} {exec exec' : RAExecState sqG cqG}
    {comp : CompletedOp ReactorOpTag} {wev? : Option WalBatchEvent}
    (hInv : ReactorSystemInv st exec)
    (hNGW : NoGenWrap st.engine.table 1)
    (h : (st.reapOneEvent (m := RAExecM sqG cqG)).run exec =
         (.ok (some (comp, wev?, st')), exec')) :
    ReactorSystemInv st' exec' := by
  unfold UringReactorState.reapOneEvent at h
  simp only [bind, StateT.bind, Bind.bind, pure, StateT.run] at h
  cases hR : (st.engine.reapOne (m := RAExecM sqG cqG)) exec with
  | mk r1 ex1 =>
    rw [hR] at h
    cases r1 with
    | error e => simp [StateT.pure, Pure.pure] at h; cases h
    | ok opt =>
      cases opt with
      | none => simp [StateT.pure, Pure.pure] at h; cases h
      | some p1 =>
        rcases p1 with ⟨c, eng'⟩
        dsimp only at h
        have hNoWrap : ∀ (hlt : (UserData.slotIndex c.token).toNat < st.engine.table.slots.size),
            st.engine.table.slots[(UserData.slotIndex c.token).toNat].generation.toNat + 1 < UserData.genLimit :=
          fun hlt => hNGW (UserData.slotIndex c.token).toNat hlt
        let sys0 : SystemState ReactorOpTag sqG cqG := reactorToSystem st exec
        have hR' : (sys0.engine.reapOne (m := RAExecM sqG cqG)).run sys0.exec = (.ok (some (c, eng')), ex1) := hR
        have hSysReap : SystemInv false { engine := eng', region := st.walRegion, exec := ex1 } :=
          (SystemStep.reapOne (sys := sys0) hNoWrap hR').preserves_inv hInv.sysInv
        have hSysReapWal : ∀ (slot : SlotId) (reg1 reg2 : RegionState),
            st.walRegion.reclaimFromKernel slot c.token = .ok reg1 →
            reg1.release slot = .ok reg2 →
            SystemInv false { engine := eng', region := reg2, exec := ex1 } := by
          intro slot reg1 reg2 hRec hRel
          have hS1 := (SystemStep.reapOneWithBuf (sys := sys0) hNoWrap hR' hRec).preserves_inv hInv.sysInv
          exact (SystemStep.releaseBuf hRel).preserves_inv hS1
        have hTxInv : RegionInv st.txRegion := hInv.txRegInv
        have hTxReap : ∀ (slot : SlotId) (reg1 reg2 : RegionState),
            st.txRegion.reclaimFromKernel slot c.token = .ok reg1 →
            reg1.release slot = .ok reg2 →
            RegionInv reg2 :=
          fun _ _ _ hRec hRel => (hTxInv.reclaimFromKernel hRec).release hRel
        clear hR hR' hNoWrap sys0 hInv
        cases hPay : c.entry.payload with
        | walWrite bid slot =>
          simp only [hPay] at h
          cases hRec : st.walRegion.reclaimFromKernel slot c.token with
          | error e => simp only [hRec, StateT.pure, Pure.pure] at h; cases h
          | ok reg1 =>
            simp only [hRec] at h
            cases hRel : reg1.release slot with
            | error e => simp only [hRel, StateT.pure, Pure.pure] at h; cases h
            | ok reg2 =>
              simp only [hRel, StateT.pure, Pure.pure] at h
              rcases Prod.mk.inj h with ⟨hOk, rfl⟩
              rcases Prod.mk.inj (Option.some.inj (Except.ok.inj hOk)) with ⟨_, hP2⟩
              rcases Prod.mk.inj hP2 with ⟨_, rfl⟩
              exact ⟨hSysReapWal slot reg1 reg2 hRec hRel, hTxInv⟩
        | walFsync bid =>
          simp only [hPay, StateT.pure, Pure.pure] at h
          rcases Prod.mk.inj h with ⟨hOk, rfl⟩
          rcases Prod.mk.inj (Option.some.inj (Except.ok.inj hOk)) with ⟨_, hP2⟩
          rcases Prod.mk.inj hP2 with ⟨_, rfl⟩
          exact ⟨hSysReap, hTxInv⟩
        | signalRead slot =>
          simp only [hPay] at h
          cases hRec : st.txRegion.reclaimFromKernel slot c.token with
          | error e => simp only [hRec, StateT.pure, Pure.pure] at h; cases h
          | ok reg1 =>
            simp only [hRec] at h
            cases hRel : reg1.release slot with
            | error e => simp only [hRel, StateT.pure, Pure.pure] at h; cases h
            | ok reg2 =>
              simp only [hRel, StateT.pure, Pure.pure] at h
              rcases Prod.mk.inj h with ⟨hOk, rfl⟩
              rcases Prod.mk.inj (Option.some.inj (Except.ok.inj hOk)) with ⟨_, hP2⟩
              rcases Prod.mk.inj hP2 with ⟨_, rfl⟩
              exact ⟨hSysReap, hTxReap slot reg1 reg2 hRec hRel⟩
        | sendSock _ _ _ slot | connectPeer _ _ slot | tickTimeout slot | wakeRead slot =>
          simp only [hPay] at h
          cases hRec : st.txRegion.reclaimFromKernel slot c.token with
          | error e => simp only [hRec, StateT.pure, Pure.pure] at h; cases h
          | ok reg1 =>
            simp only [hRec] at h
            cases hRel : reg1.release slot with
            | error e => simp only [hRel, StateT.pure, Pure.pure] at h; cases h
            | ok reg2 =>
              simp only [hRel, StateT.pure, Pure.pure] at h
              rcases Prod.mk.inj h with ⟨hOk, rfl⟩
              rcases Prod.mk.inj (Option.some.inj (Except.ok.inj hOk)) with ⟨_, hP2⟩
              rcases Prod.mk.inj hP2 with ⟨_, rfl⟩
              exact ⟨hSysReap, hTxReap slot reg1 reg2 hRec hRel⟩
        | acceptClient | acceptPeer | recvClient _ _ | recvPeer _ _ | closeFd _ =>
          simp only [hPay, StateT.pure, Pure.pure] at h
          rcases Prod.mk.inj h with ⟨hOk, rfl⟩
          rcases Prod.mk.inj (Option.some.inj (Except.ok.inj hOk)) with ⟨_, hP2⟩
          rcases Prod.mk.inj hP2 with ⟨_, rfl⟩
          exact ⟨hSysReap, hTxInv⟩

/-- Exact correspondence between Perceus-linear `CoreEngine.reapOneLinear` and `CoreEngine.reapOne`. -/
theorem reapOneLinear_eq_reapOne {α : Type} {sqG cqG : RingGeometry}
    (eng : CoreEngine α) (exec : RAExecState sqG cqG) :
    match (eng.reapOneLinear (m := RAExecM sqG cqG)).run exec with
    | (.error e, exec') => (eng.reapOne (m := RAExecM sqG cqG)).run exec = (.error e, exec')
    | (.ok (none, eng'), exec') =>
      eng' = eng ∧ (eng.reapOne (m := RAExecM sqG cqG)).run exec = (.ok none, exec')
    | (.ok (some comp, eng'), exec') =>
      (eng.reapOne (m := RAExecM sqG cqG)).run exec = (.ok (some (comp, eng')), exec') := by
  cases eng with
  | mk ring table =>
    unfold CoreEngine.reapOneLinear CoreEngine.reapOne
    simp only [bind, StateT.bind, pure, Pure.pure, StateT.run]
    cases hPop : (ring.tryPopCqe (m := RAExecM sqG cqG)) exec with
    | mk res ex1 =>
      cases res with
      | none => exact ⟨rfl, rfl⟩
      | some p =>
        rcases p with ⟨cqe, ring'⟩
        dsimp only
        by_cases hM : cqe.hasMore = true
        · simp only [hM, ↓reduceIte]
          cases hP : table.peek cqe.userData <;> rfl
        · simp only [hM]
          cases hC : table.complete cqe.userData <;> rfl

/-- Perceus-linear `reapOneEventLinear` (zero `table.slots` copying) preserves `ReactorSystemInv`
and `NoGenWrap` across both empty-CQ (`none`) and completion (`some`) outcomes. -/
theorem reactor_reapOneEventLinear_preserves_inv {sqG cqG : RingGeometry}
    {st st' : UringReactorState} {exec exec' : RAExecState sqG cqG}
    {ev? : Option (CompletedOp ReactorOpTag × Option WalBatchEvent)} {budget : Nat}
    (hInv : ReactorSystemInv st exec)
    (hNGW : NoGenWrap st.engine.table (budget + 1))
    (h : (st.reapOneEventLinear (m := RAExecM sqG cqG)).run exec = (.ok (ev?, st'), exec')) :
    ReactorSystemInv st' exec' ∧ NoGenWrap st'.engine.table budget := by
  cases st with
  | mk engine walRegion txRegion wal shutdownReq =>
    unfold UringReactorState.reapOneEventLinear at h
    simp only [bind, StateT.bind, Bind.bind, pure, StateT.run] at h
    have hEq := reapOneLinear_eq_reapOne engine exec
    cases hLin : (engine.reapOneLinear (m := RAExecM sqG cqG)) exec with
    | mk r1 ex1 =>
      rw [hLin] at h
      simp only [StateT.run] at hEq
      rw [hLin] at hEq
      cases r1 with
      | error e => simp [StateT.pure, Pure.pure] at h; cases h
      | ok p1 =>
        rcases p1 with ⟨opt, eng'⟩
        cases opt with
        | none =>
          simp only [StateT.pure, Pure.pure] at h
          rcases Prod.mk.inj h with ⟨hOk, rfl⟩
          rcases Prod.mk.inj (Except.ok.inj hOk) with ⟨_, rfl⟩
          rcases hEq with ⟨rfl, hReapNone⟩
          exact ⟨⟨systemInv_after_reapOne_none hInv.sysInv hReapNone, hInv.txRegInv⟩,
                 hNGW.mono (by omega)⟩
        | some comp =>
          have hNGW' : NoGenWrap eng'.table budget := noGenWrap_after_reapOne hNGW hEq
          have hNGW1 : NoGenWrap engine.table 1 := hNGW.mono (by omega)
          have hReapEv :
              ∃ wev?, (({ engine, walRegion, txRegion, wal, shutdownReq } : UringReactorState).reapOneEvent
                (m := RAExecM sqG cqG)).run exec = (.ok (some (comp, wev?, st')), exec') ∧
                st'.engine = eng' := by
            unfold UringReactorState.reapOneEvent
            simp only [bind, StateT.bind, Bind.bind, pure, StateT.run]
            rw [hEq]
            dsimp only at h ⊢
            cases hPay : comp.entry.payload with
            | walWrite bid slot =>
              simp only [hPay] at h ⊢
              cases hRec : walRegion.reclaimFromKernel slot comp.token with
              | error e => simp [hRec, StateT.pure, Pure.pure] at h; cases h
              | ok reg1 =>
                simp only [hRec] at h ⊢
                cases hRel : reg1.release slot with
                | error e => simp [hRel, StateT.pure, Pure.pure] at h; cases h
                | ok reg2 =>
                  simp only [hRel, StateT.pure, Pure.pure] at h ⊢
                  rcases Prod.mk.inj h with ⟨hOk, rfl⟩
                  rcases Prod.mk.inj (Except.ok.inj hOk) with ⟨_, rfl⟩
                  exact ⟨some (wal.onWalCqe comp.token comp.cqe.res).1, rfl, rfl⟩
            | walFsync bid =>
              simp only [hPay, StateT.pure, Pure.pure] at h ⊢
              rcases Prod.mk.inj h with ⟨hOk, rfl⟩
              rcases Prod.mk.inj (Except.ok.inj hOk) with ⟨_, rfl⟩
              exact ⟨some (wal.onWalCqe comp.token comp.cqe.res).1, rfl, rfl⟩
            | signalRead slot =>
              simp only [hPay] at h ⊢
              cases hRec : txRegion.reclaimFromKernel slot comp.token with
              | error e => simp [hRec, StateT.pure, Pure.pure] at h; cases h
              | ok reg1 =>
                simp only [hRec] at h ⊢
                cases hRel : reg1.release slot with
                | error e => simp [hRel, StateT.pure, Pure.pure] at h; cases h
                | ok reg2 =>
                  simp only [hRel, StateT.pure, Pure.pure] at h ⊢
                  rcases Prod.mk.inj h with ⟨hOk, rfl⟩
                  rcases Prod.mk.inj (Except.ok.inj hOk) with ⟨_, rfl⟩
                  exact ⟨none, rfl, rfl⟩
            | sendSock _ _ _ slot | connectPeer _ _ slot | tickTimeout slot | wakeRead slot =>
              simp only [hPay] at h ⊢
              cases hRec : txRegion.reclaimFromKernel slot comp.token with
              | error e => simp [hRec, StateT.pure, Pure.pure] at h; cases h
              | ok reg1 =>
                simp only [hRec] at h ⊢
                cases hRel : reg1.release slot with
                | error e => simp [hRel, StateT.pure, Pure.pure] at h; cases h
                | ok reg2 =>
                  simp only [hRel, StateT.pure, Pure.pure] at h ⊢
                  rcases Prod.mk.inj h with ⟨hOk, rfl⟩
                  rcases Prod.mk.inj (Except.ok.inj hOk) with ⟨_, rfl⟩
                  exact ⟨none, rfl, rfl⟩
            | acceptClient | acceptPeer | recvClient _ _ | recvPeer _ _ | closeFd _ =>
              simp only [hPay, StateT.pure, Pure.pure] at h ⊢
              rcases Prod.mk.inj h with ⟨hOk, rfl⟩
              rcases Prod.mk.inj (Except.ok.inj hOk) with ⟨_, rfl⟩
              exact ⟨none, rfl, rfl⟩
          rcases hReapEv with ⟨wev?, hEv, hEngEq⟩
          exact ⟨reactor_reapOneEvent_preserves_inv hInv hNGW1 hEv, hEngEq ▸ hNGW'⟩

/-- Bounded Perceus-linear tick drain `UringReactorState.reapTickLoop` preserves `ReactorSystemInv`. -/
theorem reactor_reapTickLoop_preserves_inv {sqG cqG : RingGeometry} :
    ∀ (fuel : Nat) (st st' : UringReactorState)
      (acc evs : List (CompletedOp ReactorOpTag × Option WalBatchEvent))
      (exec exec' : RAExecState sqG cqG),
      ReactorSystemInv st exec →
      NoGenWrap st.engine.table fuel →
      (UringReactorState.reapTickLoop (m := RAExecM sqG cqG) fuel st acc).run exec =
        (.ok (evs, st'), exec') →
      ReactorSystemInv st' exec'
  | 0, _st, _st', _acc, _evs, _exec, _exec', hInv, _, hRun => by
    unfold UringReactorState.reapTickLoop at hRun
    simp only [pure, StateT.pure, Pure.pure, StateT.run] at hRun
    rcases Prod.mk.inj hRun with ⟨hOk, rfl⟩
    rcases Prod.mk.inj (Except.ok.inj hOk) with ⟨_, rfl⟩
    exact hInv
  | fuel + 1, st, st', acc, evs, exec, exec', hInv, hNGW, hRun => by
    unfold UringReactorState.reapTickLoop at hRun
    simp only [bind, StateT.bind, Bind.bind, pure, StateT.run] at hRun
    cases hStep : (st.reapOneEventLinear (m := RAExecM sqG cqG)) exec with
    | mk r1 ex1 =>
      rw [hStep] at hRun
      cases r1 with
      | error e => simp [StateT.pure, Pure.pure] at hRun; cases hRun
      | ok p1 =>
        rcases p1 with ⟨opt, st1⟩
        have ⟨hInv1, hNGW1⟩ := reactor_reapOneEventLinear_preserves_inv hInv hNGW hStep
        cases opt with
        | none =>
          simp only [StateT.pure, Pure.pure] at hRun
          rcases Prod.mk.inj hRun with ⟨hOk, rfl⟩
          rcases Prod.mk.inj (Except.ok.inj hOk) with ⟨_, rfl⟩
          exact hInv1
        | some ev =>
          exact reactor_reapTickLoop_preserves_inv fuel st1 st' (ev :: acc) evs ex1 exec'
            hInv1 hNGW1 hRun

/-- **Capstone Theorem (`uringReactor_unified_safety`):**
Any unified network + WAL reactor state satisfying `ReactorSystemInv st exec` simultaneously
enjoys ALL 7 guarantees of `Uring.Spec.EndToEnd_system_safety` on the shared ring + WAL slab
AND independent `T5d/T5g/T7` pinned-buffer conservation, teardown gate soundness, and bounded
drain termination on the isolated TX / timer / signalfd slab! -/
theorem uringReactor_unified_safety {sqG cqG : RingGeometry}
    {st : UringReactorState} {exec : RAExecState sqG cqG}
    (hInv : ReactorSystemInv st exec) :
    let sys := reactorToSystem st exec
    -- 1. Zero RingMem cursor/slot faults + T1/T2/T4 on unified ring + T5d/T5g/T7 on WAL slab
    (sys.exec.faulted = false ∧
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
     (freeSlotCount st.walRegion + userOwnedCount st.walRegion + st.walRegion.inFlightCount = st.walRegion.states.size) ∧
     (st.walRegion.inFlightCount = 0 ↔
        ∀ (i : Nat) (h : i < st.walRegion.states.size), isKernelOwned st.walRegion.states[i] = false) ∧
     (∃ rClean, DrainSteps st.walRegion.inFlightCount st.walRegion rClean ∧
        rClean.inFlightCount = 0 ∧
        ∀ (i : Nat) (h : i < rClean.states.size), isKernelOwned rClean.states[i] = false)) ∧
    -- 2. Independent T5g/T5d/T7 guarantees on the isolated TX / timer / signalfd DMA slab
    (freeSlotCount st.txRegion + userOwnedCount st.txRegion + st.txRegion.inFlightCount = st.txRegion.states.size) ∧
    (st.txRegion.inFlightCount = 0 ↔
       ∀ (i : Nat) (h : i < st.txRegion.states.size), isKernelOwned st.txRegion.states[i] = false) ∧
    (∃ rClean, DrainSteps st.txRegion.inFlightCount st.txRegion rClean ∧
       rClean.inFlightCount = 0 ∧
       ∀ (i : Nat) (h : i < rClean.states.size), isKernelOwned rClean.states[i] = false) :=
  ⟨systemInv_implies_safety hInv.sysInv,
   T5g_slot_partition_conservation st.txRegion,
   T5d_zero_inFlightCount_iff_no_kernel_slots st.txRegion,
   T7_drain_terminates st.txRegion hInv.txRegInv.sizeBound⟩

/-! ### 3. Kernel-Checked Non-Vacuity Witness (Concurrent Network + Linked WAL on One Ring!) -/

/-- Concrete 4-slot SQ/CQ ring geometry (`cap = 4`) for the unified reactor witness. -/
def reactorWitnessGeom : RingGeometry := ⟨2, by omega, by omega⟩

private def rWitnessInit : UringReactorState × RAExecState reactorWitnessGeom reactorWitnessGeom :=
  (UringReactorState.init (m := RAExecM reactorWitnessGeom reactorWitnessGeom) 2 2 65536 4096 true).run
    (RAExecState.init reactorWitnessGeom reactorWitnessGeom)

private def rWitnessTxSlot : SlotId :=
  match rWitnessInit.1.allocTxSlot with | .ok p => p.1 | .error _ => ⟨0⟩

private def rWitnessSt1 : UringReactorState :=
  match rWitnessInit.1.allocTxSlot with | .ok p => p.2 | .error _ => rWitnessInit.1

private def rWitnessWalSlot : SlotId :=
  match rWitnessSt1.allocWalSlot with | .ok p => p.1 | .error _ => ⟨0⟩

private def rWitnessSt2 : UringReactorState :=
  match rWitnessSt1.allocWalSlot with | .ok p => p.2 | .error _ => rWitnessSt1

private def rWitnessSendPair :=
  (rWitnessSt2.submitSendNoSignal (m := RAExecM reactorWitnessGeom reactorWitnessGeom) false 1 7 rWitnessTxSlot 0x20000 64).run rWitnessInit.2

private def rWitnessSt3 : UringReactorState :=
  match rWitnessSendPair.1 with | .ok p => p.2 | .error _ => rWitnessSt2

private def rWitnessWalPair :=
  (rWitnessSt3.submitLinkedWalBatch (m := RAExecM reactorWitnessGeom reactorWitnessGeom) 3 rWitnessWalSlot 0x10000 76 0 [101] true).run rWitnessSendPair.2

private def rWitnessSt4 : UringReactorState :=
  match rWitnessWalPair.1 with | .ok p => p.2 | .error _ => rWitnessSt3

private def rWitnessFlPair :=
  (rWitnessSt4.flushTick (m := RAExecM reactorWitnessGeom reactorWitnessGeom) 1).run rWitnessWalPair.2

/-- **Kernel-Checked Non-Vacuity Witness (`nonvac_uringReactor_unified_tick`):**
Constructively executes a unified tick on ONE `CoreEngine` simultaneously submitting:
1. a `MSG_NOSIGNAL` client `CoreOp.send` from the isolated `txRegion` (slot 0), AND
2. a linked `IORING_OP_WRITE_FIXED (IOSQE_IO_LINK)` + `IORING_OP_FSYNC (FsyncFlags.datasync)`
   from the isolated `walRegion` (slot 0),
all flushed in a **single `flushTick`** — proving `ReactorSystemInv`, `faulted = false`,
`walRegion.inFlightCount = 1`, `txRegion.inFlightCount = 1`, and `engine.inFlightCount = 3`! -/
theorem nonvac_uringReactor_unified_tick :
    ∃ (st : UringReactorState) (exec : RAExecState reactorWitnessGeom reactorWitnessGeom),
      ReactorSystemInv st exec ∧
      exec.faulted = false ∧
      st.walRegion.inFlightCount = 1 ∧
      st.txRegion.inFlightCount = 1 ∧
      st.engine.inFlightCount = 3 := by
  have hInv0 : ReactorSystemInv rWitnessInit.1 rWitnessInit.2 :=
    ReactorSystemInv.init reactorWitnessGeom reactorWitnessGeom 2 2 65536 4096 (by decide) (by decide)
  have hStep1Ok : (rWitnessInit.1.allocTxSlot.isOk && rWitnessSt1.allocWalSlot.isOk && rWitnessSendPair.1.isOk) = true := by
    decide +kernel
  have hStep2Ok :
      (rWitnessWalPair.1.isOk &&
       match rWitnessFlPair.1 with
       | .ok (_, x5) => x5.walRegion.inFlightCount == 1 && x5.txRegion.inFlightCount == 1 && x5.engine.inFlightCount == 3
       | .error _ => false) = true := by decide +kernel
  simp only [Bool.and_eq_true] at hStep1Ok hStep2Ok
  rcases hStep1Ok with ⟨⟨hTxOk, hWalOk⟩, hSendOk⟩
  rcases hStep2Ok with ⟨hWalSubOk, hFlCheck⟩
  have hTxEq : rWitnessInit.1.allocTxSlot = .ok (rWitnessTxSlot, rWitnessSt1) := by
    unfold rWitnessTxSlot rWitnessSt1
    cases h : rWitnessInit.1.allocTxSlot with
    | error e => rw [h] at hTxOk; cases hTxOk
    | ok p => rfl
  have hInv1 := reactor_allocTxSlot_preserves_inv hInv0 hTxEq
  have hWalEq : rWitnessSt1.allocWalSlot = .ok (rWitnessWalSlot, rWitnessSt2) := by
    unfold rWitnessWalSlot rWitnessSt2
    cases h : rWitnessSt1.allocWalSlot with
    | error e => rw [h] at hWalOk; cases hWalOk
    | ok p => rfl
  have hInv2 := reactor_allocWalSlot_preserves_inv hInv1 hWalEq
  have hSendEx : ∃ tokS, (rWitnessSt2.submitSendNoSignal (m := RAExecM reactorWitnessGeom reactorWitnessGeom) false 1 7 rWitnessTxSlot 0x20000 64).run rWitnessInit.2 =
      (.ok (tokS, rWitnessSt3), rWitnessSendPair.2) := by
    change ∃ tokS, rWitnessSendPair = (.ok (tokS, rWitnessSt3), rWitnessSendPair.2)
    unfold rWitnessSt3
    cases h : rWitnessSendPair.1 with
    | error e => rw [h] at hSendOk; cases hSendOk
    | ok p => exact ⟨p.1, Prod.ext (by rw [h]) rfl⟩
  rcases hSendEx with ⟨tokS, hSendRun⟩
  have hInv3 := reactor_submitSendNoSignal_preserves_inv hInv2 hSendRun
  have hWalSubEx : ∃ bid, (rWitnessSt3.submitLinkedWalBatch (m := RAExecM reactorWitnessGeom reactorWitnessGeom) 3 rWitnessWalSlot 0x10000 76 0 [101] true).run rWitnessSendPair.2 =
      (.ok (bid, rWitnessSt4), rWitnessWalPair.2) := by
    change ∃ bid, rWitnessWalPair = (.ok (bid, rWitnessSt4), rWitnessWalPair.2)
    unfold rWitnessSt4
    cases h : rWitnessWalPair.1 with
    | error e => rw [h] at hWalSubOk; cases hWalSubOk
    | ok p => exact ⟨p.1, Prod.ext (by rw [h]) rfl⟩
  rcases hWalSubEx with ⟨bid, hWalRun⟩
  have hInv4 := reactor_submitLinkedWalBatch_preserves_inv hInv3 hWalRun
  cases hF : rWitnessFlPair.1 with
  | error e => rw [hF] at hFlCheck; cases hFlCheck
  | ok p =>
    rw [hF] at hFlCheck
    simp only [Bool.and_eq_true, beq_iff_eq] at hFlCheck
    have hFlRun : (rWitnessSt4.flushTick (m := RAExecM reactorWitnessGeom reactorWitnessGeom) 1).run rWitnessWalPair.2 =
        (.ok p, rWitnessFlPair.2) := Prod.ext hF rfl
    have hInv5 := reactor_flushTick_preserves_inv hInv4 hFlRun
    exact ⟨p.2, rWitnessFlPair.2, hInv5, hInv5.sysInv.noFault, hFlCheck.1.1, hFlCheck.1.2, hFlCheck.2⟩

private def rWitnessSt5 : UringReactorState :=
  match rWitnessFlPair.1 with | .ok (_, st) => st | .error _ => rWitnessSt4

private def rWitnessExec5 : RAExecState reactorWitnessGeom reactorWitnessGeom := rWitnessFlPair.2

private def rWitnessTokS : UInt64 :=
  match rWitnessSendPair.1 with | .ok (t, _) => t | .error _ => 0

private def rWitnessTokW : UInt64 :=
  match rWitnessSt4.wal.inFlight? with | some b => b.writeTok | none => 0

private def rWitnessTokF : UInt64 :=
  match rWitnessSt4.wal.inFlight? with | some b => b.fsyncTok?.getD 0 | none => 0

private def rWitnessSqeS : RawSqe :=
  (CoreOp.send 7 0x20000 64 MsgFlags.nosignal).toRawSqe rWitnessTokS SqeFlags.none

private def rWitnessSqeW : RawSqe :=
  (CoreOp.writeFixed 3 rWitnessWalSlot.index.toUInt16 0x10000 76 0).toRawSqe rWitnessTokW SqeFlags.ioLink

private def rWitnessSqeF : RawSqe :=
  (CoreOp.fsync 3 FsyncFlags.datasync).toRawSqe rWitnessTokF SqeFlags.none

private def rWitnessCqeS : RawCqe := { userData := rWitnessTokS, res := 64, flags := 0 }
private def rWitnessCqeW : RawCqe := { userData := rWitnessTokW, res := 76, flags := 0 }
private def rWitnessCqeF : RawCqe := { userData := rWitnessTokF, res := 0, flags := 0 }

private def rWK1 : RAWorld reactorWitnessGeom reactorWitnessGeom :=
  { rWitnessExec5.world with
    kernelCachedSqTail := rWitnessExec5.world.sqPublishedTail
    kernelSqView := rWitnessExec5.world.kernelSqView.merge rWitnessExec5.world.sqTailReleaseView }

private def rWK2 : RAWorld reactorWitnessGeom reactorWitnessGeom :=
  { rWK1 with
    sqHead := rWK1.sqHead + 1
    sqHeadReleaseView := rWK1.kernelSqView
    inKernel := rWitnessSqeS :: rWK1.inKernel }

private def rWK3 : RAWorld reactorWitnessGeom reactorWitnessGeom :=
  { rWK2 with
    sqHead := rWK2.sqHead + 1
    sqHeadReleaseView := rWK2.kernelSqView
    inKernel := rWitnessSqeW :: rWK2.inKernel }

private def rWK4 : RAWorld reactorWitnessGeom reactorWitnessGeom :=
  { rWK3 with
    sqHead := rWK3.sqHead + 1
    sqHeadReleaseView := rWK3.kernelSqView
    inKernel := rWitnessSqeF :: rWK3.inKernel }

private def rWK5 : RAWorld reactorWitnessGeom reactorWitnessGeom :=
  { rWK4 with inKernel := [rWitnessSqeW, rWitnessSqeS], overflow := rWitnessCqeF :: rWK4.overflow }

private def rWK6 : RAWorld reactorWitnessGeom reactorWitnessGeom :=
  { rWK5 with inKernel := [rWitnessSqeS], overflow := rWitnessCqeW :: rWK5.overflow }

private def rWK7 : RAWorld reactorWitnessGeom reactorWitnessGeom :=
  { rWK6 with inKernel := [], overflow := rWitnessCqeS :: rWK6.overflow }

private def rWK8 : RAWorld reactorWitnessGeom reactorWitnessGeom :=
  let s := reactorWitnessGeom.slot (UInt32.ofNat rWK7.cqTail)
  let ts := (rWK7.cqMem s).latestTimestamp + 1
  { rWK7 with
    cqMem := rWK7.writeCqMem s rWitnessCqeS
    kernelCqView := rWK7.kernelCqView.update s ts
    cqTail := rWK7.cqTail + 1
    cqTailReleaseView := rWK7.kernelCqView.update s ts
    overflow := [rWitnessCqeW, rWitnessCqeF] }

private def rWK9 : RAWorld reactorWitnessGeom reactorWitnessGeom :=
  let s := reactorWitnessGeom.slot (UInt32.ofNat rWK8.cqTail)
  let ts := (rWK8.cqMem s).latestTimestamp + 1
  { rWK8 with
    cqMem := rWK8.writeCqMem s rWitnessCqeF
    kernelCqView := rWK8.kernelCqView.update s ts
    cqTail := rWK8.cqTail + 1
    cqTailReleaseView := rWK8.kernelCqView.update s ts
    overflow := [rWitnessCqeW] }

private def rWK10 : RAWorld reactorWitnessGeom reactorWitnessGeom :=
  let s := reactorWitnessGeom.slot (UInt32.ofNat rWK9.cqTail)
  let ts := (rWK9.cqMem s).latestTimestamp + 1
  { rWK9 with
    cqMem := rWK9.writeCqMem s rWitnessCqeW
    kernelCqView := rWK9.kernelCqView.update s ts
    cqTail := rWK9.cqTail + 1
    cqTailReleaseView := rWK9.kernelCqView.update s ts
    overflow := [] }

private def rWitnessExecK : RAExecState reactorWitnessGeom reactorWitnessGeom :=
  { rWitnessExec5 with world := rWK10 }

private def rWitnessReapPair :=
  (UringReactorState.reapTickLoop (m := RAExecM reactorWitnessGeom reactorWitnessGeom) 4 rWitnessSt5 []).run rWitnessExecK

/-- **Full Round-Trip Non-Vacuity Witness (`nonvac_uringReactor_unified_roundtrip`):**
Continues `nonvac_uringReactor_unified_tick` through 10 weak-memory kernel `RAStep` transitions
(consuming all 3 SQEs and posting the client `send` CQE + adversarial LIFO `fsync`/`writeFixed`
CQEs) followed by Perceus-linear `UringReactorState.reapTickLoop`, proving `ReactorSystemInv`,
`faulted = false`, `isCleanForTeardown = true`, and zero in-flight slots across both DMA slabs
and `CoreEngine`! -/
theorem nonvac_uringReactor_unified_roundtrip :
    ∃ (st : UringReactorState) (exec : RAExecState reactorWitnessGeom reactorWitnessGeom),
      ReactorSystemInv st exec ∧
      exec.faulted = false ∧
      st.isCleanForTeardown = true ∧
      st.walRegion.inFlightCount = 0 ∧
      st.txRegion.inFlightCount = 0 ∧
      st.engine.inFlightCount = 0 := by
  have hInv0 : ReactorSystemInv rWitnessInit.1 rWitnessInit.2 :=
    ReactorSystemInv.init reactorWitnessGeom reactorWitnessGeom 2 2 65536 4096 (by decide) (by decide)
  have hPreOk :
      (rWitnessInit.1.allocTxSlot.isOk && rWitnessSt1.allocWalSlot.isOk &&
       rWitnessSendPair.1.isOk && rWitnessWalPair.1.isOk && rWitnessFlPair.1.isOk) = true := by
    decide +kernel
  simp only [Bool.and_eq_true] at hPreOk
  rcases hPreOk with ⟨⟨⟨⟨hTxOk, hWalOk⟩, hSendOk⟩, hWalSubOk⟩, hFlOk⟩
  have hTxEq : rWitnessInit.1.allocTxSlot = .ok (rWitnessTxSlot, rWitnessSt1) := by
    unfold rWitnessTxSlot rWitnessSt1
    cases h : rWitnessInit.1.allocTxSlot with
    | error e => rw [h] at hTxOk; cases hTxOk
    | ok p => rfl
  have hWalEq : rWitnessSt1.allocWalSlot = .ok (rWitnessWalSlot, rWitnessSt2) := by
    unfold rWitnessWalSlot rWitnessSt2
    cases h : rWitnessSt1.allocWalSlot with
    | error e => rw [h] at hWalOk; cases hWalOk
    | ok p => rfl
  have hSendRun : (rWitnessSt2.submitSendNoSignal (m := RAExecM reactorWitnessGeom reactorWitnessGeom) false 1 7 rWitnessTxSlot 0x20000 64).run rWitnessInit.2 =
      (.ok (rWitnessTokS, rWitnessSt3), rWitnessSendPair.2) := by
    change rWitnessSendPair = (.ok (rWitnessTokS, rWitnessSt3), rWitnessSendPair.2)
    unfold rWitnessTokS rWitnessSt3
    cases h : rWitnessSendPair.1 with
    | error e => rw [h] at hSendOk; cases hSendOk
    | ok p => exact Prod.ext (by rw [h]) rfl
  have hWalEx : ∃ bid, (rWitnessSt3.submitLinkedWalBatch (m := RAExecM reactorWitnessGeom reactorWitnessGeom) 3 rWitnessWalSlot 0x10000 76 0 [101] true).run rWitnessSendPair.2 =
      (.ok (bid, rWitnessSt4), rWitnessWalPair.2) := by
    change ∃ bid, rWitnessWalPair = (.ok (bid, rWitnessSt4), rWitnessWalPair.2)
    unfold rWitnessSt4
    cases h : rWitnessWalPair.1 with
    | error e => rw [h] at hWalSubOk; cases hWalSubOk
    | ok p => exact ⟨p.1, Prod.ext (by rw [h]) rfl⟩
  rcases hWalEx with ⟨bid, hWalRun⟩
  have hFlEx : ∃ n, (rWitnessSt4.flushTick (m := RAExecM reactorWitnessGeom reactorWitnessGeom) 1).run rWitnessWalPair.2 =
      (.ok (n, rWitnessSt5), rWitnessExec5) := by
    change ∃ n, rWitnessFlPair = (.ok (n, rWitnessSt5), rWitnessExec5)
    unfold rWitnessSt5 rWitnessExec5
    cases h : rWitnessFlPair.1 with
    | error e => rw [h] at hFlOk; cases hFlOk
    | ok p => exact ⟨p.1, Prod.ext (by rw [h]) rfl⟩
  rcases hFlEx with ⟨nFl, hFlRun⟩
  have hInv5 : ReactorSystemInv rWitnessSt5 rWitnessExec5 :=
    reactor_flushTick_preserves_inv
      (reactor_submitLinkedWalBatch_preserves_inv
        (reactor_submitSendNoSignal_preserves_inv
          (reactor_allocWalSlot_preserves_inv
            (reactor_allocTxSlot_preserves_inv hInv0 hTxEq) hWalEq) hSendRun) hWalRun) hFlRun
  -- 10 weak-memory kernel RASteps (3 consumes + 3 execs + 3 posts with adversarial LIFO on WAL)
  have hK1 : RAStep rWitnessExec5.world .kernelLoadSqTail rWK1 := RAStep.kernelLoadSqTail
  have hS1 := (SystemStep.kernelStep (sys := reactorToSystem rWitnessSt5 rWitnessExec5) (by trivial) hK1).preserves_inv hInv5.sysInv
  have hReadS : (rWK1.sqMem (reactorWitnessGeom.slot (UInt32.ofNat rWK1.sqHead))).CanRead
      (rWK1.kernelSqView (reactorWitnessGeom.slot (UInt32.ofNat rWK1.sqHead))) rWitnessSqeS := by
    refine ⟨(rWK1.sqMem (reactorWitnessGeom.slot (UInt32.ofNat rWK1.sqHead))).latestTimestamp, ?_, by decide +kernel⟩
    have hV : (rWK1.sqMem (reactorWitnessGeom.slot (UInt32.ofNat rWK1.sqHead))).latestValue = rWitnessSqeS := by decide +kernel
    rw [← hV]; exact List.mem_cons_self
  have hK2 : RAStep rWK1 (.kernelConsumeSqe rWitnessSqeS) rWK2 := RAStep.kernelConsumeSqe (by decide +kernel) hReadS
  have hS2 := (SystemStep.kernelStep (by trivial) hK2).preserves_inv hS1
  have hReadW : (rWK2.sqMem (reactorWitnessGeom.slot (UInt32.ofNat rWK2.sqHead))).CanRead
      (rWK2.kernelSqView (reactorWitnessGeom.slot (UInt32.ofNat rWK2.sqHead))) rWitnessSqeW := by
    refine ⟨(rWK2.sqMem (reactorWitnessGeom.slot (UInt32.ofNat rWK2.sqHead))).latestTimestamp, ?_, by decide +kernel⟩
    have hV : (rWK2.sqMem (reactorWitnessGeom.slot (UInt32.ofNat rWK2.sqHead))).latestValue = rWitnessSqeW := by decide +kernel
    rw [← hV]; exact List.mem_cons_self
  have hK3 : RAStep rWK2 (.kernelConsumeSqe rWitnessSqeW) rWK3 := RAStep.kernelConsumeSqe (by decide +kernel) hReadW
  have hS3 := (SystemStep.kernelStep (by trivial) hK3).preserves_inv hS2
  have hReadF : (rWK3.sqMem (reactorWitnessGeom.slot (UInt32.ofNat rWK3.sqHead))).CanRead
      (rWK3.kernelSqView (reactorWitnessGeom.slot (UInt32.ofNat rWK3.sqHead))) rWitnessSqeF := by
    refine ⟨(rWK3.sqMem (reactorWitnessGeom.slot (UInt32.ofNat rWK3.sqHead))).latestTimestamp, ?_, by decide +kernel⟩
    have hV : (rWK3.sqMem (reactorWitnessGeom.slot (UInt32.ofNat rWK3.sqHead))).latestValue = rWitnessSqeF := by decide +kernel
    rw [← hV]; exact List.mem_cons_self
  have hK4 : RAStep rWK3 (.kernelConsumeSqe rWitnessSqeF) rWK4 := RAStep.kernelConsumeSqe (by decide +kernel) hReadF
  have hS4 := (SystemStep.kernelStep (by trivial) hK4).preserves_inv hS3
  have hK5 : RAStep rWK4 (.kernelExec rWitnessSqeF rWitnessCqeF) rWK5 :=
    RAStep.kernelExec (pre := []) (post := [rWitnessSqeW, rWitnessSqeS]) (by decide +kernel) rfl
  have hS5 := (SystemStep.kernelStep (by trivial) hK5).preserves_inv hS4
  have hK6 : RAStep rWK5 (.kernelExec rWitnessSqeW rWitnessCqeW) rWK6 :=
    RAStep.kernelExec (pre := []) (post := [rWitnessSqeS]) rfl rfl
  have hS6 := (SystemStep.kernelStep (by trivial) hK6).preserves_inv hS5
  have hK7 : RAStep rWK6 (.kernelExec rWitnessSqeS rWitnessCqeS) rWK7 :=
    RAStep.kernelExec (pre := []) (post := []) rfl rfl
  have hS7 := (SystemStep.kernelStep (by trivial) hK7).preserves_inv hS6
  have hK8 : RAStep rWK7 (.kernelPostCqe rWitnessCqeS) rWK8 :=
    RAStep.kernelPostCqe (pre := []) (post := [rWitnessCqeW, rWitnessCqeF]) (by decide +kernel) (by decide +kernel)
  have hS8 := (SystemStep.kernelStep (by trivial) hK8).preserves_inv hS7
  have hK9 : RAStep rWK8 (.kernelPostCqe rWitnessCqeF) rWK9 :=
    RAStep.kernelPostCqe (pre := [rWitnessCqeW]) (post := []) (by decide +kernel) rfl
  have hS9 := (SystemStep.kernelStep (by trivial) hK9).preserves_inv hS8
  have hK10 : RAStep rWK9 (.kernelPostCqe rWitnessCqeW) rWK10 :=
    RAStep.kernelPostCqe (pre := []) (post := []) (by decide +kernel) rfl
  have hInvK : ReactorSystemInv rWitnessSt5 rWitnessExecK :=
    ⟨(SystemStep.kernelStep (by trivial) hK10).preserves_inv hS9, hInv5.txRegInv⟩
  have hNGW : NoGenWrap rWitnessSt5.engine.table 4 := by
    have hAll : ∀ j : Fin rWitnessSt5.engine.table.slots.size,
        rWitnessSt5.engine.table.slots[j.val].generation.toNat + 4 < UserData.genLimit := by decide +kernel
    intro i hi; exact hAll ⟨i, hi⟩
  have hReapCheck :
      (match rWitnessReapPair.1 with
       | .ok (_, stF) =>
         stF.isCleanForTeardown &&
         stF.walRegion.inFlightCount == 0 &&
         stF.txRegion.inFlightCount == 0 &&
         stF.engine.inFlightCount == 0
       | .error _ => false) = true := by decide +kernel
  have hReapEq :
      (UringReactorState.reapTickLoop (m := RAExecM reactorWitnessGeom reactorWitnessGeom) 4 rWitnessSt5 []).run rWitnessExecK =
      rWitnessReapPair := rfl
  cases hPair : rWitnessReapPair with
  | mk resF execF =>
    rw [hPair] at hReapCheck hReapEq
    cases resF with
    | error e => simp at hReapCheck
    | ok p =>
      simp only [Bool.and_eq_true, beq_iff_eq] at hReapCheck
      have hInvF := reactor_reapTickLoop_preserves_inv 4 rWitnessSt5 p.2 [] p.1 rWitnessExecK execF
        hInvK hNGW hReapEq
      exact ⟨p.2, execF, hInvF, hInvF.sysInv.noFault,
             hReapCheck.1.1.1, hReapCheck.1.1.2, hReapCheck.1.2, hReapCheck.2⟩

end Uring.Spec.Daemon
