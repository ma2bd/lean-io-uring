import Uring.Spec.EndToEnd
import Uring.Daemon.WalEngine

/-!
# End-to-End `io_uring` WAL Safety Composition (`Uring/Spec/DaemonWalBridge.lean`)

Composes `lean-io-uring`'s Release-Acquire weak-memory capstone theorem
(`Uring.Spec.EndToEnd_system_safety`, covering `T1`, `T2`, `T3`, `T4`, `T5d/T5g`, `T7`,
and strict `RingMem` cursor/slot checking) directly with the reusable pure Layer 2 WAL engine
`Uring.Daemon.WalEngine`.

Key proved theorems (zero `sorry`, standard axioms only, zero `Uring.FFI` imports):
1. **`uringWal_allocSlot_step`** & **`uringWal_releaseSlot_step`**:
   `UringWalState.allocSlot` / `releaseSlot` refine `Uring.Spec.SystemStep.allocBuf` / `releaseBuf`.
2. **`uringWal_submitLinkedWrite_reach`**:
   Executing `UringWalState.submitLinkedWrite` (both `sync = true` linked
   `IORING_OP_WRITE_FIXED (IOSQE_IO_LINK)` + `IORING_OP_FSYNC (FsyncFlags.datasync)` in a
   **single `flush`**, and `sync = false` single-SQE `O_DIRECT|O_DSYNC` `writeFixed`) is a valid
   multi-step `Uring.Spec.SystemReach false` trace.
3. **`uringWal_reapLinkedCommit_preserves_inv`**:
   Executing `UringWalState.reapLinkedCommit` (regardless of FIFO or adversarial LIFO kernel
   completion order) preserves `Uring.Spec.SystemInv false` under the single trace-scoped
   48-bit generation non-wraparound bound `NoGenWrap`.
4. **`uringWal_submitAndReapFsyncAll_reach`**:
   Standalone `ftruncate(2)` + `IORING_OP_FSYNC` flush refines `Uring.Spec.SystemReach false`.
5. **`uringWal_linkedCommit_safety` (Capstone Composition)**:
   Composes `allocSlot → submitLinkedWrite → [arbitrary concurrent kernel RASteps] → reapLinkedCommit`
   with `Uring.Spec.EndToEnd_system_safety`, inheriting all 7 weak-memory / DRF / exact-once /
   pinned-DMA-buffer safety & bounded-drain guarantees.
6. **`nonvac_uringWal_linkedCommit` (Kernel-Checked Non-Vacuity Witness)**:
   Concrete multi-step execution of `UringWalState.init` → `allocSlot` → `submitLinkedWrite`
   (`sync := true`) → **adversarial LIFO** kernel execution (`fsync` CQE posted *before*
   `writeFixed` CQE) → `reapLinkedCommit`, proving clean teardown and full `SystemInv false`.
-/

namespace Uring.Spec.Daemon

open Uring Uring.Spec Uring.Daemon.WalEngine

/-! ### 1. State Projection & Trace-Scoped Generation Non-Wraparound Bound -/

/-- Lift a `UringWalState` and `RAExecState` into `Uring.Spec.SystemState WalOpKind`. -/
@[inline] def walStateToSystem {sqG cqG : RingGeometry}
    (st : UringWalState) (exec : RAExecState sqG cqG) : SystemState WalOpKind sqG cqG :=
  { engine := st.engine, region := st.region, exec := exec }

/-- Project a `Uring.Spec.SystemState WalOpKind` back to the executable `UringWalState`. -/
@[inline] def systemToWalState {sqG cqG : RingGeometry}
    (sys : SystemState WalOpKind sqG cqG) : UringWalState :=
  { engine := sys.engine, region := sys.region }

/-- Transitivity of `Uring.Spec.SystemReach`. -/
theorem systemReachTrans {α : Type} {sqG cqG : RingGeometry} {sqpoll : Bool}
    {s₁ s₂ s₃ : SystemState α sqG cqG}
    (h1 : SystemReach sqpoll s₁ s₂) (h2 : SystemReach sqpoll s₂ s₃) :
    SystemReach sqpoll s₁ s₃ := by
  induction h2 with
  | refl => exact h1
  | step _ hS ih => exact .step ih hS

/-- Trace-scoped 48-bit slot generation non-wraparound bound with `budget` remaining reaps:
every slot's generation counter has headroom for at least `budget` more completions before
`UserData.genLimit = 2^48` (~1,130 years per slot at 8M ops/s). -/
def NoGenWrap {α : Type} (tbl : InFlightTable α) (budget : Nat) : Prop :=
  ∀ (i : Nat) (h : i < tbl.slots.size), tbl.slots[i].generation.toNat + budget < UserData.genLimit

/-- `NoGenWrap` is monotone in decreasing budget. -/
theorem NoGenWrap.mono {α : Type} {tbl : InFlightTable α} {b₁ b₂ : Nat}
    (h : NoGenWrap tbl b₂) (hle : b₁ ≤ b₂) : NoGenWrap tbl b₁ := by
  intro i hi
  have := h i hi
  omega

/-- A single `InFlightTable.complete` consumes at most 1 unit of generation headroom. -/
theorem noGenWrap_after_complete {α : Type} {tbl tbl' : InFlightTable α}
    {tok : UInt64} {e : InFlightEntry α} {budget : Nat}
    (hNGW : NoGenWrap tbl (budget + 1))
    (hComp : tbl.complete tok = .ok (e, tbl')) :
    NoGenWrap tbl' budget := by
  unfold InFlightTable.complete at hComp
  dsimp only at hComp
  split at hComp
  · rename_i hlt
    split at hComp
    · cases hComp
    · split at hComp
      · cases hComp
      · cases hComp
        intro i hi
        simp only [Array.size_set] at hi
        by_cases heq : (UserData.slotIndex tok).toNat = i
        · subst heq
          rw [Array.getElem_set_self]
          dsimp only [InFlightTable.nextGen]
          have hslot := hNGW (UserData.slotIndex tok).toNat hlt
          have hLimit : UserData.genLimit = 2 ^ 48 := rfl
          have hMaskToNat : UserData.genMask.toNat = 2 ^ 48 - 1 := by decide
          have hLimLt : UserData.genLimit < UInt64.size := by decide
          have h1 : (tbl.slots[(UserData.slotIndex tok).toNat].generation + 1).toNat =
              tbl.slots[(UserData.slotIndex tok).toNat].generation.toNat + 1 := by
            rw [UInt64.toNat_add]
            simp only [UInt64.toNat_one]
            rw [Nat.mod_eq_of_lt (by omega)]
          have hgenMod : ((tbl.slots[(UserData.slotIndex tok).toNat].generation + 1) &&& UserData.genMask).toNat =
              tbl.slots[(UserData.slotIndex tok).toNat].generation.toNat + 1 := by
            rw [UInt64.toNat_and, h1, hMaskToNat, Nat.and_two_pow_sub_one_eq_mod]
            exact Nat.mod_eq_of_lt (by omega)
          split
          · rename_i hZero
            have hEq0 : ((tbl.slots[(UserData.slotIndex tok).toNat].generation + 1) &&& UserData.genMask) = 0 :=
              beq_iff_eq.mp hZero
            have hNat0 : ((tbl.slots[(UserData.slotIndex tok).toNat].generation + 1) &&& UserData.genMask).toNat = 0 := by
              rw [hEq0]; rfl
            omega
          · rw [hgenMod]; omega
        · rw [Array.getElem_set_ne]
          · have := hNGW i hi; omega
          · exact hi
          · exact heq
  · cases hComp

/-- Helper: `CoreEngine.reapOne` returning `some (comp, eng')` preserves `NoGenWrap` with
budget decremented by 1. -/
theorem noGenWrap_after_reapOne {α : Type} {sqG cqG : RingGeometry}
    {eng eng' : CoreEngine α} {comp : CompletedOp α}
    {exec exec' : RAExecState sqG cqG} {budget : Nat}
    (hNGW : NoGenWrap eng.table (budget + 1))
    (hRun : (eng.reapOne (m := RAExecM sqG cqG)).run exec = (.ok (some (comp, eng')), exec')) :
    NoGenWrap eng'.table budget := by
  unfold CoreEngine.reapOne at hRun
  simp only [bind, StateT.bind, pure, StateT.run] at hRun
  cases hPop : (eng.ring.tryPopCqe (m := RAExecM sqG cqG)) exec with
  | mk res1 ex1 =>
    rw [hPop] at hRun
    cases res1 with
    | none => simp [StateT.pure, Pure.pure] at hRun; cases hRun
    | some pair =>
      rcases pair with ⟨cqe, ring'⟩
      dsimp only at hRun
      split at hRun
      · cases hPeek : eng.table.peek cqe.userData with
        | error e => simp [hPeek, StateT.pure, Pure.pure] at hRun; cases hRun
        | ok entry =>
          simp [hPeek, StateT.pure, Pure.pure] at hRun
          rcases hRun with ⟨⟨_, rfl⟩, _⟩
          exact hNGW.mono (by omega)
      · cases hComp : eng.table.complete cqe.userData with
        | error e => simp [hComp, StateT.pure, Pure.pure] at hRun; cases hRun
        | ok pair2 =>
          rcases pair2 with ⟨entry, table'⟩
          simp [hComp, StateT.pure, Pure.pure] at hRun
          rcases hRun with ⟨⟨_, rfl⟩, _⟩
          exact noGenWrap_after_complete hNGW hComp

/-- Helper: `CoreEngine.flush` leaves `table` untouched, preserving `NoGenWrap`. -/
theorem noGenWrap_after_flush {α : Type} {sqG cqG : RingGeometry}
    {eng eng' : CoreEngine α} {minComplete n : UInt32} {sqpoll : Bool}
    {exec exec' : RAExecState sqG cqG} {budget : Nat}
    (hNGW : NoGenWrap eng.table budget)
    (hRun : (eng.flush (m := RAExecM sqG cqG) minComplete sqpoll).run exec = (.ok (n, eng'), exec')) :
    NoGenWrap eng'.table budget := by
  unfold CoreEngine.flush at hRun
  simp only [bind, StateT.bind, pure, StateT.run] at hRun
  cases hSub : (eng.ring.submitAndWait (m := RAExecM sqG cqG) minComplete sqpoll) exec with
  | mk res ex1 =>
    rw [hSub] at hRun
    cases res with
    | error e => simp [StateT.pure, Pure.pure] at hRun; cases hRun
    | ok pair =>
      rcases pair with ⟨n0, ring'⟩
      simp [StateT.pure, Pure.pure] at hRun
      rcases hRun with ⟨⟨_, rfl⟩, _⟩
      exact hNGW

/-- When `CoreEngine.reapOne` observes an empty CQ (`ok none`), only `userLoadCqTail` executed,
and `cqHead = cqTail` already forces `sys.engine.ring.cqTail = UInt32.ofNat sys.exec.world.cqTail`,
so `SystemInv` is preserved without modifying `sys.engine` or `sys.region`. -/
theorem systemInv_after_reapOne_none {α : Type} {sqG cqG : RingGeometry} {sqpoll : Bool}
    {sys : SystemState α sqG cqG} {exec' : RAExecState sqG cqG}
    (hInv : SystemInv sqpoll sys)
    (hRun : (sys.engine.reapOne (m := RAExecM sqG cqG)).run sys.exec = (.ok none, exec')) :
    SystemInv sqpoll { sys with exec := exec' } := by
  unfold CoreEngine.reapOne at hRun
  simp only [bind, StateT.bind, pure, StateT.run] at hRun
  cases hPop : (sys.engine.ring.tryPopCqe (m := RAExecM sqG cqG)) sys.exec with
  | mk res1 ex1 =>
    rw [hPop] at hRun
    cases res1 with
    | none =>
      simp only [StateT.pure, Pure.pure] at hRun
      rcases hRun with ⟨_, rfl⟩
      have hRef := exec_tryPopCqe_refines hInv.worldReach.inv hInv.worldReach.viewBounded
        hInv.ringSync hInv.noFault
      simp only [StateT.run] at hRef
      rw [hPop] at hRef
      rcases hRef with ⟨hR, hNF, hFen, hUnf, hSubEq, hSyncUpdated, _hCqEq', _hHeadEq, _hTailEq⟩
      have hInvW := hInv.worldReach.inv
      have hCachedEq : sys.exec.world.userCachedCqTail = sys.exec.world.cqTail := by
        have h1 := hInvW.cqHeadLeUser
        have h2 := hInvW.cqUserLeTail
        omega
      have hRingEq : ({ sys.engine.ring with cqTail := UInt32.ofNat sys.exec.world.cqTail } : RingState) =
          sys.engine.ring := by
        cases hRing : sys.engine.ring with
        | mk sqG' cqG' sqH sqT sqPub cqH cqT =>
          have hT : cqT = UInt32.ofNat sys.exec.world.cqTail := by
            have := hInv.ringSync.cqTailEq
            rw [hRing] at this
            simpa [hCachedEq] using this
          simp [hT]
      rw [hRingEq] at hSyncUpdated
      refine ⟨hInv.worldReach.trans hR, hNF, fun hSq => hFen.trans (hInv.sqpollFenced hSq),
              fun hSq => hUnf.trans (hInv.sqpollNoUnfencedLoad hSq),
              hSyncUpdated, hInv.regionInv, hInv.tableInv, ?_⟩
      rw [hSubEq]
      exact hInv.tableFresh
    | some pair =>
      rcases pair with ⟨cqe, ring'⟩
      dsimp only at hRun
      split at hRun
      · cases hPeek : sys.engine.table.peek cqe.userData <;> (simp [hPeek, StateT.pure, Pure.pure] at hRun; cases hRun)
      · cases hComp : sys.engine.table.complete cqe.userData <;> (simp [hComp, StateT.pure, Pure.pure] at hRun; cases hRun)

/-! ### 2. Executable `UringWalState` → `Uring.Spec.SystemReach` Refinement -/

/-- `UringWalState.init` on `RAExecM sqG cqG` coincides identically with `SystemState.init`. -/
theorem uringWal_init_eq (sqG cqG : RingGeometry) (slotCount : Nat) (slotSize : UInt32) :
    let (st, exec') := (UringWalState.init (m := RAExecM sqG cqG) slotCount slotSize true).run
      (RAExecState.init sqG cqG)
    walStateToSystem st exec' = SystemState.init WalOpKind sqG cqG slotCount slotSize := by
  unfold UringWalState.init SystemState.init walStateToSystem
  simp only [bind, StateT.bind, pure, StateT.pure, StateT.run]
  cases (CoreEngine.init (α := WalOpKind) (m := RAExecM sqG cqG)) (RAExecState.init sqG cqG) with
  | mk eng exec' => rfl

/-- `UringWalState.allocSlot` refines `Uring.Spec.SystemStep.allocBuf`. -/
theorem uringWal_allocSlot_step {sqG cqG : RingGeometry} {sqpoll : Bool}
    {sys : SystemState WalOpKind sqG cqG} {slot : SlotId} {st' : UringWalState}
    (hAlloc : (systemToWalState sys).allocSlot = .ok (slot, st')) :
    SystemStep sqpoll sys (walStateToSystem st' sys.exec) := by
  unfold UringWalState.allocSlot systemToWalState at hAlloc
  cases hR : sys.region.alloc with
  | none => simp [hR] at hAlloc
  | some p =>
    rcases p with ⟨s, reg'⟩
    simp [hR] at hAlloc
    rcases hAlloc with ⟨rfl, rfl⟩
    exact SystemStep.allocBuf hR

/-- `UringWalState.releaseSlot` refines `Uring.Spec.SystemStep.releaseBuf`. -/
theorem uringWal_releaseSlot_step {sqG cqG : RingGeometry} {sqpoll : Bool}
    {sys : SystemState WalOpKind sqG cqG} {slot : SlotId} {st' : UringWalState}
    (hRel : (systemToWalState sys).releaseSlot slot = .ok st') :
    SystemStep sqpoll sys (walStateToSystem st' sys.exec) := by
  unfold UringWalState.releaseSlot systemToWalState at hRel
  cases hR : sys.region.release slot with
  | error e => simp [hR, Except.map] at hRel
  | ok reg' =>
    simp [hR, Except.map] at hRel
    cases hRel
    exact SystemStep.releaseBuf hR

/-- `UringWalState.submitLinkedWrite` (both `sync = true` linked `WRITE_FIXED (IOSQE_IO_LINK)` +
`FSYNC (FsyncFlags.datasync)` in a **single `flush`**, and `sync = false` single `WRITE_FIXED`)
refines `Uring.Spec.SystemReach false`. -/
theorem uringWal_submitLinkedWrite_reach {sqG cqG : RingGeometry}
    {sys : SystemState WalOpKind sqG cqG}
    {fd : Int32} {slot : SlotId} {slotAddr : UInt64} {frameLen : UInt32}
    {offset : UInt64} {sync : Bool}
    {pending : PendingWalCommit} {st' : UringWalState} {exec' : RAExecState sqG cqG}
    (hRun : ((systemToWalState sys).submitLinkedWrite (m := RAExecM sqG cqG)
              fd slot slotAddr frameLen offset sync).run sys.exec =
            (.ok (pending, st'), exec')) :
    SystemReach false sys (walStateToSystem st' exec') := by
  unfold UringWalState.submitLinkedWrite systemToWalState at hRun
  simp only [bind, StateT.bind, pure, StateT.run] at hRun
  cases hSub1 : (sys.engine.submitOp (m := RAExecM sqG cqG)
      (.writeFixed fd slot.index.toUInt16 slotAddr frameLen offset) .writeFrame (some slot)
      (if sync then SqeFlags.ioLink else SqeFlags.none)) sys.exec with
  | mk r1 ex1 =>
    rw [hSub1] at hRun
    cases r1 with
    | error e => simp [StateT.pure, Pure.pure] at hRun; cases hRun
    | ok p1 =>
      rcases p1 with ⟨wTok, eng1⟩
      dsimp only at hRun
      cases hMark : sys.region.markInFlight slot wTok with
      | error e => simp [hMark, StateT.pure, Pure.pure] at hRun; cases hRun
      | ok reg1 =>
        simp only [hMark] at hRun
        have hStep1 : SystemStep false sys { engine := eng1, region := reg1, exec := ex1 } :=
          SystemStep.submitOpWithBuf hSub1 hMark
        cases sync with
        | false =>
          simp only [Bool.false_eq_true, ↓reduceIte, StateT.bind, StateT.pure, Pure.pure, bind] at hRun
          cases hFl : (eng1.flush (m := RAExecM sqG cqG) 1 false) ex1 with
          | mk rFl ex2 =>
            rw [hFl] at hRun
            cases rFl with
            | error e => simp [StateT.pure, Pure.pure] at hRun; cases hRun
            | ok pFl =>
              rcases pFl with ⟨nFl, eng2⟩
              simp [StateT.pure, Pure.pure] at hRun
              rcases hRun with ⟨⟨_, rfl⟩, rfl⟩
              have hStep2 : SystemStep false { engine := eng1, region := reg1, exec := ex1 }
                  { engine := eng2, region := reg1, exec := exec' } :=
                SystemStep.flush hFl
              exact .step (.step (.refl sys) hStep1) hStep2
        | true =>
          simp only [↓reduceIte, StateT.bind, Bind.bind] at hRun
          cases hSub2 : (eng1.submitOp (m := RAExecM sqG cqG)
              (.fsync fd FsyncFlags.datasync) .fsyncWal none SqeFlags.none) ex1 with
          | mk r2 ex2 =>
            rw [hSub2] at hRun
            cases r2 with
            | error e =>
              simp [StateT.pure, Pure.pure] at hRun; cases hRun
            | ok p2 =>
              rcases p2 with ⟨fTok, eng2⟩
              simp only [StateT.bind, StateT.pure, Pure.pure, Bind.bind] at hRun
              cases hFl : (eng2.flush (m := RAExecM sqG cqG) 2 false) ex2 with
              | mk rFl ex3 =>
                rw [hFl] at hRun
                cases rFl with
                | error e => simp [StateT.pure, Pure.pure] at hRun; cases hRun
                | ok pFl =>
                  rcases pFl with ⟨nFl, eng3⟩
                  simp [StateT.pure, Pure.pure] at hRun
                  rcases hRun with ⟨⟨_, rfl⟩, rfl⟩
                  have hStep2 : SystemStep false { engine := eng1, region := reg1, exec := ex1 }
                      { engine := eng2, region := reg1, exec := ex2 } :=
                    SystemStep.submitOp hSub2
                  have hStep3 : SystemStep false { engine := eng2, region := reg1, exec := ex2 }
                      { engine := eng3, region := reg1, exec := exec' } :=
                    SystemStep.flush hFl
                  exact .step (.step (.step (.refl sys) hStep1) hStep2) hStep3

/-- Inductive preservation of `SystemInv false` across `UringWalState.reapLoop` (handling
arbitrary FIFO or adversarial LIFO CQE completion order and optional wait-`flush` retries). -/
theorem uringWal_reapLoop_preserves_inv {sqG cqG : RingGeometry}
    (pending : PendingWalCommit) (totalExpected : Nat) :
    ∀ (fuel reaped : Nat) (sys : SystemState WalOpKind sqG cqG)
      (wRes fRes : Option Int32) (st' : UringWalState) (wRes' fRes' : Option Int32)
      (exec' : RAExecState sqG cqG),
      SystemInv false sys →
      NoGenWrap sys.engine.table fuel →
      (UringWalState.reapLoop (m := RAExecM sqG cqG) pending totalExpected fuel reaped
        (systemToWalState sys) wRes fRes).run sys.exec = (.ok (st', wRes', fRes'), exec') →
      SystemInv false (walStateToSystem st' exec')
  | 0, _reaped, _sys, _wRes, _fRes, _st', _wRes', _fRes', _exec', hInv, _, hRun => by
    unfold UringWalState.reapLoop at hRun
    simp only [pure, StateT.pure, Pure.pure, StateT.run] at hRun
    rcases hRun with ⟨⟨rfl, _, _⟩, rfl⟩
    exact hInv
  | fuel + 1, reaped, sys, wRes, fRes, st', wRes', fRes', exec', hInv, hNGW, hRun => by
    unfold UringWalState.reapLoop at hRun
    simp only [bind, pure, StateT.run, systemToWalState] at hRun
    split at hRun
    · simp only [StateT.pure, Pure.pure] at hRun
      rcases hRun with ⟨⟨rfl, _, _⟩, rfl⟩
      exact hInv
    · simp only [StateT.bind, Bind.bind] at hRun
      cases hReap : (sys.engine.reapOne (m := RAExecM sqG cqG)) sys.exec with
      | mk r1 ex1 =>
        rw [hReap] at hRun
        cases r1 with
        | error e => simp [StateT.pure] at hRun; cases hRun
        | ok opt =>
          cases opt with
          | none =>
            dsimp only [StateT.bind, Bind.bind] at hRun
            have hInv1 : SystemInv false { sys with exec := ex1 } :=
              systemInv_after_reapOne_none hInv hReap
            cases hFl : (sys.engine.flush (m := RAExecM sqG cqG) (totalExpected - reaped).toUInt32 false) ex1 with
            | mk rFl ex2 =>
              rw [hFl] at hRun
              cases rFl with
              | error e => simp [StateT.pure] at hRun; cases hRun
              | ok pFl =>
                rcases pFl with ⟨nFl, eng'⟩
                dsimp only at hRun
                have hStepFl : SystemStep false { sys with exec := ex1 }
                    { engine := eng', region := sys.region, exec := ex2 } :=
                  SystemStep.flush hFl
                have hInv2 := hStepFl.preserves_inv hInv1
                have hNGW2 : NoGenWrap eng'.table fuel := (noGenWrap_after_flush hNGW hFl).mono (by omega)
                exact uringWal_reapLoop_preserves_inv pending totalExpected fuel reaped
                  { engine := eng', region := sys.region, exec := ex2 } wRes fRes st' wRes' fRes' exec'
                  hInv2 hNGW2 hRun
          | some pair =>
            rcases pair with ⟨comp, eng'⟩
            dsimp only at hRun
            have hNoWrap1 : ∀ (h : (UserData.slotIndex comp.token).toNat < sys.engine.table.slots.size),
                sys.engine.table.slots[(UserData.slotIndex comp.token).toNat].generation.toNat + 1 < UserData.genLimit := by
              intro h; have := hNGW (UserData.slotIndex comp.token).toNat h; omega
            have hNGW' := noGenWrap_after_reapOne hNGW hReap
            split at hRun
            · cases hRec : sys.region.reclaimFromKernel pending.slot comp.token with
              | error e => simp [hRec, StateT.pure] at hRun; cases hRun
              | ok reg1 =>
                simp only [hRec] at hRun
                cases hRel : reg1.release pending.slot with
                | error e => simp [hRel, StateT.pure] at hRun; cases hRun
                | ok reg2 =>
                  simp only [hRel] at hRun
                  have hStepRec : SystemStep false sys { engine := eng', region := reg1, exec := ex1 } :=
                    SystemStep.reapOneWithBuf hNoWrap1 hReap hRec
                  have hStepRel : SystemStep false { engine := eng', region := reg1, exec := ex1 }
                      { engine := eng', region := reg2, exec := ex1 } :=
                    SystemStep.releaseBuf hRel
                  have hInv2 := hStepRel.preserves_inv (hStepRec.preserves_inv hInv)
                  exact uringWal_reapLoop_preserves_inv pending totalExpected fuel (reaped + 1)
                    { engine := eng', region := reg2, exec := ex1 } (some comp.cqe.res) fRes st' wRes' fRes' exec'
                    hInv2 hNGW' hRun
            · split at hRun
              · have hStepReap : SystemStep false sys { engine := eng', region := sys.region, exec := ex1 } :=
                  SystemStep.reapOne hNoWrap1 hReap
                have hInv1 := hStepReap.preserves_inv hInv
                exact uringWal_reapLoop_preserves_inv pending totalExpected fuel (reaped + 1)
                  { engine := eng', region := sys.region, exec := ex1 } wRes (some comp.cqe.res) st' wRes' fRes' exec'
                  hInv1 hNGW' hRun
              · simp [StateT.pure] at hRun; cases hRun

/-- `UringWalState.reapLinkedCommit` preserves `SystemInv false` under `NoGenWrap ... 8`. -/
theorem uringWal_reapLinkedCommit_preserves_inv {sqG cqG : RingGeometry}
    {sys : SystemState WalOpKind sqG cqG} {pending : PendingWalCommit}
    {written : UInt32} {st' : UringWalState} {exec' : RAExecState sqG cqG}
    (hInv : SystemInv false sys)
    (hNGW : NoGenWrap sys.engine.table 8)
    (hRun : ((systemToWalState sys).reapLinkedCommit (m := RAExecM sqG cqG) pending).run sys.exec =
            (.ok (written, st'), exec')) :
    SystemInv false (walStateToSystem st' exec') := by
  unfold UringWalState.reapLinkedCommit at hRun
  simp only [bind, StateT.bind, pure, StateT.run] at hRun
  cases hLoop : (UringWalState.reapLoop (m := RAExecM sqG cqG) pending
      (if pending.fsyncTok?.isSome then 2 else 1) 8 0 (systemToWalState sys) none none) sys.exec with
  | mk res ex1 =>
    rw [hLoop] at hRun
    cases res with
    | error e => simp [StateT.pure, Pure.pure] at hRun; cases hRun
    | ok triple =>
      rcases triple with ⟨cur, wRes?, fRes?⟩
      dsimp only at hRun
      cases wRes? with
      | none => simp [StateT.pure, Pure.pure] at hRun; cases hRun
      | some wRes =>
        dsimp only at hRun
        split at hRun
        · simp [StateT.pure, Pure.pure] at hRun; cases hRun
        · split at hRun
          · simp [StateT.pure, Pure.pure] at hRun; cases hRun
          · cases hFT : pending.fsyncTok? with
            | none =>
              simp [hFT, StateT.pure, Pure.pure] at hRun
              rcases hRun with ⟨⟨_, rfl⟩, rfl⟩
              rw [hFT] at hLoop
              exact uringWal_reapLoop_preserves_inv pending 1 8 0 sys none none st' (some wRes) fRes? exec'
                hInv hNGW hLoop
            | some fTok =>
              simp only [hFT] at hRun hLoop
              cases fRes? with
              | none => simp [StateT.pure, Pure.pure] at hRun; cases hRun
              | some fRes =>
                dsimp only at hRun
                split at hRun
                · simp [StateT.pure, Pure.pure] at hRun; cases hRun
                · simp [StateT.pure, Pure.pure] at hRun
                  rcases hRun with ⟨⟨_, rfl⟩, rfl⟩
                  exact uringWal_reapLoop_preserves_inv pending 2 8 0 sys none none st' (some wRes) (some fRes) exec'
                    hInv hNGW hLoop

/-- Exact correspondence between Perceus-linear `CoreEngine.reapOneLinear` and `CoreEngine.reapOne`. -/
theorem wal_reapOneLinear_eq_reapOne {α : Type} {sqG cqG : RingGeometry}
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

/-- `reapLoopState` preserves `SystemInv false` when reaping completes (regardless of whether
the reaped CQE `res` values are positive, short writes, or negative kernel `errno`s like `-EIO`). -/
theorem uringWal_reapLoopState_preserves_inv {sqG cqG : RingGeometry}
    (pending : PendingWalCommit) (totalExpected : Nat) :
    ∀ (fuel reaped : Nat) (sys : SystemState WalOpKind sqG cqG)
      (wRes fRes : Option Int32) (wRes' fRes' : Option Int32)
      (st' : UringWalState) (exec' : RAExecState sqG cqG),
      SystemInv false sys →
      NoGenWrap sys.engine.table fuel →
      (UringWalState.reapLoopState (m := RAExecM sqG cqG) pending totalExpected fuel reaped
        (systemToWalState sys) wRes fRes).run sys.exec = ((.ok (wRes', fRes'), st'), exec') →
      SystemInv false (walStateToSystem st' exec')
  | 0, _, sys, _, _, _, _, st', exec', hInv, _, hRun => by
    unfold UringWalState.reapLoopState at hRun
    simp only [pure, StateT.pure, Pure.pure, StateT.run] at hRun
    rcases Prod.mk.inj hRun with ⟨hPair, rfl⟩
    rcases Prod.mk.inj hPair with ⟨_, rfl⟩
    exact hInv
  | fuel + 1, reaped, sys, wRes, fRes, wRes', fRes', st', exec', hInv, hNGW, hRun => by
    unfold UringWalState.reapLoopState at hRun
    simp only [bind, pure, StateT.run, systemToWalState] at hRun
    split at hRun
    · simp only [StateT.pure, Pure.pure] at hRun
      rcases Prod.mk.inj hRun with ⟨hPair, rfl⟩
      rcases Prod.mk.inj hPair with ⟨_, rfl⟩
      exact hInv
    · simp only [StateT.bind, Bind.bind] at hRun
      have hEq := wal_reapOneLinear_eq_reapOne sys.engine sys.exec
      cases hLin : (sys.engine.reapOneLinear (m := RAExecM sqG cqG)) sys.exec with
      | mk r1 ex1 =>
        rw [hLin] at hRun
        simp only [StateT.run] at hEq
        rw [hLin] at hEq
        cases r1 with
        | error e => simp only [StateT.pure, Pure.pure] at hRun; cases hRun
        | ok p1 =>
          rcases p1 with ⟨opt, eng1⟩
          cases opt with
          | none =>
            rcases hEq with ⟨rfl, hReapNone⟩
            dsimp only [StateT.bind, Bind.bind] at hRun
            have hInv1 : SystemInv false { sys with exec := ex1 } :=
              systemInv_after_reapOne_none hInv hReapNone
            cases hFl : (sys.engine.flush (m := RAExecM sqG cqG) (totalExpected - reaped).toUInt32 false) ex1 with
            | mk rFl ex2 =>
              rw [hFl] at hRun
              cases rFl with
              | error e => simp only [StateT.pure, Pure.pure] at hRun; cases hRun
              | ok pFl =>
                rcases pFl with ⟨nFl, eng2⟩
                dsimp only at hRun
                have hStepFl : SystemStep false { sys with exec := ex1 }
                    { engine := eng2, region := sys.region, exec := ex2 } :=
                  SystemStep.flush hFl
                have hInv2 := hStepFl.preserves_inv hInv1
                have hNGW2 : NoGenWrap eng2.table fuel := (noGenWrap_after_flush hNGW hFl).mono (by omega)
                exact uringWal_reapLoopState_preserves_inv pending totalExpected fuel reaped
                  { engine := eng2, region := sys.region, exec := ex2 } wRes fRes wRes' fRes' st' exec'
                  hInv2 hNGW2 hRun
          | some comp =>
            dsimp only at hRun
            have hNoWrap1 : ∀ (h : (UserData.slotIndex comp.token).toNat < sys.engine.table.slots.size),
                sys.engine.table.slots[(UserData.slotIndex comp.token).toNat].generation.toNat + 1 < UserData.genLimit := by
              intro h; have := hNGW (UserData.slotIndex comp.token).toNat h; omega
            have hNGW' := noGenWrap_after_reapOne hNGW hEq
            split at hRun
            · cases hRec : sys.region.reclaimFromKernel pending.slot comp.token with
              | error e => simp only [hRec, StateT.pure, Pure.pure] at hRun; cases hRun
              | ok reg1 =>
                simp only [hRec] at hRun
                cases hRel : reg1.release pending.slot with
                | error e => simp only [hRel, StateT.pure, Pure.pure] at hRun; cases hRun
                | ok reg2 =>
                  simp only [hRel] at hRun
                  have hStepRec : SystemStep false sys { engine := eng1, region := reg1, exec := ex1 } :=
                    SystemStep.reapOneWithBuf hNoWrap1 hEq hRec
                  have hStepRel : SystemStep false { engine := eng1, region := reg1, exec := ex1 }
                      { engine := eng1, region := reg2, exec := ex1 } :=
                    SystemStep.releaseBuf hRel
                  have hInv2 := hStepRel.preserves_inv (hStepRec.preserves_inv hInv)
                  exact uringWal_reapLoopState_preserves_inv pending totalExpected fuel (reaped + 1)
                    { engine := eng1, region := reg2, exec := ex1 } (some comp.cqe.res) fRes wRes' fRes' st' exec'
                    hInv2 hNGW' hRun
            · split at hRun
              · have hStepReap : SystemStep false sys { engine := eng1, region := sys.region, exec := ex1 } :=
                  SystemStep.reapOne hNoWrap1 hEq
                have hInv1 := hStepReap.preserves_inv hInv
                exact uringWal_reapLoopState_preserves_inv pending totalExpected fuel (reaped + 1)
                  { engine := eng1, region := sys.region, exec := ex1 } wRes (some comp.cqe.res) wRes' fRes' st' exec'
                  hInv1 hNGW' hRun
              · simp only [StateT.pure, Pure.pure] at hRun; cases hRun

/-- `UringWalState.reapLinkedCommitState` preserves `SystemInv false` across **BOTH** `.ok` AND
`.error` outcomes (negative `errno` such as `-EIO`/`-ENOSPC`, short writes, or missing CQEs),
and always returns the exact post-reap `st'` / `exec'` without rolling back `cqHead` or DMA slots. -/
theorem uringWal_reapLinkedCommitState_preserves_inv {sqG cqG : RingGeometry}
    {sys : SystemState WalOpKind sqG cqG} {pending : PendingWalCommit}
    {wRes? fRes? : Option Int32} {st' : UringWalState} {exec' : RAExecState sqG cqG}
    (hInv : SystemInv false sys)
    (hNGW : NoGenWrap sys.engine.table 8)
    (hLoop : (UringWalState.reapLoopState (m := RAExecM sqG cqG) pending
        (if pending.fsyncTok?.isSome then 2 else 1) 8 0 (systemToWalState sys) none none).run sys.exec =
        ((.ok (wRes?, fRes?), st'), exec')) :
    let r := ((systemToWalState sys).reapLinkedCommitState (m := RAExecM sqG cqG) pending).run sys.exec
    r.1.2 = st' ∧ r.2 = exec' ∧ SystemInv false (walStateToSystem r.1.2 r.2) := by
  have hInv' := uringWal_reapLoopState_preserves_inv pending (if pending.fsyncTok?.isSome then 2 else 1)
    8 0 sys none none wRes? fRes? st' exec' hInv hNGW hLoop
  have hEq :
      (((systemToWalState sys).reapLinkedCommitState (m := RAExecM sqG cqG) pending).run sys.exec).1.2 = st' ∧
      (((systemToWalState sys).reapLinkedCommitState (m := RAExecM sqG cqG) pending).run sys.exec).2 = exec' := by
    unfold UringWalState.reapLinkedCommitState
    simp only [bind, StateT.bind, pure, Pure.pure, StateT.run]
    simp only [StateT.run] at hLoop
    rw [hLoop]
    cases wRes? with
    | none => exact ⟨rfl, rfl⟩
    | some wRes =>
      dsimp only
      split
      · exact ⟨rfl, rfl⟩
      · split
        · exact ⟨rfl, rfl⟩
        · cases pending.fsyncTok? with
          | none => exact ⟨rfl, rfl⟩
          | some _ =>
            cases fRes? with
            | none => exact ⟨rfl, rfl⟩
            | some fRes =>
              dsimp only
              split <;> exact ⟨rfl, rfl⟩
  exact ⟨hEq.1, hEq.2, hEq.1 ▸ hEq.2 ▸ hInv'⟩

/-- `UringWalState.submitAndReapFsyncAll` (standalone full `IORING_OP_FSYNC` after `ftruncate(2)`)
refines `Uring.Spec.SystemReach false`. -/
theorem uringWal_submitAndReapFsyncAll_reach {sqG cqG : RingGeometry}
    {sys : SystemState WalOpKind sqG cqG} {fd : Int32}
    {st' : UringWalState} {exec' : RAExecState sqG cqG}
    (hNGW : NoGenWrap sys.engine.table 1)
    (hRun : ((systemToWalState sys).submitAndReapFsyncAll (m := RAExecM sqG cqG) fd).run sys.exec =
            (.ok st', exec')) :
    SystemReach false sys (walStateToSystem st' exec') := by
  unfold UringWalState.submitAndReapFsyncAll systemToWalState at hRun
  simp only [bind, StateT.bind, Bind.bind, pure, StateT.run] at hRun
  cases hSub : (sys.engine.submitOp (m := RAExecM sqG cqG) (.fsync fd 0) .fsyncWal none SqeFlags.none) sys.exec with
  | mk r1 ex1 =>
    rw [hSub] at hRun
    cases r1 with
    | error e => simp [StateT.pure] at hRun; cases hRun
    | ok p1 =>
      rcases p1 with ⟨fTok, eng1⟩
      dsimp only [StateT.bind, Bind.bind] at hRun
      cases hFl : (eng1.flush (m := RAExecM sqG cqG) 1 false) ex1 with
      | mk r2 ex2 =>
        rw [hFl] at hRun
        cases r2 with
        | error e => simp [StateT.pure] at hRun; cases hRun
        | ok p2 =>
          rcases p2 with ⟨nFl, eng2⟩
          dsimp only [StateT.bind, Bind.bind] at hRun
          cases hReap : (eng2.reapOne (m := RAExecM sqG cqG)) ex2 with
          | mk r3 ex3 =>
            rw [hReap] at hRun
            cases r3 with
            | error e => simp [StateT.pure] at hRun; cases hRun
            | ok opt =>
              cases opt with
              | none => simp [StateT.pure] at hRun; cases hRun
              | some p3 =>
                rcases p3 with ⟨comp, eng3⟩
                dsimp only at hRun
                split at hRun
                · simp [StateT.pure] at hRun; cases hRun
                · split at hRun
                  · simp [StateT.pure] at hRun; cases hRun
                  · simp [StateT.pure] at hRun
                    rcases hRun with ⟨rfl, rfl⟩
                    have hStep1 : SystemStep false sys { engine := eng1, region := sys.region, exec := ex1 } :=
                      SystemStep.submitOp hSub
                    have hStep2 : SystemStep false { engine := eng1, region := sys.region, exec := ex1 }
                        { engine := eng2, region := sys.region, exec := ex2 } :=
                      SystemStep.flush hFl
                    have hNGW1 : NoGenWrap eng1.table 1 := by
                      unfold CoreEngine.submitOp at hSub
                      simp only [bind, Bind.bind, pure] at hSub
                      split at hSub
                      · simp [StateT.pure] at hSub; cases hSub
                      · cases hIns : sys.engine.table.insert { op := .fsync fd 0, bufferSlot := none, payload := .fsyncWal } with
                        | none => simp [hIns, StateT.pure] at hSub; cases hSub
                        | some pIns =>
                          rcases pIns with ⟨t0, tbl1⟩
                          simp only [hIns, StateT.bind, Bind.bind] at hSub
                          cases hPush : (sys.engine.ring.tryPushSqe (m := RAExecM sqG cqG)
                              ((CoreOp.fsync fd 0).toRawSqe t0 SqeFlags.none)) sys.exec with
                          | mk rPush exPush =>
                            rw [hPush] at hSub
                            cases rPush with
                            | none => simp [StateT.pure] at hSub; cases hSub
                            | some ring1 =>
                              simp [StateT.pure] at hSub
                              rcases hSub with ⟨⟨_, rfl⟩, _⟩
                              unfold InFlightTable.insert at hIns
                              cases hFL : sys.engine.table.freeList with
                              | nil => simp [hFL] at hIns
                              | cons idx rest =>
                                simp only [hFL] at hIns
                                split at hIns
                                · rename_i hlt
                                  simp at hIns
                                  rcases hIns with ⟨_, rfl⟩
                                  intro i hi
                                  simp only [Array.size_set] at hi
                                  by_cases heq : idx.toNat = i
                                  · subst heq
                                    rw [Array.getElem_set_self]
                                    have hOrig : sys.engine.2.slots[idx.toNat].generation.toNat + 1 < UserData.genLimit :=
                                      hNGW idx.toNat hlt
                                    have hMaskToNat : UserData.genMask.toNat = 2 ^ 48 - 1 := by decide
                                    have hLimit : UserData.genLimit = 2 ^ 48 := rfl
                                    have hLt : sys.engine.2.slots[idx.toNat].generation.toNat < 2 ^ 48 := by
                                      rw [hLimit] at hOrig; exact Nat.lt_of_succ_lt hOrig
                                    rw [UInt64.toNat_and, hMaskToNat, Nat.and_two_pow_sub_one_eq_mod,
                                        Nat.mod_eq_of_lt hLt]
                                    exact hOrig
                                  · rw [Array.getElem_set_ne]
                                    · exact hNGW i hi
                                    · exact heq
                                · simp at hIns
                    have hNGW2 := noGenWrap_after_flush hNGW1 hFl
                    have hNoWrap : ∀ (h : (UserData.slotIndex comp.token).toNat < eng2.table.slots.size),
                        eng2.table.slots[(UserData.slotIndex comp.token).toNat].generation.toNat + 1 < UserData.genLimit :=
                      fun h => hNGW2 (UserData.slotIndex comp.token).toNat h
                    have hStep3 : SystemStep false { engine := eng2, region := sys.region, exec := ex2 }
                        { engine := eng3, region := sys.region, exec := exec' } :=
                      SystemStep.reapOne hNoWrap hReap
                    exact .step (.step (.step (.refl sys) hStep1) hStep2) hStep3

/-! ### 3. Capstone Composition Theorem (`Uring.Spec.EndToEnd_system_safety` × `WalEngine`) -/

/-- Helper extracting the full `EndToEnd_system_safety` guarantee suite from any `SystemInv false`. -/
theorem systemInv_implies_safety {α : Type} {sqG cqG : RingGeometry}
    {sys : SystemState α sqG cqG} (hInv : SystemInv false sys) :
    sys.exec.faulted = false ∧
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
  ⟨hInv.noFault,
   T1_bounded_and_wrap_safe hInv.worldReach,
   fun s => T2_disjoint_sq_ownership hInv.worldReach s,
   fun s => T2_disjoint_cq_ownership hInv.worldReach s,
   T4_no_lost_or_duplicated_submissions hInv.worldReach,
   T5g_slot_partition_conservation sys.region,
   T5d_zero_inFlightCount_iff_no_kernel_slots sys.region,
   T7_drain_terminates sys.region hInv.regionInv.sizeBound⟩

/-- **Capstone Composition Theorem (`uringWal_linkedCommit_safety`):**
Starting from any state `sys₀` reachable from `SystemState.init WalOpKind sqG cqG slotCount slotSize`,
executing the reusable linked `io_uring` WAL commit pipeline:
  1. `allocSlot` (`free → userOwned`),
  2. `submitLinkedWrite` (`IORING_OP_WRITE_FIXED [IOSQE_IO_LINK]` + `IORING_OP_FSYNC [DATASYNC]`
     in a single `io_uring_enter(2)`),
  3. arbitrary interleaved weak-memory kernel `SystemReach false` transitions (including out-of-order
     completion), and
  4. `reapLinkedCommit` (validating exact byte count and `fsync` result, reclaiming & releasing the
     pinned DMA slot)
preserves `SystemInv false` and guarantees **all 7 coupled safety theorems of
`Uring.Spec.EndToEnd_system_safety`** (zero `RingMem` faults, T1 wrap/boundedness, T2 SQ/CQ DRF,
T4 exact-once submission conservation, T5d/T5g pinned DMA buffer partition conservation & teardown
gate soundness, and T7 bounded drain termination). -/
theorem uringWal_linkedCommit_safety {sqG cqG : RingGeometry}
    {slotCount : Nat} {slotSize : UInt32}
    (hSlotBound : slotCount ≤ UInt32.size)
    {sys₀ sysK : SystemState WalOpKind sqG cqG}
    (hReach0 : SystemReach false (SystemState.init WalOpKind sqG cqG slotCount slotSize) sys₀)
    {slot : SlotId} {st1 st2 st3 : UringWalState}
    {fd : Int32} {slotAddr : UInt64} {frameLen : UInt32} {offset : UInt64} {sync : Bool}
    {pending : PendingWalCommit} {written : UInt32}
    {exec2 exec3 : RAExecState sqG cqG}
    (hAlloc : (systemToWalState sys₀).allocSlot = .ok (slot, st1))
    (hSub : (st1.submitLinkedWrite (m := RAExecM sqG cqG) fd slot slotAddr frameLen offset sync).run sys₀.exec =
            (.ok (pending, st2), exec2))
    (hKern : SystemReach false (walStateToSystem st2 exec2) sysK)
    (hNGW : NoGenWrap sysK.engine.table 8)
    (hReap : ((systemToWalState sysK).reapLinkedCommit (m := RAExecM sqG cqG) pending).run sysK.exec =
             (.ok (written, st3), exec3)) :
    let sysF := walStateToSystem st3 exec3
    SystemInv false sysF ∧
    sysF.exec.faulted = false ∧
    (RingGeometry.liveCount sysF.exec.world.concreteSqHead sysF.exec.world.concreteSqTail =
       sysF.exec.world.sqPublishedTail - sysF.exec.world.sqHead ∧
     sysF.exec.world.sqPublishedTail - sysF.exec.world.sqHead ≤ sqG.cap ∧
     RingGeometry.liveCount sysF.exec.world.concreteCqHead sysF.exec.world.concreteCqTail =
       sysF.exec.world.cqTail - sysF.exec.world.cqHead ∧
     sysF.exec.world.cqTail - sysF.exec.world.cqHead ≤ cqG.cap) ∧
    (∀ s : Fin sqG.cap, ¬ (UserOwnsSqSlot sysF.exec.world s ∧ KernelOwnsSqSlot sysF.exec.world s)) ∧
    (∀ s : Fin cqG.cap, ¬ (KernelOwnsCqSlot sysF.exec.world s ∧ UserOwnsCqSlot sysF.exec.world s)) ∧
    (sysF.exec.world.submitted.Nodup ∧
     AbstractState.SameMultiset sysF.exec.world.allTrackedTokens sysF.exec.world.submitted ∧
     (sysF.exec.world.reaped.map (·.userData)).Nodup ∧
     (∀ cqe ∈ sysF.exec.world.reaped, cqe.userData ∈ sysF.exec.world.submitted)) ∧
    (freeSlotCount sysF.region + userOwnedCount sysF.region + sysF.region.inFlightCount = sysF.region.states.size) ∧
    (sysF.region.inFlightCount = 0 ↔
       ∀ (i : Nat) (h : i < sysF.region.states.size), isKernelOwned sysF.region.states[i] = false) ∧
    (∃ rClean, DrainSteps sysF.region.inFlightCount sysF.region rClean ∧
       rClean.inFlightCount = 0 ∧
       ∀ (i : Nat) (h : i < rClean.states.size), isKernelOwned rClean.states[i] = false) := by
  have hStepAlloc : SystemStep false sys₀ (walStateToSystem st1 sys₀.exec) :=
    uringWal_allocSlot_step hAlloc
  have hReachSub : SystemReach false (walStateToSystem st1 sys₀.exec) (walStateToSystem st2 exec2) :=
    uringWal_submitLinkedWrite_reach hSub
  have hReachK : SystemReach false (SystemState.init WalOpKind sqG cqG slotCount slotSize) sysK :=
    systemReachTrans (systemReachTrans (hReach0.step hStepAlloc) hReachSub) hKern
  have hInvK : SystemInv false sysK := hReachK.inv hSlotBound
  have hInvF : SystemInv false (walStateToSystem st3 exec3) :=
    uringWal_reapLinkedCommit_preserves_inv hInvK hNGW hReap
  exact ⟨hInvF, systemInv_implies_safety hInvF⟩

/-! ### 4. Kernel-Checked Constructive Non-Vacuity Witness (Adversarial LIFO Completion!) -/

/-- Concrete 4-slot SQ/CQ ring geometry (`cap = 4`) for the constructive witness. -/
def walWitnessGeom : RingGeometry := ⟨2, by omega, by omega⟩

private def witnessFrameLen : UInt32 := 76

private def witnessSys0 : SystemState WalOpKind walWitnessGeom walWitnessGeom :=
  SystemState.init WalOpKind walWitnessGeom walWitnessGeom 4 65536

private def witnessSlot0 : SlotId :=
  match (systemToWalState witnessSys0).allocSlot with
  | .ok p => p.1
  | .error _ => ⟨0⟩

private def witnessSt1 : UringWalState :=
  match (systemToWalState witnessSys0).allocSlot with
  | .ok p => p.2
  | .error _ => systemToWalState witnessSys0

private def witnessSubPair : Except String (PendingWalCommit × UringWalState) × RAExecState walWitnessGeom walWitnessGeom :=
  (witnessSt1.submitLinkedWrite (m := RAExecM walWitnessGeom walWitnessGeom) 3 witnessSlot0 0x10000 witnessFrameLen 0 true).run witnessSys0.exec

private def witnessPending : PendingWalCommit :=
  match witnessSubPair.1 with
  | .ok p => p.1
  | .error _ => ⟨⟨0⟩, 0, none, 0⟩

private def witnessSt2 : UringWalState :=
  match witnessSubPair.1 with
  | .ok p => p.2
  | .error _ => witnessSt1

private def witnessExec2 : RAExecState walWitnessGeom walWitnessGeom := witnessSubPair.2

private def witnessSqeW : RawSqe :=
  (CoreOp.writeFixed 3 witnessSlot0.index.toUInt16 0x10000 witnessFrameLen 0).toRawSqe witnessPending.writeTok SqeFlags.ioLink

private def witnessSqeF : RawSqe :=
  (CoreOp.fsync 3 FsyncFlags.datasync).toRawSqe (witnessPending.fsyncTok?.getD 0) SqeFlags.none

private def witnessCqeW : RawCqe :=
  { userData := witnessPending.writeTok, res := witnessFrameLen.toInt32, flags := 0 }

private def witnessCqeF : RawCqe :=
  { userData := witnessPending.fsyncTok?.getD 0, res := 0, flags := 0 }

private def witnessWK1 : RAWorld walWitnessGeom walWitnessGeom :=
  { witnessExec2.world with
    kernelCachedSqTail := witnessExec2.world.sqPublishedTail
    kernelSqView := witnessExec2.world.kernelSqView.merge witnessExec2.world.sqTailReleaseView }

private def witnessWK2 : RAWorld walWitnessGeom walWitnessGeom :=
  { witnessWK1 with
    sqHead := witnessWK1.sqHead + 1
    sqHeadReleaseView := witnessWK1.kernelSqView
    inKernel := witnessSqeW :: witnessWK1.inKernel }

private def witnessWK3 : RAWorld walWitnessGeom walWitnessGeom :=
  { witnessWK2 with
    sqHead := witnessWK2.sqHead + 1
    sqHeadReleaseView := witnessWK2.kernelSqView
    inKernel := witnessSqeF :: witnessWK2.inKernel }

private def witnessWK4 : RAWorld walWitnessGeom walWitnessGeom :=
  { witnessWK3 with inKernel := [witnessSqeW], overflow := witnessCqeF :: witnessWK3.overflow }

private def witnessWK5 : RAWorld walWitnessGeom walWitnessGeom :=
  { witnessWK4 with inKernel := [], overflow := witnessCqeW :: witnessWK4.overflow }

private def witnessWK6 : RAWorld walWitnessGeom walWitnessGeom :=
  { witnessWK5 with
    cqMem := witnessWK5.writeCqMem (walWitnessGeom.slot (UInt32.ofNat witnessWK5.cqTail)) witnessCqeF
    kernelCqView := witnessWK5.kernelCqView.update (walWitnessGeom.slot (UInt32.ofNat witnessWK5.cqTail))
      ((witnessWK5.cqMem (walWitnessGeom.slot (UInt32.ofNat witnessWK5.cqTail))).latestTimestamp + 1)
    cqTail := witnessWK5.cqTail + 1
    cqTailReleaseView := witnessWK5.kernelCqView.update (walWitnessGeom.slot (UInt32.ofNat witnessWK5.cqTail))
      ((witnessWK5.cqMem (walWitnessGeom.slot (UInt32.ofNat witnessWK5.cqTail))).latestTimestamp + 1)
    overflow := [witnessCqeW] }

private def witnessWK7 : RAWorld walWitnessGeom walWitnessGeom :=
  { witnessWK6 with
    cqMem := witnessWK6.writeCqMem (walWitnessGeom.slot (UInt32.ofNat witnessWK6.cqTail)) witnessCqeW
    kernelCqView := witnessWK6.kernelCqView.update (walWitnessGeom.slot (UInt32.ofNat witnessWK6.cqTail))
      ((witnessWK6.cqMem (walWitnessGeom.slot (UInt32.ofNat witnessWK6.cqTail))).latestTimestamp + 1)
    cqTail := witnessWK6.cqTail + 1
    cqTailReleaseView := witnessWK6.kernelCqView.update (walWitnessGeom.slot (UInt32.ofNat witnessWK6.cqTail))
      ((witnessWK6.cqMem (walWitnessGeom.slot (UInt32.ofNat witnessWK6.cqTail))).latestTimestamp + 1)
    overflow := [] }

/-- `RingState.tryPopCqe` on `RAExecM` never modifies `cqMem` or `cqTail`. -/
private theorem exec_tryPopCqe_preserves_cqMem_cqTail {sqG cqG : RingGeometry}
    {st : RingState} {s s' : RAExecState sqG cqG} {res : Option (RawCqe × RingState)}
    (hPop : (st.tryPopCqe (m := RAExecM sqG cqG)).run s = (res, s')) :
    s'.world.cqMem = s.world.cqMem ∧ s'.world.cqTail = s.world.cqTail := by
  unfold RingState.tryPopCqe at hPop
  simp only [bind, Bind.bind, pure, Pure.pure, StateT.run,
    RingMem.loadCqTailAcquire, RingMem.readCqe, RingMem.storeCqHeadRelease,
    get, getThe, MonadStateOf.get, set, MonadStateOf.set, modify, modifyGet, MonadStateOf.modifyGet] at hPop
  by_cases h1 : (st.cachedCqReady == 0) = true <;> simp only [h1, ↓reduceIte, Bool.false_eq_true, StateT.bind, StateT.pure, StateT.get, StateT.modifyGet, Bind.bind, Pure.pure] at hPop
  · by_cases h2 : (({ st with cqTail := UInt32.ofNat s.world.cqTail } : RingState).cachedCqReady == 0) = true <;>
      simp only [h2, ↓reduceIte, Bool.false_eq_true, StateT.bind, StateT.pure, StateT.get, StateT.modifyGet, Bind.bind, Pure.pure] at hPop
    · rcases Prod.mk.inj hPop with ⟨_, rfl⟩; exact ⟨rfl, rfl⟩
    · by_cases h3 : (st.cqHead == UInt32.ofNat s.world.cqHead) = true <;>
        simp only [h3, ↓reduceIte, Bool.false_eq_true, StateT.bind, StateT.pure, StateT.set, Bind.bind, Pure.pure] at hPop <;>
      (by_cases h4 : (st.cqHead + 1 == UInt32.ofNat (s.world.cqHead + 1)) = true <;>
        simp only [h4, ↓reduceIte, Bool.false_eq_true] at hPop <;>
        (rcases Prod.mk.inj hPop with ⟨_, rfl⟩; exact ⟨rfl, rfl⟩))
  · by_cases h3 : (st.cqHead == UInt32.ofNat s.world.cqHead) = true <;>
      simp only [h3, ↓reduceIte, Bool.false_eq_true, StateT.bind, StateT.pure, StateT.set, Bind.bind, Pure.pure] at hPop <;>
    (by_cases h4 : (st.cqHead + 1 == UInt32.ofNat (s.world.cqHead + 1)) = true <;>
      simp only [h4, ↓reduceIte, Bool.false_eq_true] at hPop <;>
      (rcases Prod.mk.inj hPop with ⟨_, rfl⟩; exact ⟨rfl, rfl⟩))

private def witnessSysK : SystemState WalOpKind walWitnessGeom walWitnessGeom :=
  { walStateToSystem witnessSt2 witnessExec2 with exec := { witnessExec2 with world := witnessWK7 } }

/-- **Kernel-Checked Non-Vacuity Witness for `uringWal_linkedCommit_safety`:**
Constructively executes the entire linked `io_uring` WAL commit pipeline (`sync := true`) with
**adversarial LIFO** kernel CQE posting (`fsync` arrives before `writeFixed`), proving clean
teardown (`region.inFlightCount = 0 ∧ engine.inFlightCount = 0`) and full `SystemInv false`. -/
theorem nonvac_uringWal_linkedCommit :
    ∃ (sysF : SystemState WalOpKind walWitnessGeom walWitnessGeom),
      SystemInv false sysF ∧
      sysF.exec.faulted = false ∧
      (systemToWalState sysF).isCleanForTeardown = true ∧
      sysF.region.inFlightCount = 0 ∧
      sysF.engine.inFlightCount = 0 := by
  have hAlloc : (systemToWalState witnessSys0).allocSlot = .ok (witnessSlot0, witnessSt1) := by
    unfold witnessSlot0 witnessSt1
    cases hA : (systemToWalState witnessSys0).allocSlot with
    | error e =>
      have : ((systemToWalState witnessSys0).allocSlot).isOk = true := by decide
      rw [hA] at this; cases this
    | ok p => rfl
  have hSubRun : (witnessSt1.submitLinkedWrite (m := RAExecM walWitnessGeom walWitnessGeom)
      3 witnessSlot0 0x10000 witnessFrameLen 0 true).run witnessSys0.exec =
      (.ok (witnessPending, witnessSt2), witnessExec2) := by
    change witnessSubPair = (.ok (witnessPending, witnessSt2), witnessExec2)
    unfold witnessPending witnessSt2 witnessExec2
    cases hS : witnessSubPair.1 with
    | error e =>
      have : witnessSubPair.1.isOk = true := by decide
      rw [hS] at this; cases this
    | ok p =>
      apply Prod.ext
      · rw [hS]
      · rfl
  have hStep1 : SystemStep false witnessSys0 (walStateToSystem witnessSt1 witnessSys0.exec) :=
    uringWal_allocSlot_step hAlloc
  have hReachSub : SystemReach false (walStateToSystem witnessSt1 witnessSys0.exec)
      (walStateToSystem witnessSt2 witnessExec2) :=
    uringWal_submitLinkedWrite_reach hSubRun
  have hInv2 : SystemInv false (walStateToSystem witnessSt2 witnessExec2) :=
    (systemReachTrans (SystemReach.refl witnessSys0 |>.step hStep1) hReachSub).inv (by decide)
  -- Kernel weak-memory execution (LIFO CQE posting!)
  have hK1 : RAStep witnessExec2.world .kernelLoadSqTail witnessWK1 := RAStep.kernelLoadSqTail
  have hInvK1 := (SystemStep.kernelStep (by trivial) hK1).preserves_inv hInv2
  have hRead1 : (witnessWK1.sqMem (walWitnessGeom.slot (UInt32.ofNat witnessWK1.sqHead))).CanRead
      (witnessWK1.kernelSqView (walWitnessGeom.slot (UInt32.ofNat witnessWK1.sqHead))) witnessSqeW := by
    refine ⟨(witnessWK1.sqMem (walWitnessGeom.slot (UInt32.ofNat witnessWK1.sqHead))).latestTimestamp, ?_, by decide⟩
    have hVal : (witnessWK1.sqMem (walWitnessGeom.slot (UInt32.ofNat witnessWK1.sqHead))).latestValue = witnessSqeW := by decide
    rw [← hVal]; exact List.mem_cons_self
  have hK2 : RAStep witnessWK1 (.kernelConsumeSqe witnessSqeW) witnessWK2 :=
    RAStep.kernelConsumeSqe (by decide) hRead1
  have hInvK2 := (SystemStep.kernelStep (by trivial) hK2).preserves_inv hInvK1
  have hRead2 : (witnessWK2.sqMem (walWitnessGeom.slot (UInt32.ofNat witnessWK2.sqHead))).CanRead
      (witnessWK2.kernelSqView (walWitnessGeom.slot (UInt32.ofNat witnessWK2.sqHead))) witnessSqeF := by
    refine ⟨(witnessWK2.sqMem (walWitnessGeom.slot (UInt32.ofNat witnessWK2.sqHead))).latestTimestamp, ?_, by decide⟩
    have hVal : (witnessWK2.sqMem (walWitnessGeom.slot (UInt32.ofNat witnessWK2.sqHead))).latestValue = witnessSqeF := by decide
    rw [← hVal]; exact List.mem_cons_self
  have hK3 : RAStep witnessWK2 (.kernelConsumeSqe witnessSqeF) witnessWK3 :=
    RAStep.kernelConsumeSqe (by decide) hRead2
  have hInvK3 := (SystemStep.kernelStep (by trivial) hK3).preserves_inv hInvK2
  have hK4 : RAStep witnessWK3 (.kernelExec witnessSqeF witnessCqeF) witnessWK4 := by
    have hInK : witnessWK3.inKernel = [] ++ witnessSqeF :: [witnessSqeW] := by decide
    exact RAStep.kernelExec hInK rfl
  have hInvK4 := (SystemStep.kernelStep (by trivial) hK4).preserves_inv hInvK3
  have hK5 : RAStep witnessWK4 (.kernelExec witnessSqeW witnessCqeW) witnessWK5 :=
    RAStep.kernelExec (pre := []) (post := []) rfl rfl
  have hInvK5 := (SystemStep.kernelStep (by trivial) hK5).preserves_inv hInvK4
  have hK6 : RAStep witnessWK5 (.kernelPostCqe witnessCqeF) witnessWK6 := by
    have hOvf : witnessWK5.overflow = [witnessCqeW] ++ witnessCqeF :: [] := by decide
    exact RAStep.kernelPostCqe (by decide) hOvf
  have hInvK6 := (SystemStep.kernelStep (by trivial) hK6).preserves_inv hInvK5
  have hK7 : RAStep witnessWK6 (.kernelPostCqe witnessCqeW) witnessWK7 :=
    RAStep.kernelPostCqe (pre := []) (post := []) (by decide) rfl
  have hInvK : SystemInv false witnessSysK :=
    (SystemStep.kernelStep (by trivial) hK7).preserves_inv hInvK6
  have hNGWK : NoGenWrap witnessSysK.engine.table 8 := by
    have hAll : ∀ j : Fin witnessSysK.engine.table.slots.size,
        witnessSysK.engine.table.slots[j.val].generation.toNat + 8 < UserData.genLimit := by decide
    intro i hi
    exact hAll ⟨i, hi⟩
  -- Step 4a: First `reapOne` pops `witnessCqeF` (adversarial LIFO: fsync arrives BEFORE writeFixed!)
  have hPop1Ref := exec_tryPopCqe_refines hInvK.worldReach.inv hInvK.worldReach.viewBounded
    hInvK.ringSync hInvK.noFault
  cases hPop1 : (witnessSysK.engine.ring.tryPopCqe (m := RAExecM walWitnessGeom walWitnessGeom)).run witnessSysK.exec with
  | mk popRes1 execR1 =>
    rw [hPop1] at hPop1Ref
    rcases hPop1Ref with ⟨_, _, _, _, _, hPop1Spec⟩
    cases popRes1 with
    | none =>
      exfalso
      rcases hPop1Spec with ⟨_, _hEmpty, hCh, hCt⟩
      have hH0 : witnessWK7.cqHead = 0 := by decide
      have hT2 : witnessWK7.cqTail = 2 := by decide
      change execR1.world.cqHead = witnessWK7.cqHead at hCh
      change execR1.world.cqTail = witnessWK7.cqTail at hCt
      omega
    | some pPop1 =>
      rcases pPop1 with ⟨cqe1, ring1⟩
      rcases hPop1Spec with ⟨_, hCqe1Eq, hHead1, _⟩
      have hCqe1Val : cqe1 = witnessCqeF := by
        rw [hCqe1Eq]; decide
      subst hCqe1Val
      have hComp1Ex : ∃ e1 tbl1, witnessSysK.engine.table.complete witnessCqeF.userData = .ok (e1, tbl1) := by
        cases hC : witnessSysK.engine.table.complete witnessCqeF.userData with
        | error e =>
          have : (witnessSysK.engine.table.complete witnessCqeF.userData).isOk = true := by decide
          rw [hC] at this; cases this
        | ok p => exact ⟨p.1, p.2, rfl⟩
      rcases hComp1Ex with ⟨e1, tbl1, hComp1⟩
      let comp1 : CompletedOp WalOpKind := { token := witnessCqeF.userData, cqe := witnessCqeF, entry := e1 }
      let eng1 : CoreEngine WalOpKind := { ring := ring1, table := tbl1 }
      have hReap1 : (witnessSysK.engine.reapOne (m := RAExecM walWitnessGeom walWitnessGeom)).run witnessSysK.exec =
          (.ok (some (comp1, eng1)), execR1) := by
        unfold CoreEngine.reapOne
        simp only [bind, StateT.bind, StateT.run]
        simp only [StateT.run] at hPop1
        rw [hPop1]
        have hHM : witnessCqeF.hasMore = false := by decide
        simp [hHM, hComp1, comp1, eng1, pure, StateT.pure]
      have hNoWrap1 : ∀ (h : (UserData.slotIndex comp1.token).toNat < witnessSysK.engine.table.slots.size),
          witnessSysK.engine.table.slots[(UserData.slotIndex comp1.token).toNat].generation.toNat + 1 < UserData.genLimit := by
        intro h; have := hNGWK (UserData.slotIndex comp1.token).toNat h; omega
      let sysR1 : SystemState WalOpKind walWitnessGeom walWitnessGeom :=
        { engine := eng1, region := witnessSysK.region, exec := execR1 }
      have hInvR1 : SystemInv false sysR1 := (SystemStep.reapOne hNoWrap1 hReap1).preserves_inv hInvK
      -- Step 4b: Second `reapOne` pops `witnessCqeW`, reclaims & releases pinned DMA slot 0!
      have hPop2Ref := exec_tryPopCqe_refines hInvR1.worldReach.inv hInvR1.worldReach.viewBounded
        hInvR1.ringSync hInvR1.noFault
      cases hPop2 : (sysR1.engine.ring.tryPopCqe (m := RAExecM walWitnessGeom walWitnessGeom)).run sysR1.exec with
      | mk popRes2 execR2 =>
        rw [hPop2] at hPop2Ref
        rcases hPop2Ref with ⟨_, _, _, _, _, hPop2Spec⟩
        cases popRes2 with
        | none =>
          exfalso
          rcases hPop2Spec with ⟨_, _hEq2, hCh2, hCt2⟩
          have hH0 : witnessWK7.cqHead = 0 := by decide
          have hT2 : witnessWK7.cqTail = 2 := by decide
          have hPres1 := exec_tryPopCqe_preserves_cqMem_cqTail hPop1
          have hT1 : execR1.world.cqTail = 2 := hPres1.2.trans hT2
          have hH1 : execR1.world.cqHead = 1 := by
            change execR1.world.cqHead = witnessWK7.cqHead + 1 at hHead1
            omega
          change execR2.world.cqHead = execR1.world.cqHead at hCh2
          change execR2.world.cqTail = execR1.world.cqTail at hCt2
          omega
        | some pPop2 =>
          rcases pPop2 with ⟨cqe2, ring2⟩
          rcases hPop2Spec with ⟨_, hCqe2Eq, _, _⟩
          have hPres1 := exec_tryPopCqe_preserves_cqMem_cqTail hPop1
          have hCqe2Val : cqe2 = witnessCqeW := by
            rw [hCqe2Eq, hHead1, hPres1.1]
            decide
          subst hCqe2Val
          have hTbl1Eq : tbl1 = (match witnessSysK.engine.table.complete witnessCqeF.userData with | .ok p => p.2 | .error _ => witnessSysK.engine.table) := by
            rw [hComp1]
          have hComp2Ex : ∃ e2 tbl2, tbl1.complete witnessCqeW.userData = .ok (e2, tbl2) ∧ tbl2.inFlight = 0 := by
            rw [hTbl1Eq]
            cases hC2 : (match witnessSysK.engine.table.complete witnessCqeF.userData with | .ok p => p.2 | .error _ => witnessSysK.engine.table).complete witnessCqeW.userData with
            | error e =>
              have : ((match witnessSysK.engine.table.complete witnessCqeF.userData with | .ok p => p.2 | .error _ => witnessSysK.engine.table).complete witnessCqeW.userData).isOk = true := by decide
              rw [hC2] at this; cases this
            | ok p =>
              have hZ : (match (match witnessSysK.engine.table.complete witnessCqeF.userData with | .ok p => p.2 | .error _ => witnessSysK.engine.table).complete witnessCqeW.userData with | .ok (_, t) => t.inFlight | .error _ => 99) = 0 := by decide
              rw [hC2] at hZ
              exact ⟨p.1, p.2, rfl, hZ⟩
          rcases hComp2Ex with ⟨e2, tbl2, hComp2, hEngZ⟩
          let comp2 : CompletedOp WalOpKind := { token := witnessCqeW.userData, cqe := witnessCqeW, entry := e2 }
          let eng2 : CoreEngine WalOpKind := { ring := ring2, table := tbl2 }
          have hReap2 : (sysR1.engine.reapOne (m := RAExecM walWitnessGeom walWitnessGeom)).run sysR1.exec =
              (.ok (some (comp2, eng2)), execR2) := by
            unfold CoreEngine.reapOne
            simp only [bind, StateT.bind, StateT.run]
            simp only [StateT.run] at hPop2
            rw [hPop2]
            have hHM : witnessCqeW.hasMore = false := by decide
            simp only [hHM, Bool.false_eq_true, ↓reduceIte, sysR1, eng1, hComp2, comp2, eng2, pure, StateT.pure]
          have hNGWR1 : NoGenWrap sysR1.engine.table 7 := noGenWrap_after_reapOne hNGWK hReap1
          have hNoWrap2 : ∀ (h : (UserData.slotIndex comp2.token).toNat < sysR1.engine.table.slots.size),
              sysR1.engine.table.slots[(UserData.slotIndex comp2.token).toNat].generation.toNat + 1 < UserData.genLimit := by
            intro h; have := hNGWR1 (UserData.slotIndex comp2.token).toNat h; omega
          have hRecEx : ∃ reg1 reg2,
              witnessSysK.region.reclaimFromKernel witnessPending.slot comp2.token = .ok reg1 ∧
              reg1.release witnessPending.slot = .ok reg2 ∧
              reg2.inFlightCount = 0 := by
            cases hRec : witnessSysK.region.reclaimFromKernel witnessPending.slot witnessCqeW.userData with
            | error e =>
              have : (witnessSysK.region.reclaimFromKernel witnessPending.slot witnessCqeW.userData).isOk = true := by decide
              rw [hRec] at this; cases this
            | ok r1 =>
              cases hRel : r1.release witnessPending.slot with
              | error e =>
                have hOkRel : (match witnessSysK.region.reclaimFromKernel witnessPending.slot witnessCqeW.userData with
                    | .ok r => (r.release witnessPending.slot).isOk
                    | .error _ => false) = true := by decide
                simp [hRec, hRel] at hOkRel
                cases hOkRel
              | ok r2 =>
                have hZ : (match witnessSysK.region.reclaimFromKernel witnessPending.slot witnessCqeW.userData with
                    | .ok r => (match r.release witnessPending.slot with | .ok r' => r'.inFlightCount | .error _ => 99)
                    | .error _ => 99) = 0 := by decide
                simp [hRec, hRel] at hZ
                exact ⟨r1, r2, rfl, hRel, hZ⟩
          rcases hRecEx with ⟨reg1, reg2, hRec, hRel, hRegZ⟩
          let sysF : SystemState WalOpKind walWitnessGeom walWitnessGeom :=
            { engine := eng2, region := reg2, exec := execR2 }
          -- Assemble the full `UringWalState.reapLinkedCommit` execution on `witnessSysK`
          -- and apply the capstone composition theorem `uringWal_linkedCommit_safety`!
          have hReapLC :
              ((systemToWalState witnessSysK).reapLinkedCommit (m := RAExecM walWitnessGeom walWitnessGeom) witnessPending).run witnessSysK.exec =
              (.ok (witnessFrameLen, systemToWalState sysF), execR2) := by
            have hFsome : witnessPending.fsyncTok?.isSome = true := by decide
            have hTok1Ne : (witnessCqeF.userData == witnessPending.writeTok) = false := by decide
            have hTok1F : (witnessPending.fsyncTok? == some witnessCqeF.userData) = true := by decide
            have hTok2W : (witnessCqeW.userData == witnessPending.writeTok) = true := by decide
            have hWNonNeg : ¬ (witnessCqeW.res < 0) := by decide
            have hWMatch : (witnessCqeW.res != witnessFrameLen.toInt32) = false := by decide
            have hFNonNeg : ¬ (witnessCqeF.res < 0) := by decide
            have hExpEq : witnessPending.expectedBytes = witnessFrameLen := by decide
            have h0Lt2 : ¬ (0 ≥ 2) := by decide
            have h1Lt2 : ¬ (1 ≥ 2) := by decide
            have hFTokEq : ∃ fT, witnessPending.fsyncTok? = some fT := by
              cases hFT : witnessPending.fsyncTok? with
              | none => rw [hFT] at hFsome; cases hFsome
              | some fT => exact ⟨fT, rfl⟩
            rcases hFTokEq with ⟨fT, hFT⟩
            unfold UringWalState.reapLinkedCommit UringWalState.reapLoop
            simp only [hFsome, h0Lt2, ↓reduceIte, bind, StateT.bind, pure, Pure.pure, StateT.run, systemToWalState]
            simp only [StateT.run] at hReap1 hReap2
            rw [hReap1]
            simp only [comp1, hTok1Ne, Bool.false_eq_true, ↓reduceIte, hTok1F]
            unfold UringWalState.reapLoop
            simp only [Nat.zero_add, h1Lt2, ↓reduceIte, bind, StateT.bind, pure, Pure.pure]
            dsimp only [sysR1] at hReap2
            rw [hReap2]
            simp only [comp2, hTok2W, ↓reduceIte, hRec, hRel]
            unfold UringWalState.reapLoop
            simp only [Nat.le_refl, ↓reduceIte, pure, StateT.pure, Pure.pure,
                       hWNonNeg, hWMatch, Bool.false_eq_true, hFT, hFNonNeg, hExpEq, sysF]
          have hReachK : SystemReach false (walStateToSystem witnessSt2 witnessExec2) witnessSysK :=
            (((((((SystemReach.refl _).step (SystemStep.kernelStep (by trivial) hK1))
              |>.step (SystemStep.kernelStep (by trivial) hK2))
              |>.step (SystemStep.kernelStep (by trivial) hK3))
              |>.step (SystemStep.kernelStep (by trivial) hK4))
              |>.step (SystemStep.kernelStep (by trivial) hK5))
              |>.step (SystemStep.kernelStep (by trivial) hK6))
              |>.step (SystemStep.kernelStep (by trivial) hK7)
          have hSafe := uringWal_linkedCommit_safety (by decide) (SystemReach.refl witnessSys0)
            hAlloc hSubRun hReachK hNGWK hReapLC
          have hInvF : SystemInv false sysF := hSafe.1
          have hClean : (systemToWalState sysF).isCleanForTeardown = true := by
            simp [systemToWalState, UringWalState.isCleanForTeardown, sysF, eng2, CoreEngine.inFlightCount, hRegZ, hEngZ]
          exact ⟨sysF, hInvF, hInvF.noFault, hClean, hRegZ, hEngZ⟩

end Uring.Spec.Daemon
