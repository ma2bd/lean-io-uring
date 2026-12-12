/-
  Uring/Spec/Sqpoll.lean

  T11: Dekker-Style Memory-Ordering Verification of `IORING_SETUP_SQPOLL`
       (`IORING_SQ_NEED_WAKEUP` Wakeup Protocol).

  In Linux `io_uring`'s `SQPOLL` mode, a background kernel polling thread consumes SQEs
  without requiring `io_uring_enter`. When idle, the kernel thread parks via the Dekker pattern:
    - Kernel:    `store(sq_flags := NEED_WAKEUP)` → `smp_mb()` → `load(sq_tail)` → sleep if empty
    - Userspace: `store(sq_tail := tail + 1)`     → `smp_mb()` → `load(sq_flags)` → wakeup if set

  We model BOTH the properly fenced Dekker protocol (`SqpollFencedStep`) and a store-buffer
  reordered unfenced protocol (`SqpollUnfencedStep`) and prove in 100% pure Lean 4:
    - T11a (`T11a_sqpoll_no_lost_wakeup`): With full store-load ordering, it is impossible for
      an unconsumed SQE (`sqHead < sqTail`) to exist while the kernel is sleeping AND userspace
      skipped calling `IORING_ENTER_SQ_WAKEUP` (zero lost wakeups).
    - T11b (`T11b_sqpoll_without_barrier_loses_wakeup`): Removing the store-load barrier allows
      a constructive reachable deadlock trace where `sqHead < sqTail`, the kernel sleeps, AND
      userspace observes `NEED_WAKEUP = false` (lost wakeup!).
-/
import Uring.ABI

namespace Uring.Spec

/-- Phase of the kernel `io_sq_thread` sleep-entry Dekker sequence. -/
inductive KernelPollPhase where
  /-- Kernel poller is actively running (`NEED_WAKEUP = false`). -/
  | polling
  /-- Kernel has published `IORING_SQ_NEED_WAKEUP = true` and is about to re-check `sqTail`. -/
  | armedWakeup
  /-- Kernel observed `sqHead == sqTail` after arming `NEED_WAKEUP` and parked asleep. -/
  | sleeping
  deriving Repr, DecidableEq

/-- Phase of a userspace `SQPOLL` submission + wakeup-check sequence. -/
inductive UserPollPhase where
  /-- Userspace has no unchecked submission in progress. -/
  | idle
  /-- Userspace has published `sqTail` and has not yet loaded `sqFlags` to check `NEED_WAKEUP`. -/
  | publishedTail
  /-- Userspace loaded `sqFlags` and observed `NEED_WAKEUP = false`, skipping `io_uring_enter`. -/
  | skippedWakeup
  /-- Userspace loaded `sqFlags`, observed `NEED_WAKEUP = true`, and must/will issue `SQ_WAKEUP`. -/
  | mustWakeup
  deriving Repr, DecidableEq

/-- State of the properly fenced Dekker `IORING_SETUP_SQPOLL` wakeup protocol. -/
structure SqpollState where
  /-- Shared kernel SQ consumer cursor (`sq_head`). -/
  sqHead     : Nat := 0
  /-- Shared userspace SQ producer cursor (`sq_tail`). -/
  sqTail     : Nat := 0
  /-- Shared `IORING_SQ_NEED_WAKEUP` flag in `sq_flags`. -/
  needWakeup : Bool := false
  /-- Current phase of the kernel `io_sq_thread`. -/
  kPhase     : KernelPollPhase := .polling
  /-- Current phase of userspace submission/wakeup check. -/
  uPhase     : UserPollPhase := .idle
  deriving Repr, DecidableEq

namespace SqpollState

/-- Initial idle `SQPOLL` state (`sqHead = sqTail = 0`, kernel polling, `NEED_WAKEUP = false`). -/
def init : SqpollState := {}

end SqpollState

/-- Events of the fenced `IORING_SETUP_SQPOLL` Dekker protocol. -/
inductive SqpollEvent where
  /-- Userspace publishes a new SQE (`sqTail := sqTail + 1`) followed by a full store-load fence. -/
  | userPublishSqe
  /-- Userspace loads `sq_flags` after the full fence and decides whether `SQ_WAKEUP` is needed. -/
  | userCheckFlags
  /-- Userspace invokes `io_uring_enter(IORING_ENTER_SQ_WAKEUP)`, waking the kernel thread. -/
  | userEnterWakeup
  /-- Kernel arms `IORING_SQ_NEED_WAKEUP := true` followed by a full store-load fence. -/
  | kernelArmWakeup
  /-- Kernel re-checks `sqHead == sqTail` after the full fence and parks asleep if empty. -/
  | kernelSleepIfEmpty
  /-- Kernel sees `sqHead < sqTail` after arming `NEED_WAKEUP`, aborts sleep, and resumes polling. -/
  | kernelAbortSleep
  /-- Kernel consumes one pending SQE (`sqHead := sqHead + 1`) while actively polling. -/
  | kernelConsumeSqe
  deriving Repr, DecidableEq

/-- Single-step transition relation for the fenced `IORING_SETUP_SQPOLL` Dekker protocol. -/
inductive SqpollFencedStep : SqpollState → SqpollEvent → SqpollState → Prop where
  /-- Userspace publishes a new SQE (`sqTail + 1`) and enters `publishedTail` to check `sqFlags`. -/
  | userPublishSqe {s : SqpollState} :
      SqpollFencedStep s .userPublishSqe {
        s with
        sqTail := s.sqTail + 1
        uPhase := .publishedTail
      }
  /-- After the full store-load fence, userspace reads the coherent `needWakeup` flag. -/
  | userCheckFlags {s : SqpollState} (hU : s.uPhase = .publishedTail) :
      SqpollFencedStep s .userCheckFlags {
        s with
        uPhase := if s.needWakeup then .mustWakeup else .skippedWakeup
      }
  /-- Userspace issues `IORING_ENTER_SQ_WAKEUP`, waking the kernel and clearing `needWakeup`. -/
  | userEnterWakeup {s : SqpollState} (hU : s.uPhase = .mustWakeup) :
      SqpollFencedStep s .userEnterWakeup {
        s with
        needWakeup := false
        kPhase     := .polling
        uPhase     := .idle
      }
  /-- Kernel sets `needWakeup := true` (with full fence) before checking whether SQ is empty. -/
  | kernelArmWakeup {s : SqpollState} (hK : s.kPhase = .polling) :
      SqpollFencedStep s .kernelArmWakeup {
        s with
        needWakeup := true
        kPhase     := .armedWakeup
      }
  /-- After the full store-load fence, kernel checks `sqHead == sqTail` and parks only if empty. -/
  | kernelSleepIfEmpty {s : SqpollState}
      (hK : s.kPhase = .armedWakeup)
      (hEmpty : s.sqHead = s.sqTail) :
      SqpollFencedStep s .kernelSleepIfEmpty {
        s with
        kPhase := .sleeping
      }
  /-- Kernel detects `sqHead < sqTail` after arming `needWakeup`, clears the flag, and stays awake. -/
  | kernelAbortSleep {s : SqpollState}
      (hK : s.kPhase = .armedWakeup)
      (hNonEmpty : s.sqHead < s.sqTail) :
      SqpollFencedStep s .kernelAbortSleep {
        s with
        needWakeup := false
        kPhase     := .polling
      }
  /-- While polling, kernel consumes one pending SQE (`sqHead + 1`). -/
  | kernelConsumeSqe {s : SqpollState}
      (hK : s.kPhase = .polling)
      (hAvail : s.sqHead < s.sqTail) :
      SqpollFencedStep s .kernelConsumeSqe {
        s with
        sqHead := s.sqHead + 1
      }

/-- Reflexive-transitive reachability for the fenced `SQPOLL` protocol. -/
inductive SqpollFencedReach : SqpollState → SqpollState → Prop where
  /-- Zero-step reachability (reflexivity). -/
  | refl (s : SqpollState) : SqpollFencedReach s s
  /-- Append one `SqpollFencedStep` transition. -/
  | step {s₁ s₂ s₃ : SqpollState} {e : SqpollEvent} :
      SqpollFencedReach s₁ s₂ → SqpollFencedStep s₂ e s₃ → SqpollFencedReach s₁ s₃

/-- Master Dekker invariant for `IORING_SETUP_SQPOLL`. -/
structure SqpollInv (s : SqpollState) : Prop where
  /-- Consumer cursor never exceeds producer cursor. -/
  headLeTail       : s.sqHead ≤ s.sqTail
  /-- `needWakeup` is true iff the kernel is armed to sleep or already sleeping. -/
  flagMatchesPhase : s.needWakeup = (s.kPhase != .polling)
  /-- Dekker exclusion: the kernel cannot be sleeping while there is an unconsumed SQE AND
      userspace has already skipped wakeup (`skippedWakeup` or `idle`). -/
  noLostWakeup     : s.sqHead < s.sqTail → s.kPhase = .sleeping →
                       s.uPhase = .publishedTail ∨ s.uPhase = .mustWakeup

/-- Initial state `SqpollState.init` satisfies `SqpollInv`. -/
theorem SqpollInv.init : SqpollInv SqpollState.init where
  headLeTail       := Nat.le_refl 0
  flagMatchesPhase := rfl
  noLostWakeup     := fun h _ => by dsimp [SqpollState.init] at h; omega

/-- Every fenced `SqpollFencedStep` preserves `SqpollInv`. -/
theorem SqpollFencedStep.preserves_inv {s s' : SqpollState} {e : SqpollEvent}
    (hInv : SqpollInv s) (hStep : SqpollFencedStep s e s') : SqpollInv s' := by
  cases hStep with
  | userPublishSqe =>
    exact ⟨by dsimp only; have := hInv.headLeTail; omega, hInv.flagMatchesPhase,
           fun _ _ => Or.inl rfl⟩
  | userCheckFlags hU =>
    refine ⟨hInv.headLeTail, hInv.flagMatchesPhase, ?_⟩
    intro _ hSleep
    have hFlag : s.needWakeup = true := by
      rw [hInv.flagMatchesPhase, hSleep]; rfl
    right
    simp [hFlag]
  | userEnterWakeup _ =>
    exact ⟨hInv.headLeTail, rfl, fun _ hSleep => nomatch hSleep⟩
  | kernelArmWakeup _ =>
    exact ⟨hInv.headLeTail, rfl, fun _ hSleep => nomatch hSleep⟩
  | kernelSleepIfEmpty hK hEmpty =>
    refine ⟨hInv.headLeTail, ?_, fun hLt _ => by dsimp only at hLt; omega⟩
    dsimp only
    rw [hInv.flagMatchesPhase, hK]
    rfl
  | kernelAbortSleep _ _ =>
    exact ⟨hInv.headLeTail, rfl, fun _ hSleep => nomatch hSleep⟩
  | kernelConsumeSqe hK hAvail =>
    exact ⟨by dsimp only; omega, hInv.flagMatchesPhase,
           fun _ hSleep => by dsimp only at hSleep; rw [hK] at hSleep; cases hSleep⟩

/-- Every reachable state of `SqpollFencedReach` satisfies `SqpollInv`. -/
theorem SqpollFencedReach.inv {s : SqpollState}
    (hReach : SqpollFencedReach SqpollState.init s) : SqpollInv s := by
  induction hReach with
  | refl => exact SqpollInv.init
  | step _ hS ih => exact hS.preserves_inv ih

/--
  **T11a (`SQPOLL` No-Lost-Wakeup Theorem):**
  In every state reachable under the fenced Dekker `IORING_SETUP_SQPOLL` protocol,
  it is **impossible** for an unconsumed SQE (`s.sqHead < s.sqTail`) to be stranded with
  the kernel asleep (`s.kPhase = .sleeping`) and userspace having skipped `IORING_ENTER_SQ_WAKEUP`
  (`s.uPhase = .skippedWakeup`). Userspace is guaranteed either to still have its check pending
  (`publishedTail`, where it will observe `needWakeup = true`) or to already be in `mustWakeup`.
-/
theorem T11a_sqpoll_no_lost_wakeup {s : SqpollState}
    (hReach : SqpollFencedReach SqpollState.init s)
    (hPending : s.sqHead < s.sqTail)
    (hSleeping : s.kPhase = .sleeping) :
    s.uPhase ≠ .skippedWakeup ∧ s.needWakeup = true := by
  have hInv : SqpollInv s := hReach.inv
  have hU := hInv.noLostWakeup hPending hSleeping
  have hFlag : s.needWakeup = true := by rw [hInv.flagMatchesPhase, hSleeping]; rfl
  refine ⟨?_, hFlag⟩
  rcases hU with h1 | h2
  · rw [h1]; decide
  · rw [h2]; decide

/-! ### Negative Counterexample: Omitting the Store-Load Barrier Loses Wakeups (T11b) -/

/--
  Weak-memory store-buffer state modeling `SQPOLL` WITHOUT a full store-load (`smp_mb`) barrier:
  userspace's `sqTail` write and kernel's `needWakeup` write can sit in local store buffers
  while each agent's subsequent load reads the stale coherent memory value!
-/
structure UnfencedSqpollState where
  /-- Coherent memory `sqHead`. -/
  memSqHead     : Nat := 0
  /-- Coherent memory `sqTail` (lags behind `userBufSqTail` while store-buffered). -/
  memSqTail     : Nat := 0
  /-- Userspace's local buffered `sqTail` write (not yet drained to coherent memory). -/
  userBufSqTail : Nat := 0
  /-- Coherent memory `needWakeup` flag (lags behind `kernBufWakeup` while store-buffered). -/
  memNeedWakeup : Bool := false
  /-- Kernel's local buffered `needWakeup` write (not yet drained to coherent memory). -/
  kernBufWakeup : Bool := false
  /-- Whether the kernel thread parked asleep after reading stale `memSqTail`. -/
  kSleeping     : Bool := false
  /-- Whether userspace skipped `IORING_ENTER_SQ_WAKEUP` after reading stale `memNeedWakeup`. -/
  uSkipped      : Bool := false
  deriving Repr, DecidableEq

/-- Store-buffer transitions for unfenced `SQPOLL` (modeling TSO / ARM64 store-load reordering). -/
inductive UnfencedSqpollStep : UnfencedSqpollState → UnfencedSqpollState → Prop where
  /-- Userspace buffers a write `sqTail := sqTail + 1` in its local store buffer. -/
  | userBufferSqTail {s : UnfencedSqpollState} :
      UnfencedSqpollStep s { s with userBufSqTail := s.userBufSqTail + 1 }
  /-- Kernel buffers `needWakeup := true` in its local store buffer. -/
  | kernelBufferWakeup {s : UnfencedSqpollState} :
      UnfencedSqpollStep s { s with kernBufWakeup := true }
  /-- Userspace loads `memNeedWakeup` BEFORE its own store buffer drains (`false` → skips wakeup!). -/
  | userLoadStaleFlags {s : UnfencedSqpollState} (hF : s.memNeedWakeup = false) :
      UnfencedSqpollStep s { s with uSkipped := true }
  /-- Kernel loads `memSqTail` BEFORE its own store buffer drains (`memSqHead = memSqTail` → sleeps!). -/
  | kernelLoadStaleTailAndSleep {s : UnfencedSqpollState} (hE : s.memSqHead = s.memSqTail) :
      UnfencedSqpollStep s { s with kSleeping := true }
  /-- Both local store buffers later drain to coherent memory. -/
  | drainBuffers {s : UnfencedSqpollState} :
      UnfencedSqpollStep s {
        s with
        memSqTail     := s.userBufSqTail
        memNeedWakeup := s.kernBufWakeup
      }

/-- Reflexive-transitive reachability for the unfenced store-buffer `SQPOLL` model. -/
inductive UnfencedSqpollReach : UnfencedSqpollState → UnfencedSqpollState → Prop where
  /-- Zero-step reachability. -/
  | refl (s : UnfencedSqpollState) : UnfencedSqpollReach s s
  /-- Append one `UnfencedSqpollStep` transition. -/
  | step {s₁ s₂ s₃ : UnfencedSqpollState} :
      UnfencedSqpollReach s₁ s₂ → UnfencedSqpollStep s₂ s₃ → UnfencedSqpollReach s₁ s₃

/--
  **T11b (Negative Counterexample — Unfenced `SQPOLL` Suffers Lost Wakeups):**
  Without a store-load barrier (`smp_mb`) between `store(sq_tail)` and `load(sq_flags)`,
  there exists a reachable deadlock state where an unconsumed SQE sits in coherent memory
  (`memSqHead < memSqTail`), the kernel poller is parked asleep (`kSleeping = true`), AND
  userspace observed `NEED_WAKEUP = false` and skipped `IORING_ENTER_SQ_WAKEUP` (`uSkipped = true`).
-/
theorem T11b_sqpoll_without_barrier_loses_wakeup :
    ∃ s, UnfencedSqpollReach {} s ∧
      s.memSqHead < s.memSqTail ∧
      s.kSleeping = true ∧
      s.uSkipped = true := by
  let s0 : UnfencedSqpollState := {}
  let s1 : UnfencedSqpollState := { s0 with userBufSqTail := 1 }
  let s2 : UnfencedSqpollState := { s1 with kernBufWakeup := true }
  let s3 : UnfencedSqpollState := { s2 with uSkipped := true }
  let s4 : UnfencedSqpollState := { s3 with kSleeping := true }
  let s5 : UnfencedSqpollState := { s4 with memSqTail := 1, memNeedWakeup := true }
  refine ⟨s5, ?_, by decide, rfl, rfl⟩
  exact .step
    (.step
      (.step
        (.step
          (.step (.refl s0) .userBufferSqTail)
          .kernelBufferWakeup)
        (.userLoadStaleFlags rfl))
      (.kernelLoadStaleTailAndSleep rfl))
    .drainBuffers

end Uring.Spec
