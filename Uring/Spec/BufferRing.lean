/-
  Uring/Spec/BufferRing.lean

  T10: Weak-Memory Release-Acquire Verification of Provided Buffer Rings
       (`IORING_REGISTER_PBUF_RING` + `IOSQE_BUFFER_SELECT`).

  Models the *third* SPSC lock-free ring in Linux `io_uring`, faithfully matching the
  16-bit `uint16_t tail` field of `struct io_uring_buf_ring` (max 32,768 entries,
  `g.log2Cap ≤ 15`, pinned in `c/abi_check.c`):
    - Userspace is the sole producer of buffer descriptors (`pbufTail`, published via
      `store_release(br->tail)` as a wrapping `UInt16`).
    - The Linux kernel is the sole consumer (`pbufHead`, advancing as it selects a
      buffer `bid` for an `IOSQE_BUFFER_SELECT` recv/read and delivers `bid` in a CQE).

  Proves in 100% pure Lean 4 (zero sorry, zero Mathlib, zero external solvers):
    - T10a: Boundedness & **16-bit (`UInt16`)** modular wrap-around safety of `br->tail`.
    - T10b: Disjoint descriptor-slot ownership (zero descriptor-tearing races) AND
            strict `bid` uniqueness/disjointness (zero double-allocation of buffer IDs
            between the active kernel ring and userspace-held CQE buffers).
    - T10c: Release-Acquire descriptor visibility (kernel never reads a stale descriptor).
    - T10d: Negative counterexample showing that replacing `store_release(br->tail)`
            with a relaxed store allows the kernel to observe a stale descriptor.
-/
import Uring.ABI
import Uring.Spec.Modular
import Uring.Spec.RAView
import Uring.Spec.Proofs

namespace Uring.Spec

/-- Logical descriptor stored in a single `struct io_uring_buf` ring slot. -/
structure BufferDesc where
  /-- Base pinned memory address of the provided buffer. -/
  addr : UInt64 := 0
  /-- Byte capacity of the provided buffer. -/
  len  : UInt32 := 0
  /-- Unique buffer identifier echoed back in `RawCqe.bufferId?`. -/
  bid  : UInt16 := 0
  deriving Repr, DecidableEq, Inhabited

/-- Concrete 16-bit wrapping difference `(tail - head).toNat` matching `struct io_uring_buf_ring.tail` (`__u16`). -/
def pbufLiveCount16 (h t : UInt16) : Nat := (t - h).toNat

/-- Concrete 16-bit slot index `(idx.toUInt32 &&& g.mask)` matching `c/uring_shim.c`. -/
def pbufSlot16 (g : RingGeometry) (idx : UInt16) : Fin g.cap := g.slot idx.toUInt32

/-- For any provided buffer ring (`g.log2Cap ≤ 15`, i.e., `g.cap ≤ 32768`), `g.cap < UInt16.size`. -/
theorem pbuf_cap_lt_uint16_size (g : RingGeometry) (h16 : g.log2Cap ≤ 15) :
    g.cap < UInt16.size := by
  rw [cap_eq_two_pow]
  have hPow : 2 ^ g.log2Cap ≤ 2 ^ 15 := Nat.pow_le_pow_right (by decide) h16
  have hSize : UInt16.size = 65536 := rfl
  omega

/-- For any provided buffer ring (`g.log2Cap ≤ 15`), `g.cap` divides `UInt16.size` (`2^16`). -/
theorem pbuf_cap_dvd_uint16_size (g : RingGeometry) (h16 : g.log2Cap ≤ 15) :
    g.cap ∣ UInt16.size := by
  rw [cap_eq_two_pow]
  have hSize : UInt16.size = 2 ^ 16 := rfl
  rw [hSize]
  exact Nat.pow_dvd_pow 2 (by omega)

/-- Exact 16-bit modular wrap-around difference across the `2^16` boundary for `br->tail`. -/
theorem pbufLiveCount16_ofNat_eq (g : RingGeometry) (h16 : g.log2Cap ≤ 15) {h t : Nat}
    (hle : h ≤ t) (hbound : t - h ≤ g.cap) :
    pbufLiveCount16 (UInt16.ofNat h) (UInt16.ofNat t) = t - h := by
  unfold pbufLiveCount16
  have hLt : t - h < UInt16.size := Nat.lt_of_le_of_lt hbound (pbuf_cap_lt_uint16_size g h16)
  have hSub : t = h + (t - h) := by omega
  rw [hSub, UInt16.toNat_sub, UInt16.toNat_ofNat', UInt16.toNat_ofNat']
  have hSizePos : 0 < UInt16.size := by decide
  have h1 : (h + (t - h)) % UInt16.size =
            (h % UInt16.size + (t - h) % UInt16.size) % UInt16.size := Nat.add_mod _ _ _
  rw [h1, Nat.mod_eq_of_lt hLt]
  have hm : h % UInt16.size < UInt16.size := Nat.mod_lt h hSizePos
  by_cases hWrap : h % UInt16.size + (t - h) < UInt16.size
  · rw [Nat.mod_eq_of_lt hWrap]
    have hArg : UInt16.size - h % UInt16.size + (h % UInt16.size + (t - h)) =
                UInt16.size + (t - h) := by omega
    rw [hArg, Nat.add_mod_left, Nat.mod_eq_of_lt hLt]
    omega
  · have hMod : (h % UInt16.size + (t - h)) % UInt16.size =
                h % UInt16.size + (t - h) - UInt16.size := by
      rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)]
    rw [hMod]
    have hArg : UInt16.size - h % UInt16.size + (h % UInt16.size + (t - h) - UInt16.size) =
                t - h := by omega
    rw [hArg, Nat.mod_eq_of_lt hLt]
    omega

/-- Masking the 16-bit wrapping cursor `UInt16.ofNat n` yields the exact slot `n % g.cap`
    and agrees with `g.slot (UInt32.ofNat n)`. -/
theorem pbufSlot16_ofNat_eq (g : RingGeometry) (h16 : g.log2Cap ≤ 15) (n : Nat) :
    pbufSlot16 g (UInt16.ofNat n) = g.slot (UInt32.ofNat n) := by
  apply Fin.ext
  unfold pbufSlot16
  change ((UInt16.ofNat n).toUInt32 &&& g.mask).toNat = (g.slot (UInt32.ofNat n)).val
  rw [slot_ofNat_val, UInt32.toNat_and, UInt16.toNat_toUInt32, UInt16.toNat_ofNat',
      g.mask_toNat, cap_eq_two_pow, Nat.and_two_pow_sub_one_eq_mod]
  have hDvd : 2 ^ g.log2Cap ∣ UInt16.size := by
    rw [← cap_eq_two_pow]
    exact pbuf_cap_dvd_uint16_size g h16
  exact Nat.mod_mod_of_dvd n hDvd

/-- Weak-memory Release-Acquire state of a `g.cap`-entry Provided Buffer Ring (`IORING_REGISTER_PBUF_RING`). -/
structure PBufWorld (g : RingGeometry) where
  /-- Kernel consumer cursor (next descriptor slot the kernel will select). -/
  pbufHead         : Nat := 0
  /-- Kernel's cached view of userspace's published `pbufTail` (`load_acquire`). -/
  kernelCachedTail : Nat := 0
  /-- Userspace producer cursor published via `store_release(br->tail)`. -/
  pbufTail         : Nat := 0
  /-- Visibility view released alongside `pbufTail`. -/
  tailReleaseView  : SlotView g.cap := SlotView.zero g.cap
  /-- Userspace per-slot descriptor visibility view. -/
  userView         : SlotView g.cap := SlotView.zero g.cap
  /-- Kernel per-slot descriptor visibility view. -/
  kernelView       : SlotView g.cap := SlotView.zero g.cap
  /-- Shared non-atomic `struct io_uring_buf` descriptor slots with full write histories. -/
  mem              : Fin g.cap → SlotHistory BufferDesc := fun _ => SlotHistory.init
  /-- Buffer IDs currently checked out to userspace (delivered in CQEs, awaiting recycle). -/
  userHeldBids     : List UInt16 := []

namespace PBufWorld

/-- Empty initial provided buffer ring state (before userspace populates/recycles buffers). -/
def init (g : RingGeometry) : PBufWorld g := {}

/-- Helper: write a new `BufferDesc` to slot `s`, advancing its history timestamp by 1. -/
def writeMem {g : RingGeometry} (w : PBufWorld g) (s : Fin g.cap) (d : BufferDesc) :
    Fin g.cap → SlotHistory BufferDesc :=
  fun i => if i = s then (w.mem s).write d else w.mem i

/-- Ordered list of live `BufferDesc`s currently owned by the kernel in `[pbufHead, pbufTail)`. -/
def activeWindow {g : RingGeometry} (w : PBufWorld g) : List BufferDesc :=
  windowVals g w.mem w.pbufHead w.pbufTail

/-- Buffer IDs currently sitting in the active kernel-owned ring window `[pbufHead, pbufTail)`. -/
def activeBids {g : RingGeometry} (w : PBufWorld g) : List UInt16 :=
  w.activeWindow.map (·.bid)

end PBufWorld

/-- Events of the Provided Buffer Ring (`IORING_REGISTER_PBUF_RING`) SPSC transition system. -/
inductive PBufEvent where
  /-- Userspace initially registers a fresh buffer descriptor (never yet active or held)
      and publishes `store_release(br->tail)`. -/
  | userRegister (desc : BufferDesc)
  /-- Userspace recycles a CQE-delivered buffer ID (`desc.bid ∈ userHeldBids`) back into
      the ring and publishes `store_release(br->tail)`. -/
  | userRecycle (desc : BufferDesc)
  /-- Kernel performs `load_acquire(br->tail)` to observe newly published buffers. -/
  | kernelAcquireTail
  /-- Kernel consumes the descriptor at `pbufHead` for an `IOSQE_BUFFER_SELECT` completion. -/
  | kernelConsume (desc : BufferDesc)
  deriving Repr

/-- Single-step weak-memory Release-Acquire transition relation for `PBufWorld`. -/
inductive PBufStep {g : RingGeometry} : PBufWorld g → PBufEvent → PBufWorld g → Prop where
  /-- Userspace populates an initial fresh buffer `desc` (not already in `activeBids` or
      `userHeldBids`) into slot `pbufTail` and publishes `store_release(br->tail)`. -/
  | userRegister {w : PBufWorld g} {desc : BufferDesc}
      (hSpace : w.pbufTail < w.pbufHead + g.cap)
      (hNotActive : desc.bid ∉ w.activeBids)
      (hNotHeld   : desc.bid ∉ w.userHeldBids) :
      PBufStep w (.userRegister desc) {
        w with
        mem             := w.writeMem (g.slot (UInt32.ofNat w.pbufTail)) desc
        userView        := w.userView.update (g.slot (UInt32.ofNat w.pbufTail))
                             ((w.mem (g.slot (UInt32.ofNat w.pbufTail))).latestTimestamp + 1)
        tailReleaseView := w.userView.update (g.slot (UInt32.ofNat w.pbufTail))
                             ((w.mem (g.slot (UInt32.ofNat w.pbufTail))).latestTimestamp + 1)
        pbufTail        := w.pbufTail + 1
      }
  /-- Userspace recycles a buffer `desc` that it currently holds (`userHeldBids = pre ++ bid :: post`)
      back into slot `pbufTail` and publishes `store_release(br->tail)`. -/
  | userRecycle {w : PBufWorld g} {pre post : List UInt16} {desc : BufferDesc}
      (hSpace : w.pbufTail < w.pbufHead + g.cap)
      (hHeld  : w.userHeldBids = pre ++ desc.bid :: post) :
      PBufStep w (.userRecycle desc) {
        w with
        mem             := w.writeMem (g.slot (UInt32.ofNat w.pbufTail)) desc
        userView        := w.userView.update (g.slot (UInt32.ofNat w.pbufTail))
                             ((w.mem (g.slot (UInt32.ofNat w.pbufTail))).latestTimestamp + 1)
        tailReleaseView := w.userView.update (g.slot (UInt32.ofNat w.pbufTail))
                             ((w.mem (g.slot (UInt32.ofNat w.pbufTail))).latestTimestamp + 1)
        pbufTail        := w.pbufTail + 1
        userHeldBids    := pre ++ post
      }
  /-- Kernel acquires `br->tail` (`load_acquire`), merging `tailReleaseView` into `kernelView`. -/
  | kernelAcquireTail {w : PBufWorld g} :
      PBufStep w .kernelAcquireTail {
        w with
        kernelCachedTail := w.pbufTail
        kernelView       := w.kernelView.merge w.tailReleaseView
      }
  /-- Kernel reads the descriptor at `pbufHead` via weak-memory `CanRead`, advances `pbufHead`,
      and hands `desc.bid` to userspace in a CQE (`IORING_CQE_F_BUFFER`). -/
  | kernelConsume {w : PBufWorld g} {desc : BufferDesc}
      (hAvail : w.pbufHead < w.kernelCachedTail)
      (hRead  : (w.mem (g.slot (UInt32.ofNat w.pbufHead))).CanRead
                  (w.kernelView (g.slot (UInt32.ofNat w.pbufHead))) desc) :
      PBufStep w (.kernelConsume desc) {
        w with
        pbufHead     := w.pbufHead + 1
        userHeldBids := desc.bid :: w.userHeldBids
      }

/-- Reflexive-transitive reachability for the Provided Buffer Ring LTS. -/
inductive PBufReach {g : RingGeometry} : PBufWorld g → PBufWorld g → Prop where
  /-- Zero-step reachability (reflexivity). -/
  | refl (w : PBufWorld g) : PBufReach w w
  /-- Append one `PBufStep` transition to a reachable trace. -/
  | step {w₁ w₂ w₃ : PBufWorld g} {e : PBufEvent} :
      PBufReach w₁ w₂ → PBufStep w₂ e w₃ → PBufReach w₁ w₃

/-- Master inductive invariant for Provided Buffer Ring weak-memory & `bid` ownership safety (T10). -/
structure PBufInv {g : RingGeometry} (w : PBufWorld g) : Prop where
  /-- Kernel consumer cursor never leads its cached tail. -/
  headLeCached     : w.pbufHead ≤ w.kernelCachedTail
  /-- Kernel's cached tail never leads userspace's published tail. -/
  cachedLeTail     : w.kernelCachedTail ≤ w.pbufTail
  /-- Live provided descriptor count never exceeds ring capacity `g.cap`. -/
  bounded          : w.pbufTail ≤ w.pbufHead + g.cap
  /-- Every descriptor slot history is well-formed (strictly older timestamps in `older`). -/
  histWellFormed   : ∀ s, (w.mem s).WellFormed
  /-- Userspace view dominates every live slot `[pbufHead, pbufTail)`. -/
  userLive         : ∀ k, w.pbufHead ≤ k → k < w.pbufTail →
                       (w.mem (g.slot (UInt32.ofNat k))).latestTimestamp ≤
                         w.userView (g.slot (UInt32.ofNat k))
  /-- Released `tailReleaseView` dominates every live slot `[pbufHead, pbufTail)`. -/
  tailReleaseLive  : ∀ k, w.pbufHead ≤ k → k < w.pbufTail →
                       (w.mem (g.slot (UInt32.ofNat k))).latestTimestamp ≤
                         w.tailReleaseView (g.slot (UInt32.ofNat k))
  /-- Kernel view dominates every acquired live slot `[pbufHead, kernelCachedTail)`. -/
  kernelLive       : ∀ k, w.pbufHead ≤ k → k < w.kernelCachedTail →
                       (w.mem (g.slot (UInt32.ofNat k))).latestTimestamp ≤
                         w.kernelView (g.slot (UInt32.ofNat k))
  /-- Strict `bid` uniqueness & ownership disjointness across active ring slots and userspace-held buffers. -/
  bidsNodup        : (w.activeBids ++ w.userHeldBids).Nodup

/-- Initial state `PBufWorld.init g` satisfies `PBufInv`. -/
theorem PBufInv.init (g : RingGeometry) : PBufInv (PBufWorld.init g) where
  headLeCached    := Nat.le_refl 0
  cachedLeTail    := Nat.le_refl 0
  bounded         := Nat.zero_le _
  histWellFormed  := fun _ => SlotHistory.WellFormed.init
  userLive        := fun _ h1 h2 => by dsimp [PBufWorld.init] at h1 h2; omega
  tailReleaseLive := fun _ h1 h2 => by dsimp [PBufWorld.init] at h1 h2; omega
  kernelLive      := fun _ h1 h2 => by dsimp [PBufWorld.init] at h1 h2; omega
  bidsNodup       := by simp [PBufWorld.init, PBufWorld.activeBids, PBufWorld.activeWindow, windowVals_empty]

/-- Helper: appending a descriptor at `pbufTail` appends `desc` to `activeWindow`. -/
private theorem pbuf_activeWindow_write {g : RingGeometry} (w : PBufWorld g) (desc : BufferDesc)
    (hLe : w.pbufHead ≤ w.pbufTail) (hSpace : w.pbufTail < w.pbufHead + g.cap) :
    windowVals g (w.writeMem (g.slot (UInt32.ofNat w.pbufTail)) desc) w.pbufHead (w.pbufTail + 1) =
      w.activeWindow ++ [desc] := by
  rw [windowVals_snoc g _ hLe]
  have hDisj := windowVals_write_disjoint g w.mem desc hSpace
  have hFunEq : (fun i => if i = g.slot (UInt32.ofNat w.pbufTail) then
                  (w.mem i).write desc else w.mem i) =
                w.writeMem (g.slot (UInt32.ofNat w.pbufTail)) desc := by
    funext i
    dsimp [PBufWorld.writeMem]
    split <;> simp_all
  rw [← hFunEq, hDisj]
  simp [PBufWorld.activeWindow, SlotHistory.write]

/-- Every `PBufStep` preserves `PBufInv`. -/
theorem PBufStep.preserves_inv {g : RingGeometry} {w w' : PBufWorld g} {e : PBufEvent}
    (hInv : PBufInv w) (hStep : PBufStep w e w') : PBufInv w' := by
  cases hStep with
  | @userRegister desc hSpace hNotActive hNotHeld =>
    let s := g.slot (UInt32.ofNat w.pbufTail)
    have hLe : w.pbufHead ≤ w.pbufTail := Nat.le_trans hInv.headLeCached hInv.cachedLeTail
    have hWin := pbuf_activeWindow_write w desc hLe hSpace
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> dsimp only
    · exact hInv.headLeCached
    · have := hInv.cachedLeTail; omega
    · omega
    · intro i
      dsimp only [PBufWorld.writeMem]
      by_cases hi : i = s
      · subst hi
        rw [ite_eq_left_iff.mpr (fun h => absurd rfl h)]
        exact SlotHistory.WellFormed.write (hInv.histWellFormed _) desc
      · rw [ite_eq_right_iff.mpr (fun h => absurd h hi)]
        exact hInv.histWellFormed i
    · intro k hk1 hk2
      dsimp only [PBufWorld.writeMem]
      by_cases hk : k = w.pbufTail
      · subst hk; simp [SlotHistory.write]
      · have hLt : k < w.pbufTail := by omega
        have hNe : g.slot (UInt32.ofNat k) ≠ s :=
          slot_disjoint_split g hk1 hLt (Nat.le_refl w.pbufTail) hSpace
        rw [ite_eq_right_iff.mpr (fun h => absurd h hNe), SlotView.update_other _ _ hNe]
        exact hInv.userLive k hk1 hLt
    · intro k hk1 hk2
      dsimp only [PBufWorld.writeMem]
      by_cases hk : k = w.pbufTail
      · subst hk; simp [SlotHistory.write]
      · have hLt : k < w.pbufTail := by omega
        have hNe : g.slot (UInt32.ofNat k) ≠ s :=
          slot_disjoint_split g hk1 hLt (Nat.le_refl w.pbufTail) hSpace
        rw [ite_eq_right_iff.mpr (fun h => absurd h hNe), SlotView.update_other _ _ hNe]
        exact hInv.userLive k hk1 hLt
    · intro k hk1 hk2
      dsimp only [PBufWorld.writeMem]
      have hLt : k < w.pbufTail := by have := hInv.cachedLeTail; omega
      have hNe : g.slot (UInt32.ofNat k) ≠ s :=
        slot_disjoint_split g hk1 hLt (Nat.le_refl w.pbufTail) hSpace
      rw [ite_eq_right_iff.mpr (fun h => absurd h hNe)]
      exact hInv.kernelLive k hk1 hk2
    · rw [nodup_iff_count_le_one]
      intro x
      change ((windowVals g (w.writeMem s desc) w.pbufHead (w.pbufTail + 1)).map (·.bid) ++ w.userHeldBids).count x ≤ 1
      rw [hWin, List.map_append, List.map_singleton]
      have hOldCnt := (nodup_iff_count_le_one _).mp hInv.bidsNodup x
      have hOldNotAct : w.activeBids.count desc.bid = 0 := List.count_eq_zero.mpr hNotActive
      have hOldNotHeld : w.userHeldBids.count desc.bid = 0 := List.count_eq_zero.mpr hNotHeld
      simp only [List.count_append, List.count_singleton] at hOldCnt ⊢
      change w.activeBids.count x + (if desc.bid == x then 1 else 0) + w.userHeldBids.count x ≤ 1
      by_cases hx : desc.bid == x
      · have hEq : desc.bid = x := beq_iff_eq.mp hx
        subst hEq
        simp [hOldNotAct, hOldNotHeld]
      · simp only [hx, Bool.false_eq_true, ↓reduceIte]
        omega
  | @userRecycle pre post desc hSpace hHeld =>
    let s := g.slot (UInt32.ofNat w.pbufTail)
    have hLe : w.pbufHead ≤ w.pbufTail := Nat.le_trans hInv.headLeCached hInv.cachedLeTail
    have hWin := pbuf_activeWindow_write w desc hLe hSpace
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> dsimp only
    · exact hInv.headLeCached
    · have := hInv.cachedLeTail; omega
    · omega
    · intro i
      dsimp only [PBufWorld.writeMem]
      by_cases hi : i = s
      · subst hi
        rw [ite_eq_left_iff.mpr (fun h => absurd rfl h)]
        exact SlotHistory.WellFormed.write (hInv.histWellFormed _) desc
      · rw [ite_eq_right_iff.mpr (fun h => absurd h hi)]
        exact hInv.histWellFormed i
    · intro k hk1 hk2
      dsimp only [PBufWorld.writeMem]
      by_cases hk : k = w.pbufTail
      · subst hk; simp [SlotHistory.write]
      · have hLt : k < w.pbufTail := by omega
        have hNe : g.slot (UInt32.ofNat k) ≠ s :=
          slot_disjoint_split g hk1 hLt (Nat.le_refl w.pbufTail) hSpace
        rw [ite_eq_right_iff.mpr (fun h => absurd h hNe), SlotView.update_other _ _ hNe]
        exact hInv.userLive k hk1 hLt
    · intro k hk1 hk2
      dsimp only [PBufWorld.writeMem]
      by_cases hk : k = w.pbufTail
      · subst hk; simp [SlotHistory.write]
      · have hLt : k < w.pbufTail := by omega
        have hNe : g.slot (UInt32.ofNat k) ≠ s :=
          slot_disjoint_split g hk1 hLt (Nat.le_refl w.pbufTail) hSpace
        rw [ite_eq_right_iff.mpr (fun h => absurd h hNe), SlotView.update_other _ _ hNe]
        exact hInv.userLive k hk1 hLt
    · intro k hk1 hk2
      dsimp only [PBufWorld.writeMem]
      have hLt : k < w.pbufTail := by have := hInv.cachedLeTail; omega
      have hNe : g.slot (UInt32.ofNat k) ≠ s :=
        slot_disjoint_split g hk1 hLt (Nat.le_refl w.pbufTail) hSpace
      rw [ite_eq_right_iff.mpr (fun h => absurd h hNe)]
      exact hInv.kernelLive k hk1 hk2
    · rw [nodup_iff_count_le_one]
      intro x
      change ((windowVals g (w.writeMem s desc) w.pbufHead (w.pbufTail + 1)).map (·.bid) ++ (pre ++ post)).count x ≤ 1
      rw [hWin, List.map_append, List.map_singleton]
      have hOldCnt := (nodup_iff_count_le_one _).mp hInv.bidsNodup x
      rw [hHeld] at hOldCnt
      simp only [List.count_append, List.count_cons, List.count_nil] at hOldCnt ⊢
      change w.activeBids.count x + (0 + (if desc.bid == x then 1 else 0)) + (pre.count x + post.count x) ≤ 1
      omega
  | kernelAcquireTail =>
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, hInv.bidsNodup⟩ <;> dsimp only
    · have := hInv.headLeCached; have := hInv.cachedLeTail; omega
    · exact Nat.le_refl _
    · exact hInv.bounded
    · exact hInv.histWellFormed
    · exact hInv.userLive
    · exact hInv.tailReleaseLive
    · intro k hk1 hk2
      exact Nat.le_trans (hInv.tailReleaseLive k hk1 hk2) (Nat.le_max_right _ _)
  | @kernelConsume desc hAvail hRead =>
    have hDescEq : desc = (w.mem (g.slot (UInt32.ofNat w.pbufHead))).latestValue :=
      SlotHistory.canRead_ge_latest_unique (hInv.histWellFormed _)
        (hInv.kernelLive w.pbufHead (Nat.le_refl _) hAvail) hRead
    have hLt : w.pbufHead < w.pbufTail := by have := hInv.cachedLeTail; omega
    have hWinCons : w.activeWindow = desc :: windowVals g w.mem (w.pbufHead + 1) w.pbufTail := by
      rw [PBufWorld.activeWindow, windowVals_cons g w.mem hLt, ← hDescEq]
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> dsimp only
    · omega
    · exact hInv.cachedLeTail
    · have := hInv.bounded; omega
    · exact hInv.histWellFormed
    · intro k h1 h2; exact hInv.userLive k (by omega) h2
    · intro k h1 h2; exact hInv.tailReleaseLive k (by omega) h2
    · intro k h1 h2; exact hInv.kernelLive k (by omega) h2
    · rw [nodup_iff_count_le_one]
      intro x
      have hOldCnt := (nodup_iff_count_le_one _).mp hInv.bidsNodup x
      unfold PBufWorld.activeBids at hOldCnt ⊢
      rw [hWinCons] at hOldCnt
      change ((windowVals g w.mem (w.pbufHead + 1) w.pbufTail).map (·.bid) ++ desc.bid :: w.userHeldBids).count x ≤ 1
      simp only [List.map_cons, List.count_append, List.count_cons] at hOldCnt ⊢
      omega

/-- Every reachable `PBufWorld` satisfies `PBufInv`. -/
theorem PBufReach.inv {g : RingGeometry} {w : PBufWorld g}
    (hReach : PBufReach (PBufWorld.init g) w) : PBufInv w := by
  induction hReach with
  | refl => exact PBufInv.init g
  | step _ hS ih => exact hS.preserves_inv ih

/--
  **T10a (Provided Buffer Ring Boundedness & 16-Bit `UInt16` Wrap-Around Safety):**
  In every reachable state of a Provided Buffer Ring (`g.log2Cap ≤ 15`, i.e., `≤ 32,768`
  entries matching Linux `IORING_REGISTER_PBUF_RING`), `pbufHead ≤ pbufTail ≤ pbufHead + g.cap`
  and modular **16-bit (`UInt16`)** wrap-around arithmetic on `br->tail` recovers the exact
  live descriptor count and exact ring slot.
-/
theorem T10a_pbuf_bounded_and_wrap_safe {g : RingGeometry} (h16 : g.log2Cap ≤ 15) {w : PBufWorld g}
    (hReach : PBufReach (PBufWorld.init g) w) :
    w.pbufHead ≤ w.pbufTail ∧
    w.pbufTail - w.pbufHead ≤ g.cap ∧
    pbufLiveCount16 (UInt16.ofNat w.pbufHead) (UInt16.ofNat w.pbufTail) =
      w.pbufTail - w.pbufHead := by
  have hInv := hReach.inv
  have hLe : w.pbufHead ≤ w.pbufTail := Nat.le_trans hInv.headLeCached hInv.cachedLeTail
  have hBd : w.pbufTail - w.pbufHead ≤ g.cap := by have := hInv.bounded; omega
  exact ⟨hLe, hBd, pbufLiveCount16_ofNat_eq g h16 hLe hBd⟩

/--
  **T10b (Provided Buffer Ring Disjoint Descriptor-Slot Ownership & Zero `bid` Double-Allocation):**
  In every reachable state of the Provided Buffer Ring (`g.log2Cap ≤ 15`):
    1. Whenever userspace has space (`w.pbufTail < w.pbufHead + g.cap`), its target 16-bit
       descriptor slot `pbufSlot16 g (UInt16.ofNat w.pbufTail)` is strictly disjoint from
       every live kernel-owned descriptor slot `k ∈ [w.pbufHead, w.pbufTail)` (DRF).
    2. All active kernel-ring `bid`s are unique (`w.activeBids.Nodup`), all userspace-held
       `bid`s are unique (`w.userHeldBids.Nodup`), and NO `bid` is simultaneously present in
       the active kernel ring and held by userspace (`b ∈ w.userHeldBids → b ∉ w.activeBids`).
-/
theorem T10b_pbuf_disjoint_slot_ownership {g : RingGeometry} (h16 : g.log2Cap ≤ 15) {w : PBufWorld g}
    (hReach : PBufReach (PBufWorld.init g) w) :
    (w.pbufTail < w.pbufHead + g.cap →
      ∀ {k : Nat}, w.pbufHead ≤ k → k < w.pbufTail →
        pbufSlot16 g (UInt16.ofNat k) ≠ pbufSlot16 g (UInt16.ofNat w.pbufTail)) ∧
    w.activeBids.Nodup ∧
    w.userHeldBids.Nodup ∧
    (∀ b ∈ w.userHeldBids, b ∉ w.activeBids) := by
  have hInv := hReach.inv
  have hSplit := List.nodup_append.mp hInv.bidsNodup
  refine ⟨?_, hSplit.1, hSplit.2.1, ?_⟩
  · intro hSpace k hk1 hk2
    rw [pbufSlot16_ofNat_eq g h16 k, pbufSlot16_ofNat_eq g h16 w.pbufTail]
    exact slot_disjoint_split g hk1 hk2 (Nat.le_refl w.pbufTail) hSpace
  · intro b hbHeld hbAct
    exact hSplit.2.2 b hbAct b hbHeld rfl

/--
  **T10c (Provided Buffer Ring Release-Acquire Descriptor Visibility):**
  In every reachable state, whenever the kernel consumes a buffer descriptor at
  `w.pbufHead < w.kernelCachedTail`, its weak-memory `CanRead` uniquely returns the exact
  latest `BufferDesc` published by userspace (zero stale descriptors).
-/
theorem T10c_pbuf_ra_descriptor_visibility {g : RingGeometry} {w : PBufWorld g}
    (hReach : PBufReach (PBufWorld.init g) w)
    (hAvail : w.pbufHead < w.kernelCachedTail)
    {desc : BufferDesc}
    (hRead : (w.mem (g.slot (UInt32.ofNat w.pbufHead))).CanRead
               (w.kernelView (g.slot (UInt32.ofNat w.pbufHead))) desc) :
    desc = (w.mem (g.slot (UInt32.ofNat w.pbufHead))).latestValue := by
  have hInv := hReach.inv
  exact SlotHistory.canRead_ge_latest_unique
    (hInv.histWellFormed _)
    (hInv.kernelLive w.pbufHead (Nat.le_refl _) hAvail)
    hRead

/-- Buggy relaxed recycle step: advances `pbufTail` WITHOUT releasing `userView`. -/
def buggyRelaxedRecycle {g : RingGeometry} (w : PBufWorld g) (desc : BufferDesc) : PBufWorld g :=
  let s := g.slot (UInt32.ofNat w.pbufTail)
  { w with
    mem      := w.writeMem s desc
    userView := w.userView.update s ((w.mem s).latestTimestamp + 1)
    pbufTail := w.pbufTail + 1 }

/--
  **T10d (Negative Counterexample — Relaxed `pbufTail` Store Breaks Descriptor Visibility):**
  If userspace replaces `store_release(br->tail)` with a relaxed store (forgetting to release
  `userView`), then even after the kernel acquires `pbufTail`, the kernel can legally observe
  a stale `default` descriptor (`bid = 0, addr = 0`) instead of the recycled descriptor
  (`bid = 7, addr = 0x1000`).
-/
theorem T10d_relaxed_pbuf_tail_loses_descriptor :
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
    (default : BufferDesc) ≠ desc := by
  dsimp only [buggyRelaxedRecycle, PBufWorld.init, PBufWorld.writeMem,
              SlotHistory.init, SlotHistory.write, SlotView.zero, SlotView.merge]
  refine ⟨by decide, ?_, by decide⟩
  have hView0 : max 0 0 = 0 := rfl
  rw [hView0]
  simp only [↓reduceIte]
  exact SlotHistory.canRead_zero_older List.mem_cons_self

end Uring.Spec
