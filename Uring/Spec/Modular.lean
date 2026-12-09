/-
  Uring/Spec/Modular.lean

  Theorem T1 (Boundedness & 32-Bit Modular Wrap-Around Safety):
  Proves that free-running `UInt32` ring cursors wrapping modulo 2^32 faithfully
  implement unbounded monotonic `Nat` indices for any power-of-two `RingGeometry`:
    1. `(UInt32.ofNat t - UInt32.ofNat h).toNat = t - h` whenever `h ≤ t ≤ h + cap`
       (even when `h < 2^32 ≤ t`!).
    2. `(g.slot (UInt32.ofNat n)).val = n % g.cap` (bitwise mask = modulo `cap`).
    3. Slot injectivity within any half-open window `[h, h + cap)` (zero slot aliasing).
-/
import Uring.ABI

namespace Uring.Spec

/-- `g.cap` equals `2 ^ g.log2Cap`. -/
theorem cap_eq_two_pow (g : RingGeometry) : g.cap = 2 ^ g.log2Cap := by
  unfold RingGeometry.cap
  simp [Nat.shiftLeft_eq]

/-- `g.cap` divides `UInt32.size` (`2^32`). -/
theorem cap_dvd_uint32_size (g : RingGeometry) : g.cap ∣ UInt32.size := by
  rw [cap_eq_two_pow]
  have hSize : UInt32.size = 2 ^ 32 := rfl
  rw [hSize]
  have hLe : g.log2Cap ≤ 32 := Nat.le_trans g.hMax (by decide)
  exact Nat.pow_dvd_pow 2 hLe

/-- `g.cap` is strictly less than `UInt32.size`. -/
theorem cap_lt_uint32_size (g : RingGeometry) : g.cap < UInt32.size := by
  have hMax := g.cap_le_max
  have hSize : UInt32.size = 4294967296 := rfl
  omega

/-- Helper: `(UInt32.ofNat n).toNat = n % UInt32.size`. -/
theorem uint32_toNat_ofNat (n : Nat) : (UInt32.ofNat n).toNat = n % UInt32.size := by
  simp [UInt32.toNat_ofNat']

/--
  **T1a (Wrap-Around Exact Difference):**
  For unbounded monotonic ghost indices `h ≤ t` with `t - h ≤ g.cap`,
  the concrete 32-bit wrapping subtraction `(UInt32.ofNat t - UInt32.ofNat h).toNat`
  equals the exact natural difference `t - h`, even across the `2^32` wrap-around boundary!
-/
theorem liveCount_ofNat_eq (g : RingGeometry) {h t : Nat}
    (hle : h ≤ t) (hbound : t - h ≤ g.cap) :
    RingGeometry.liveCount (UInt32.ofNat h) (UInt32.ofNat t) = t - h := by
  unfold RingGeometry.liveCount
  have hLt : t - h < UInt32.size := Nat.lt_of_le_of_lt hbound (cap_lt_uint32_size g)
  have hSub : t = h + (t - h) := by omega
  rw [hSub, UInt32.toNat_sub, uint32_toNat_ofNat, uint32_toNat_ofNat]
  have hSizePos : 0 < UInt32.size := by decide
  have h1 : (h + (t - h)) % UInt32.size =
            (h % UInt32.size + (t - h) % UInt32.size) % UInt32.size := Nat.add_mod _ _ _
  rw [h1, Nat.mod_eq_of_lt hLt]
  have hm : h % UInt32.size < UInt32.size := Nat.mod_lt h hSizePos
  by_cases hWrap : h % UInt32.size + (t - h) < UInt32.size
  · rw [Nat.mod_eq_of_lt hWrap]
    have hArg : UInt32.size - h % UInt32.size + (h % UInt32.size + (t - h)) =
                UInt32.size + (t - h) := by omega
    rw [hArg, Nat.add_mod_left, Nat.mod_eq_of_lt hLt]
    omega
  · have hMod : (h % UInt32.size + (t - h)) % UInt32.size =
                h % UInt32.size + (t - h) - UInt32.size := by
      rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)]
    rw [hMod]
    have hArg : UInt32.size - h % UInt32.size + (h % UInt32.size + (t - h) - UInt32.size) =
                t - h := by omega
    rw [hArg, Nat.mod_eq_of_lt hLt]
    omega

/--
  **T1b (Bitwise Mask Equals Modulo `cap`):**
  For any unbounded index `n : Nat`, masking `UInt32.ofNat n` with `g.mask`
  yields `n % g.cap`—wrapping through `2^32` preserves the ring slot index
  because `g.cap` divides `2^32`.
-/
theorem slot_ofNat_val (g : RingGeometry) (n : Nat) :
    (g.slot (UInt32.ofNat n)).val = n % g.cap := by
  change ((UInt32.ofNat n) &&& g.mask).toNat = n % g.cap
  rw [UInt32.toNat_and, g.mask_toNat, uint32_toNat_ofNat, cap_eq_two_pow]
  rw [Nat.and_two_pow_sub_one_eq_mod]
  have hDvd : 2 ^ g.log2Cap ∣ UInt32.size := by
    rw [← cap_eq_two_pow]
    exact cap_dvd_uint32_size g
  exact Nat.mod_mod_of_dvd n hDvd

/--
  **T1c (Zero Slot Aliasing Within a Window):**
  Two distinct indices `i ≠ j` in the same half-open window `[base, base + g.cap)`
  always map to distinct ring slots.
-/
theorem slot_inj_in_window (g : RingGeometry) {base i j : Nat}
    (hi1 : base ≤ i) (hi2 : i < base + g.cap)
    (hj1 : base ≤ j) (hj2 : j < base + g.cap)
    (hSlotEq : g.slot (UInt32.ofNat i) = g.slot (UInt32.ofNat j)) : i = j := by
  have hVal : (g.slot (UInt32.ofNat i)).val = (g.slot (UInt32.ofNat j)).val :=
    congrArg Fin.val hSlotEq
  rw [slot_ofNat_val, slot_ofNat_val] at hVal
  have hDivI : i = g.cap * (i / g.cap) + i % g.cap := (Nat.div_add_mod i g.cap).symm
  have hDivJ : j = g.cap * (j / g.cap) + j % g.cap := (Nat.div_add_mod j g.cap).symm
  have hQEq : i / g.cap = j / g.cap := by
    match Nat.lt_trichotomy (i / g.cap) (j / g.cap) with
    | .inr (.inl hEq) => exact hEq
    | .inl hLt =>
      have h1 : g.cap * (i / g.cap) + g.cap ≤ g.cap * (j / g.cap) := by
        have hMul := Nat.mul_le_mul_left g.cap hLt
        simpa [Nat.mul_add] using hMul
      omega
    | .inr (.inr hGt) =>
      have h1 : g.cap * (j / g.cap) + g.cap ≤ g.cap * (i / g.cap) := by
        have hMul := Nat.mul_le_mul_left g.cap hGt
        simpa [Nat.mul_add] using hMul
      omega
  rw [hDivI, hDivJ, hQEq, hVal]

/--
  **T1d (Disjointness of Adjacent Windows):**
  For `h ≤ m` and `u ∈ [m, h + cap)`, any index `k ∈ [h, m)` and `u ∈ [m, h + cap)`
  map to **distinct** ring slots.
-/
theorem slot_disjoint_split (g : RingGeometry) {h m k u : Nat}
    (hk1 : h ≤ k) (hk2 : k < m)
    (hu1 : m ≤ u) (hu2 : u < h + g.cap) :
    g.slot (UInt32.ofNat k) ≠ g.slot (UInt32.ofNat u) := by
  intro hEq
  have hKU : k = u := slot_inj_in_window g hk1 (by omega) (by omega) hu2 hEq
  omega

end Uring.Spec
