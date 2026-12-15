import Builtins.Float.Addsf3.Code

/-!
# `__addsf3`, layer 2: the cancellation path (proved)

`addsf_cold`: for `z ∈ [2^37, 2^60)`, a multiple of `2^37` (and of `2^(39 - ex)`, the
smallest subnormal at `z`'s scale), from the exponent field `e = ex·2^23`, the
transcription's `addsfCold` is `roundExact s z (ex - 188)`, zero-extended: the result is
exact (Sterbenz: it is a difference below half of `x`), so no rounding is needed.

* `addsf_fin`: what every stage of the five-step normalization computes: `z` shifted to
  bit 62 and `e` lowered by `2^23` per place, then `addsfExit`; `addsf_step` is one step
  ("below `2^t`, shift by `k`"), for the domains the steps actually cover (each step
  covers `[2^(lo - k), 2^63)` when the next covers `[2^lo, 2^63)`, `lo ≤ t`): 13, 6, 3, 2
  and 1 places, from `2^37`.
* `addsf_exit`: the exit at bit 62: a negative exponent field is a subnormal result,
  `z / 2^(39 - ex)` exactly (`addsf_roundExact_tiny`); else the exact pack
  (`addsf_roundExact_normal` with nothing to round).
-/

namespace Builtins.Float.Addsf3

open Ieee754
open Ieee754.Binary64 (shiftRightRNE log2_bounds log2_eq_of_bounds log2_mul_pow
  shiftRightRNE_mul_pow_self)

/-! ## The normalization -/

/-- What every stage of the normalization computes: `z` shifted to bit 62, `e` lowered by
`2^23` per place, then the exit. -/
def addsf_fin (sign e z : BitVec 64) : BitVec 64 :=
  addsfExit sign (e - BitVec.ofNat 64 ((62 - Nat.log2 z.toNat) * 2 ^ 23))
    (z <<< (62 - Nat.log2 z.toNat))

/-- Shifting first by `k` (and lowering `e` by `k` places) ends in the same place. -/
theorem addsf_fin_shift (sign e z : BitVec 64) (k : Nat) (hz : z.toNat ≠ 0)
    (hk : Nat.log2 z.toNat + k ≤ 62) :
    addsf_fin sign (e - BitVec.ofNat 64 (k * 2 ^ 23)) (z <<< k) = addsf_fin sign e z := by
  obtain ⟨-, h2⟩ := log2_bounds hz
  have hlt : z.toNat * 2 ^ k < 2 ^ 64 :=
    Nat.lt_of_lt_of_le (Nat.mul_lt_mul_of_pos_right h2 (Nat.two_pow_pos k))
      (by rw [← Nat.pow_add]; exact Nat.pow_le_pow_right (by decide) (by omega))
  have hsh : (z <<< k).toNat = z.toNat * 2 ^ k := by
    rw [BitVec.toNat_shiftLeft, Nat.shiftLeft_eq, Nat.mod_eq_of_lt hlt]
  unfold addsf_fin
  rw [hsh, log2_mul_pow hz]
  have hj : 62 - (Nat.log2 z.toNat + k) + k = 62 - Nat.log2 z.toNat := by omega
  have ha : z <<< k <<< (62 - (Nat.log2 z.toNat + k)) = z <<< (62 - Nat.log2 z.toNat) := by
    rw [← BitVec.shiftLeft_add, Nat.add_comm, hj]
  have hb : e - BitVec.ofNat 64 (k * 2 ^ 23) -
      BitVec.ofNat 64 ((62 - (Nat.log2 z.toNat + k)) * 2 ^ 23) =
      e - BitVec.ofNat 64 ((62 - Nat.log2 z.toNat) * 2 ^ 23) := by
    rw [BitVec.sub_sub, ← BitVec.ofNat_add, ← Nat.add_mul, Nat.add_comm k, hj]
  rw [ha, hb]

/-- One step: below `2^t` (`t + k = 63`), shift by `k` and lower `e`; when the next stage
covers `[2^lo, 2^63)` (`lo ≤ t`), this one covers `[2^(lo - k), 2^63)`. -/
theorem addsf_step {S : BitVec 64 → BitVec 64 → BitVec 64 → BitVec 64} {k t lo : Nat}
    (sign : BitVec 64) (htk : t + k = 63) (hlo : lo ≤ t) (hkl : k ≤ lo)
    (hS : ∀ e z, 2 ^ lo ≤ z.toNat → z.toNat < 2 ^ 63 → S sign e z = addsf_fin sign e z)
    (e z : BitVec 64) (h1 : 2 ^ (lo - k) ≤ z.toNat) (h2 : z.toNat < 2 ^ 63) :
    (if BitVec.ofNat 64 (2 ^ t - 1) < z then S sign e z
     else S sign (e + BitVec.ofNat 64 (2 ^ 64 - k * 2 ^ 23)) (z <<< k)) = addsf_fin sign e z := by
  have ht : 2 ^ t - 1 < 2 ^ 64 := Nat.lt_of_le_of_lt (Nat.sub_le _ _)
    (Nat.pow_lt_pow_right (by decide) (by omega))
  have hpt := Nat.two_pow_pos t
  have hc' : BitVec.ofNat 64 (2 ^ t - 1) < z ↔ 2 ^ t - 1 < z.toNat := by
    rw [BitVec.lt_def, BitVec.toNat_ofNat, Nat.mod_eq_of_lt ht]
  have hk23 : k * 2 ^ 23 < 2 ^ 64 := by
    have : k * 2 ^ 23 < 64 * 2 ^ 23 := Nat.mul_lt_mul_of_pos_right (by omega) (by decide)
    omega
  have hlot : 2 ^ lo ≤ 2 ^ t := Nat.pow_le_pow_right (by decide) hlo
  by_cases hc : BitVec.ofNat 64 (2 ^ t - 1) < z
  · simp only [hc, ↓reduceIte]; exact hS e z (by have := hc'.1 hc; omega) h2
  · simp only [hc, ↓reduceIte]
    rw [add_neg_eq_sub _ _ hk23]
    have := mt hc'.2 hc
    have hz : z.toNat ≠ 0 := Nat.ne_of_gt (Nat.lt_of_lt_of_le (Nat.two_pow_pos _) h1)
    have hlt : z.toNat < 2 ^ t := by omega
    have hlog : Nat.log2 z.toNat < t := (Nat.log2_lt hz).2 hlt
    have hkt' : 2 ^ t * 2 ^ k = 2 ^ 63 := by rw [← Nat.pow_add, htk]
    have hlo' : 2 ^ (lo - k) * 2 ^ k = 2 ^ lo := by rw [← Nat.pow_add]; congr 1; omega
    have hsh : (z <<< k).toNat = z.toNat * 2 ^ k := by
      rw [BitVec.toNat_shiftLeft, Nat.shiftLeft_eq, Nat.mod_eq_of_lt]
      calc z.toNat * 2 ^ k < 2 ^ t * 2 ^ k := Nat.mul_lt_mul_of_pos_right hlt (Nat.two_pow_pos k)
        _ = 2 ^ 63 := hkt'
        _ < 2 ^ 64 := by decide
    rw [hS _ _ (by rw [hsh, ← hlo']; exact Nat.mul_le_mul_right _ h1)
      (by rw [hsh, ← hkt']; exact Nat.mul_lt_mul_of_pos_right hlt (Nat.two_pow_pos k))]
    exact addsf_fin_shift sign e z k hz (by omega)

theorem addsf_C1_eq (sign e z : BitVec 64) (h1 : 2 ^ 61 ≤ z.toNat) (h2 : z.toNat < 2 ^ 63) :
    addsfC1 sign e z = addsf_fin sign e z := by
  unfold addsfC1 addsf_fin
  by_cases hc : 0x3fffffffffffffff#64 < z
  · have : 0x3fffffffffffffff < z.toNat := hc
    simp only [hc, ↓reduceIte]
    rw [log2_eq_of_bounds (L := 62) (by omega) h2]
    simp only [Nat.sub_self, BitVec.shiftLeft_zero, Nat.zero_mul, BitVec.sub_zero]
  · have : ¬ 0x3fffffffffffffff < z.toNat := hc
    simp only [hc, ↓reduceIte]
    rw [log2_eq_of_bounds (L := 61) h1 (by omega)]
    rw [show (0xffffffffff800000#64) = BitVec.ofNat 64 (2 ^ 64 - 1 * 2 ^ 23) from rfl,
      add_neg_eq_sub _ _ (by decide)]

theorem addsf_C2_eq (sign e z : BitVec 64) (h1 : 2 ^ 59 ≤ z.toNat) (h2 : z.toNat < 2 ^ 63) :
    addsfC2 sign e z = addsf_fin sign e z :=
  addsf_step (k := 2) (t := 61) (lo := 61) sign rfl (by decide) (by decide)
    (fun e z h1 h2 => addsf_C1_eq sign e z h1 h2) e z h1 h2

theorem addsf_C3_eq (sign e z : BitVec 64) (h1 : 2 ^ 56 ≤ z.toNat) (h2 : z.toNat < 2 ^ 63) :
    addsfC3 sign e z = addsf_fin sign e z :=
  addsf_step (k := 3) (t := 60) (lo := 59) sign rfl (by decide) (by decide)
    (fun e z h1 h2 => addsf_C2_eq sign e z h1 h2) e z h1 h2

theorem addsf_C6_eq (sign e z : BitVec 64) (h1 : 2 ^ 50 ≤ z.toNat) (h2 : z.toNat < 2 ^ 63) :
    addsfC6 sign e z = addsf_fin sign e z :=
  addsf_step (k := 6) (t := 57) (lo := 56) sign rfl (by decide) (by decide)
    (fun e z h1 h2 => addsf_C3_eq sign e z h1 h2) e z h1 h2

theorem addsf_C13_eq (sign e z : BitVec 64) (h1 : 2 ^ 37 ≤ z.toNat) (h2 : z.toNat < 2 ^ 63) :
    addsfC13 sign e z = addsf_fin sign e z :=
  addsf_step (k := 13) (t := 50) (lo := 50) sign rfl (by decide) (by decide)
    (fun e z h1 h2 => addsf_C6_eq sign e z h1 h2) e z h1 h2

/-! ## The exit -/

/-- `e - B` for `B ≤ e`. -/
theorem addsf_bv_sub_le (e : BitVec 64) {A B : Nat} (he : e.toNat = A) (hB : B ≤ A) :
    (e - BitVec.ofNat 64 B).toNat = A - B := by
  have hA : A < 2 ^ 64 := he ▸ e.isLt
  have hB' : B % 2 ^ 64 = B := Nat.mod_eq_of_lt (by omega)
  rw [BitVec.toNat_sub, he, BitVec.toNat_ofNat, hB']
  omega

/-- `e - B` for `e < B`: wraps around. -/
theorem addsf_bv_sub_lt (e : BitVec 64) {A B : Nat} (he : e.toNat = A) (hAB : A < B)
    (hB : B < 2 ^ 64) : (e - BitVec.ofNat 64 B).toNat = 2 ^ 64 - (B - A) := by
  have hB' : B % 2 ^ 64 = B := Nat.mod_eq_of_lt hB
  rw [BitVec.toNat_sub, he, BitVec.toNat_ofNat, hB']
  omega

/-- The subnormal exit's shift amount `(39 - (e >> 23)) mod 64` for `e = 2^64 - D·2^23`
(the exponent field `-D`): `D + 39`. -/
theorem addsf_sub_shift (e : BitVec 64) {D : Nat} (he : e.toNat = 2 ^ 64 - D * 2 ^ 23)
    (hD : D ≤ 23) : (39#64 - (e >>> 23)).toNat % 64 = D + 39 := by
  have hsh : (e >>> 23).toNat = 2 ^ 41 - D := by
    rw [BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow, he,
      show (2 : Nat) ^ 64 = 2 ^ 41 * 2 ^ 23 from rfl, ← Nat.sub_mul,
      Nat.mul_div_cancel _ (by decide)]
  rw [BitVec.toNat_sub, hsh, show (39#64).toNat = 39 from rfl]
  have h1 : 2 ^ 64 - (2 ^ 41 - D) + 39 = D + 39 + 64 * 288230341791973376 := by
    simp only [Nat.reducePow]; omega
  have h2 : D + 39 + 64 * 288230341791973376 < 2 ^ 64 := by simp only [Nat.reducePow]; omega
  have h3 : D + 39 < 64 := by omega
  rw [h1, Nat.mod_eq_of_lt h2, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt h3]

theorem addsf_slt_zero {e : BitVec 64} : e.slt 0#64 = decide (2 ^ 63 ≤ e.toNat) := by
  rw [BitVec.slt_eq_decide, BitVec.toInt_eq_toNat_cond e]
  simp only [show (0#64).toInt = 0 from rfl]
  apply decide_eq_decide.2
  split <;> omega

theorem addsf_mul_le {a b : Nat} (c : Nat) (h : a ≤ b) : a * c ≤ b * c := Nat.mul_le_mul_right _ h

/-- The exit of the cancellation path: `z ∈ [2^37, 2^60)`, a multiple of `2^37` and of
`2^(39 - ex)`, from `e = ex·2^23`. -/
theorem addsf_fin_val (s : Bool) (z e : BitVec 64) {ex : Nat} (he : e.toNat = ex * 2 ^ 23)
    (hex1 : 2 ≤ ex) (hex2 : ex ≤ 254) (hz1 : 2 ^ 37 ≤ z.toNat) (hz2 : z.toNat < 2 ^ 60)
    (h37 : z.toNat % 2 ^ 37 = 0) (hg : ex ≤ 39 → z.toNat % 2 ^ (39 - ex) = 0) :
    addsf_fin (BitVec.ofNat 64 (Binary32.signBit s)) e z =
      (Binary32.roundExact s z.toNat ((ex : Int) - 188)).setWidth 64 := by
  have hz0 : z.toNat ≠ 0 := by omega
  obtain ⟨hL1, hL2⟩ := log2_bounds hz0
  have hL : 37 ≤ Nat.log2 z.toNat := (Nat.le_log2 hz0).2 hz1
  have hL' : Nat.log2 z.toNat < 60 := (Nat.log2_lt hz0).2 hz2
  have hsb := addsf_signBit_le s
  unfold addsf_fin addsfExit
  have hmodel := addsf_roundExact_mul_pow s z.toNat ((ex : Int) - 188) (62 - Nat.log2 z.toNat)
  generalize hLd : Nat.log2 z.toNat = L at hL1 hL2 hL hL' hmodel ⊢
  generalize hjd : 62 - L = j at hmodel ⊢
  have hj1 : 3 ≤ j := by omega
  have hj2 : j ≤ 25 := by omega
  have hN : (z <<< j).toNat = z.toNat * 2 ^ j := by
    rw [BitVec.toNat_shiftLeft, Nat.shiftLeft_eq, Nat.mod_eq_of_lt]
    calc z.toNat * 2 ^ j < 2 ^ (L + 1) * 2 ^ j := Nat.mul_lt_mul_of_pos_right hL2 (Nat.two_pow_pos _)
      _ = 2 ^ 63 := by rw [← Nat.pow_add]; congr 1; omega
      _ < 2 ^ 64 := by decide
  have hN1 : 2 ^ 62 ≤ z.toNat * 2 ^ j := by
    rw [show (2 : Nat) ^ 62 = 2 ^ L * 2 ^ j by rw [← Nat.pow_add]; congr 1; omega]
    exact Nat.mul_le_mul_right _ hL1
  have hN2 : z.toNat * 2 ^ j < 2 ^ (62 + 1) := by
    rw [show (2 : Nat) ^ (62 + 1) = 2 ^ (L + 1) * 2 ^ j by rw [← Nat.pow_add]; congr 1; omega]
    exact Nat.mul_lt_mul_of_pos_right hL2 (Nat.two_pow_pos _)
  by_cases hA : j ≤ ex
  · -- a normal result: the exact pack
    have he' := addsf_bv_sub_le e he (addsf_mul_le (2 ^ 23) hA)
    rw [← Nat.sub_mul] at he'
    have hEb : (ex - j) * 2 ^ 23 ≤ 251 * 2 ^ 23 := addsf_mul_le _ (by omega)
    rw [addsf_slt_zero, he', decide_eq_false (Nat.not_le.2 (Nat.lt_of_le_of_lt hEb (by decide)))]
    simp only [Bool.false_eq_true, ↓reduceIte]
    -- `z·2^j` is a multiple of `2^39`
    have hdvd : 2 ^ 39 ∣ z.toNat * 2 ^ j :=
      Nat.dvd_trans (Nat.pow_dvd_pow 2 (show 39 ≤ 37 + j by omega))
        (by rw [Nat.pow_add]; exact Nat.mul_dvd_mul_right (Nat.dvd_of_mod_eq_zero h37) _)
    have hdiv : z.toNat * 2 ^ j = z.toNat * 2 ^ j / 2 ^ 39 * 2 ^ 39 :=
      (Nat.div_mul_cancel hdvd).symm
    have hq : z.toNat * 2 ^ j / 2 ^ 39 < 2 ^ 24 := by
      rw [Nat.div_lt_iff_lt_mul (by decide)]
      exact Nat.lt_of_lt_of_le hN2 (by decide)
    rw [← hmodel, addsf_roundExact_normal s (P := 62) _ (by decide) hN1 hN2 (by omega),
      show ((ex : Int) - 188 - (j : Int) + ((62 : Nat) : Int) + 126).toNat = ex - j by omega,
      show 62 - 23 = 39 from rfl, hdiv, shiftRightRNE_mul_pow_self]
    have hv : e - BitVec.ofNat 64 (j * 2 ^ 23) + z <<< j >>> 39 =
        BitVec.ofNat 64 ((ex - j) * 2 ^ 23 + z.toNat * 2 ^ j / 2 ^ 39) := by
      apply BitVec.eq_of_toNat_eq
      rw [BitVec.toNat_add, he', BitVec.toNat_ushiftRight, hN, Nat.shiftRight_eq_div_pow,
        BitVec.toNat_ofNat]
    have h1 : (ex - j) * 2 ^ 23 + z.toNat * 2 ^ j / 2 ^ 39 < 255 * 2 ^ 23 :=
      Nat.lt_of_lt_of_le (Nat.add_lt_add_of_le_of_lt hEb hq) (by decide)
    have h2 : (ex - j) * 2 ^ 23 + z.toNat * 2 ^ j / 2 ^ 39 < 2 ^ 31 := Nat.lt_trans h1 (by decide)
    have h3 : Binary32.signBit s + ((ex - j) * 2 ^ 23 + z.toNat * 2 ^ j / 2 ^ 39) < 2 ^ 32 :=
      Nat.lt_of_lt_of_le (Nat.add_lt_add_of_le_of_lt hsb h2) (by decide)
    rw [ite_eq_right (Nat.not_le.2 h1), hv, addsf_or_sign s h2, addsf_setWidth _ h3]
  · -- a subnormal result: the exact shift
    have hA' : ex < j := by omega
    have he' := addsf_bv_sub_lt e he (Nat.mul_lt_mul_of_pos_right hA' (by decide))
      (Nat.lt_of_le_of_lt (addsf_mul_le (2 ^ 23) hj2) (by decide))
    rw [← Nat.sub_mul] at he'
    have hDb : (j - ex) * 2 ^ 23 ≤ 25 * 2 ^ 23 := addsf_mul_le _ (by omega)
    rw [addsf_slt_zero, he', decide_eq_true (Nat.le_trans (show 2 ^ 63 ≤ 2 ^ 64 - 25 * 2 ^ 23 by decide)
      (Nat.sub_le_sub_left hDb _))]
    simp only [↓reduceIte]
    rw [addsf_sub_shift _ he' (by omega)]
    have hex39 : ex ≤ 39 := by omega
    have hk : j - ex + 39 = j + (39 - ex) := by omega
    have hsh : (z <<< j >>> (j - ex + 39)).toNat = z.toNat / 2 ^ (39 - ex) := by
      rw [BitVec.toNat_ushiftRight, hN, Nat.shiftRight_eq_div_pow, hk, Nat.pow_add,
        Nat.mul_comm z.toNat, Nat.mul_div_mul_left _ _ (Nat.two_pow_pos j)]
    have hlt : z.toNat / 2 ^ (39 - ex) < 2 ^ 23 := by
      rw [Nat.div_lt_iff_lt_mul (Nat.two_pow_pos _), ← Nat.pow_add]
      exact Nat.lt_of_lt_of_le hL2 (Nat.pow_le_pow_right (by decide) (by omega))
    rw [addsf_roundExact_tiny s (k := 39 - ex) (by omega) hz0 (hg hex39) hlt]
    have hv : z <<< j >>> (j - ex + 39) = BitVec.ofNat 64 (z.toNat / 2 ^ (39 - ex)) := by
      apply BitVec.eq_of_toNat_eq; rw [hsh, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
    rw [hv, addsf_or_sign s (by omega), addsf_setWidth _ (by omega)]

/-- **The cancellation path.** -/
theorem addsf_cold (s : Bool) (z e : BitVec 64) {ex : Nat} (he : e.toNat = ex * 2 ^ 23)
    (hex1 : 2 ≤ ex) (hex2 : ex ≤ 254) (hz1 : 2 ^ 37 ≤ z.toNat) (hz2 : z.toNat < 2 ^ 60)
    (h37 : z.toNat % 2 ^ 37 = 0) (hg : ex ≤ 39 → z.toNat % 2 ^ (39 - ex) = 0) :
    addsfCold (BitVec.ofNat 64 (Binary32.signBit s)) e z =
      (Binary32.roundExact s z.toNat ((ex : Int) - 188)).setWidth 64 := by
  unfold addsfCold
  rw [ite_eq_right (fun h => by rw [h] at hz1; simp at hz1),
    addsf_C13_eq _ e z hz1 (by omega)]
  exact addsf_fin_val s z e he hex1 hex2 hz1 hz2 h37 hg

end Builtins.Float.Addsf3
