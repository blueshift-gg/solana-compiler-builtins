import Builtins.Float.Addsf3.Code

/-!
# `__addsf3`, layer 2: the operands' significands, a distant `y`, and the rounding path (proved)

* `addsf_z`: the transcription's `z` (`addsfZ`) is `Zn·2^(38 - d)` for the exact
  `Zn = mx·2^d ± my` (the significands at `y`'s exponent), `d ≤ 25`.
* `addsf_far`: from `d ≥ 26`, `Zn` rounds to `x` itself: `y` is below a quarter of `x`'s
  ulp (half of the ulp below `x` when `x` is a power of two).
* `addsf_hot`: `z ∈ [2^60, 2^63)`: the two-step normalization and the rounding of
  `__floatundisf` (`n64S2`, `finP`) are `roundExact s z (ex - 188)`, and the overflow test
  gives `±∞` where the model does.
-/

namespace Builtins.Float.Addsf3

open Ieee754
open Ieee754.Binary64 (shiftRightRNE log2_bounds log2_eq_of_bounds log2_mul_pow)

/-! ## `z` -/

/-- `(x << 38) & ((2^23 - 1) << 38)` is `x`'s fraction shifted. -/
theorem addsf_frac38 (x : BitVec 64) :
    ((x <<< 38) &&& 0x1fffffc000000000#64).toNat = x.toNat % 2 ^ 23 * 2 ^ 38 := by
  rw [show (0x1fffffc000000000#64 : BitVec 64) = 0x7fffff#64 <<< 38 from rfl,
    ← BitVec.shiftLeft_and_distrib, BitVec.toNat_shiftLeft, addsf_toNat_frac, Nat.shiftLeft_eq,
    Nat.mod_eq_of_lt]
  have : x.toNat % 2 ^ 23 < 2 ^ 23 := Nat.mod_lt _ (by decide)
  calc x.toNat % 2 ^ 23 * 2 ^ 38 < 2 ^ 23 * 2 ^ 38 := Nat.mul_lt_mul_of_pos_right this (by decide)
    _ ≤ 2 ^ 64 := by decide

/-- The transcription's `z`: `mx·2^38 ± my·2^(38 - d)`, `mx = 2^23 + (x mod 2^23)`. -/
theorem addsf_z (x my d : BitVec 64) (add : Bool) (hmy : my.toNat < 2 ^ 24) (hd : d.toNat ≤ 25)
    (hle : add = false → my.toNat * 2 ^ (38 - d.toNat) ≤ (2 ^ 23 + x.toNat % 2 ^ 23) * 2 ^ 38) :
    (addsfZ x add my d).toNat =
      if add then (2 ^ 23 + x.toNat % 2 ^ 23) * 2 ^ 38 + my.toNat * 2 ^ (38 - d.toNat)
      else (2 ^ 23 + x.toNat % 2 ^ 23) * 2 ^ 38 - my.toNat * 2 ^ (38 - d.toNat) := by
  unfold addsfZ
  have hf := Nat.mod_lt x.toNat (show 0 < 2 ^ 23 by decide)
  have hs : ((my <<< 38) >>> (d.toNat % 64)).toNat = my.toNat * 2 ^ (38 - d.toNat) := by
    rw [BitVec.toNat_ushiftRight, BitVec.toNat_shiftLeft, Nat.shiftLeft_eq, Nat.shiftRight_eq_div_pow,
      Nat.mod_eq_of_lt (show d.toNat < 64 by omega), Nat.mod_eq_of_lt]
    · rw [show 38 = (38 - d.toNat) + d.toNat by omega, Nat.pow_add, ← Nat.mul_assoc,
        Nat.mul_div_cancel _ (Nat.two_pow_pos _), show 38 - d.toNat + d.toNat - d.toNat =
        38 - d.toNat by omega]
    · calc my.toNat * 2 ^ 38 < 2 ^ 24 * 2 ^ 38 := Nat.mul_lt_mul_of_pos_right hmy (by decide)
        _ ≤ 2 ^ 64 := by decide
  have hb : (my.toNat * 2 ^ (38 - d.toNat)) ≤ 2 ^ 62 := by
    calc my.toNat * 2 ^ (38 - d.toNat) ≤ 2 ^ 24 * 2 ^ 38 :=
          Nat.mul_le_mul (by omega) (Nat.pow_le_pow_right (by decide) (by omega))
      _ = 2 ^ 62 := by decide
  generalize (my <<< 38) >>> (d.toNat % 64) = S at hs
  have hF := addsf_frac38 x
  generalize (x <<< 38) &&& 0x1fffffc000000000#64 = F at hF
  generalize x.toNat % 2 ^ 23 = f at hf hF hle ⊢
  cases add
  · have hle := hle rfl
    simp only [Bool.false_eq_true, ↓reduceIte]
    rw [BitVec.toNat_add, BitVec.toNat_add, BitVec.toNat_neg, hs, hF]
    simp only [Nat.reducePow] at *
    rw [show (0x2000000000000000#64).toNat = 2305843009213693952 from rfl]
    by_cases h0 : my.toNat * 2 ^ (38 - d.toNat) = 0
    · rw [h0]; omega
    · rw [Nat.mod_eq_of_lt (show 18446744073709551616 - my.toNat * 2 ^ (38 - d.toNat) <
        18446744073709551616 by omega)]
      omega
  · simp only [↓reduceIte]
    rw [BitVec.toNat_add, BitVec.toNat_add, hs, hF,
      show (0x2000000000000000#64).toNat = 2 ^ 61 from rfl]
    simp only [Nat.reducePow] at *
    omega

/-! ## A distant `y` -/

/-- `(E - 1)·2^23 + m = E·2^23 + (m - 2^23)` for `m ≥ 2^23`. -/
theorem addsf_regroup {E m : Nat} (hE : 1 ≤ E) (hm : 2 ^ 23 ≤ m) :
    (E - 1) * 2 ^ 23 + m = E * 2 ^ 23 + (m - 2 ^ 23) := by
  have : (E - 1) * 2 ^ 23 + 2 ^ 23 = E * 2 ^ 23 := by
    rw [← Nat.succ_mul, Nat.succ_eq_add_one, Nat.sub_add_cancel hE]
  omega

/-- The normal-binade packing of `roundExact` at a leading bit `P = p + d`, with the
exponent written as `ey + d`: the field `ey + d - (23 - p + 1)`. -/
theorem addsf_far_pack (s : Bool) {N ey d p q : Nat} (hp : p ≤ 23) (hq : p + q = 24)
    (hd : 26 ≤ d) (hey : 1 ≤ ey) (h1 : 2 ^ (p + d) ≤ N) (h2 : N < 2 ^ (p + d + 1)) :
    Binary32.roundExact s N ((ey : Int) - 150) =
      if 255 * 2 ^ 23 ≤ (ey + d - q) * 2 ^ 23 + shiftRightRNE N (p + d - 23) then
        Binary32.infBits s
      else BitVec.ofNat 32 (Binary32.signBit s + ((ey + d - q) * 2 ^ 23 +
        shiftRightRNE N (p + d - 23))) := by
  rw [addsf_roundExact_normal s (P := p + d) _ (by omega) h1 h2 (by omega)]
  rw [show ((ey : Int) - 150 + ((p + d : Nat) : Int) + 126).toNat = ey + d - q by omega]

theorem addsf_ofNat32_congr {a b : Nat} (h : a = b) : BitVec.ofNat 32 a = BitVec.ofNat 32 b := h ▸ rfl

theorem addsf_far (s add : Bool) {mx my ey d : Nat} (hm1 : 2 ^ 23 ≤ mx) (hm2 : mx < 2 ^ 24)
    (hmy : my < 2 ^ 24) (hd : 26 ≤ d) (hey : 1 ≤ ey) (hex : ey + d ≤ 254) :
    Binary32.roundExact s (if add then mx * 2 ^ d + my else mx * 2 ^ d - my) ((ey : Int) - 150) =
      BitVec.ofNat 32 (Binary32.signBit s + ((ey + d) * 2 ^ 23 + (mx - 2 ^ 23))) := by
  have hself := addsf_roundExact_self s (E := ey + d) hm1 hm2 (by omega) hex
  by_cases hmy0 : my = 0
  · subst hmy0
    have : (if add then mx * 2 ^ d + 0 else mx * 2 ^ d - 0) = mx * 2 ^ d := by split <;> omega
    rw [this, show ((ey : Int) - 150) = (((ey + d : Nat) : Int) - 150) - (d : Int) by push_cast; omega,
      addsf_roundExact_mul_pow, hself]
  clear hself
  have e2 : (ey + d) * 2 ^ 23 ≤ 254 * 2 ^ 23 := Nat.mul_le_mul_right _ hex
  have hsb := addsf_signBit_le s
  -- powers of two as multiples of `T = 2^(d - 2) ≥ 2^24`
  have hT : 2 ^ 24 ≤ 2 ^ (d - 2) := Nat.pow_le_pow_right (by decide) (by omega)
  have hd1 : 2 ^ (d - 1) = 2 * 2 ^ (d - 2) := by rw [← Nat.pow_succ']; congr 1; omega
  have hd0 : 2 ^ d = 4 * 2 ^ (d - 2) := by
    rw [show (4 : Nat) = 2 ^ 2 from rfl, ← Nat.pow_add]; congr 1; omega
  cases add
  · simp only [Bool.false_eq_true, ↓reduceIte]
    by_cases hmx : mx = 2 ^ 23
    · subst hmx
      have hN : 2 ^ 23 * 2 ^ d - my = (2 ^ 24 - 1) * 2 ^ (d - 1) + (2 ^ (d - 1) - my) := by
        rw [hd0, hd1, Nat.sub_mul]; omega
      have hpk := addsf_far_pack s (p := 22) (q := 2) (by decide) rfl hd hey
        (N := 2 ^ 23 * 2 ^ d - my)
        (by rw [show 22 + d = 24 + (d - 2) by omega, Nat.pow_add, hd0]; omega)
        (by rw [show 22 + d + 1 = 25 + (d - 2) by omega, Nat.pow_add, hd0]; omega)
      have hr := addsf_srne_hi (q := 2 ^ 24 - 1) (k := d - 1) (by omega)
        (show 2 ^ (d - 1 - 1) < 2 ^ (d - 1) - my by
          rw [show d - 1 - 1 = d - 2 by omega, hd1]; omega)
        (show 2 ^ (d - 1) - my < 2 ^ (d - 1) by omega)
      rw [hpk, show 22 + d - 23 = d - 1 by omega, hN, hr]
      have e1 : (ey + d - 2) * 2 ^ 23 + 2 * 2 ^ 23 = (ey + d) * 2 ^ 23 := by
        rw [← Nat.add_mul, Nat.sub_add_cancel (by omega)]
      rw [ite_eq_right (by omega)]
      exact addsf_ofNat32_congr (by
        have h1 : (2 : Nat) ^ 24 - 1 + 1 = 2 * 2 ^ 23 := by decide
        rw [h1, e1, Nat.sub_self, Nat.add_zero])
    · have hN : mx * 2 ^ d - my = (mx - 1) * 2 ^ d + (2 ^ d - my) := by
        rw [Nat.sub_mul, Nat.one_mul]
        have : 2 ^ d ≤ mx * 2 ^ d := Nat.le_mul_of_pos_left _ (by omega)
        omega
      have hlo : (2 ^ 23 + 1) * 2 ^ d ≤ mx * 2 ^ d := Nat.mul_le_mul_right _ (by omega)
      have hhi : mx * 2 ^ d < 2 ^ 24 * 2 ^ d := Nat.mul_lt_mul_of_pos_right hm2 (Nat.two_pow_pos d)
      have hpk := addsf_far_pack s (p := 23) (q := 1) (by decide) rfl hd hey
        (N := mx * 2 ^ d - my)
        (by rw [Nat.pow_add]; rw [Nat.add_mul] at hlo; omega)
        (by rw [show 23 + d + 1 = 24 + d by omega, Nat.pow_add]; omega)
      have hr := addsf_srne_hi (q := mx - 1) (k := d) (by omega)
        (show 2 ^ (d - 1) < 2 ^ d - my by rw [hd1, hd0]; omega) (show 2 ^ d - my < 2 ^ d by omega)
      rw [hpk, show 23 + d - 23 = d by omega, hN, hr, Nat.sub_add_cancel (by omega)]
      have e1 := addsf_regroup (E := ey + d) (m := mx) (by omega) hm1
      rw [ite_eq_right (by omega)]
      exact addsf_ofNat32_congr (by clear hpk hr hN; omega)
  · simp only [↓reduceIte]
    have hlo : 2 ^ 23 * 2 ^ d ≤ mx * 2 ^ d := Nat.mul_le_mul_right _ hm1
    have hhi : (mx + 1) * 2 ^ d ≤ 2 ^ 24 * 2 ^ d := Nat.mul_le_mul_right _ (by omega)
    rw [Nat.add_mul, Nat.one_mul] at hhi
    have hpk := addsf_far_pack s (p := 23) (q := 1) (by decide) rfl hd hey
      (N := mx * 2 ^ d + my)
      (by rw [Nat.pow_add]; omega)
      (by rw [show 23 + d + 1 = 24 + d by omega, Nat.pow_add]; omega)
    have hr := addsf_srne_lo (q := mx) (k := d) (by omega) (show my < 2 ^ (d - 1) by omega)
    rw [hpk, show 23 + d - 23 = d by omega, hr]
    have e1 := addsf_regroup (E := ey + d) (m := mx) (by omega) hm1
    rw [ite_eq_right (by omega)]
    exact addsf_ofNat32_congr (by clear hpk hr; omega)

/-! ## The rounding path -/

/-- The exponent of `addsf_roundExact_normal` at the leading bit 62, after the
normalization by `62 - L`. -/
theorem addsf_hot_exp (ex L : Nat) (hL : 60 ≤ L) (hL' : L ≤ 62) (hex : 2 ≤ ex) :
    ((ex : Int) - 188 - ((62 - L : Nat) : Int) + ((62 : Nat) : Int) + 126).toNat =
      ex - (62 - L) := by
  omega

/-- The overflow test of the rounding path on a value below `2^64`. -/
theorem addsf_lt_ofNat {R : Nat} (h : R < 2 ^ 64) :
    (0x7f7fffff#64 < BitVec.ofNat 64 R) ↔ 0x7f7fffff < R := by
  rw [BitVec.lt_def]
  show 2139095039 < (BitVec.ofNat 64 R).toNat ↔ _
  rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt h]

/-- The packed magnitude of the rounding path is at most `256·2^23` (exponent field at
most 254 plus a rounded significand at most `2^24`). -/
theorem addsf_hot_R {E r : Nat} (hE : E ≤ 254) (hr : r ≤ 2 ^ 24) :
    E * 2 ^ 23 + r ≤ 256 * 2 ^ 23 := by
  simp only [Nat.reducePow] at *
  omega

/-- `z ∈ [2^60, 2^63)` from the exponent field `e = ex·2^23` (`2 ≤ ex ≤ 254`): the
normalization by at most 2 places, the rounding at bit 39, the overflow test and the sign
are `roundExact s z (ex - 188)`, zero-extended. -/
theorem addsf_hot (s : Bool) (z e : BitVec 64) {ex : Nat} (he : e.toNat = ex * 2 ^ 23)
    (hex1 : 2 ≤ ex) (hex2 : ex ≤ 254) (hz1 : 2 ^ 60 ≤ z.toNat) (hz2 : z.toNat < 2 ^ 63) :
    addsfHot (BitVec.ofNat 64 (Binary32.signBit s)) e z =
      (Binary32.roundExact s z.toNat ((ex : Int) - 188)).setWidth 64 := by
  have hz0 : z.toNat ≠ 0 := by omega
  obtain ⟨hL1, hL2⟩ := log2_bounds hz0
  have hL : 60 ≤ Nat.log2 z.toNat := (Nat.le_log2 hz0).2 hz1
  have hL' : Nat.log2 z.toNat < 63 := (Nat.log2_lt hz0).2 hz2
  unfold addsfHot
  simp only
  rw [n64S2_eq z e (by omega) hz2]
  have hfin := finP_toNat 62 z e hz0 hz2 (by decide) (by decide) (by
    rw [he]; exact Nat.mul_le_mul_right _ (by omega))
  rw [he] at hfin
  -- the model, normalized to bit 62
  have hmodel := addsf_roundExact_mul_pow s z.toNat ((ex : Int) - 188) (62 - Nat.log2 z.toNat)
  generalize hLd : Nat.log2 z.toNat = L at hL1 hL2 hL hL' hfin hmodel
  have hN1 : 2 ^ 62 ≤ z.toNat * 2 ^ (62 - L) := by
    rw [show (2 : Nat) ^ 62 = 2 ^ L * 2 ^ (62 - L) by rw [← Nat.pow_add]; congr 1; omega]
    exact Nat.mul_le_mul_right _ hL1
  have hN2 : z.toNat * 2 ^ (62 - L) < 2 ^ (62 + 1) := by
    rw [show (2 : Nat) ^ (62 + 1) = 2 ^ (L + 1) * 2 ^ (62 - L) by rw [← Nat.pow_add]; congr 1; omega]
    exact Nat.mul_lt_mul_of_pos_right hL2 (Nat.two_pow_pos _)
  rw [← hmodel, addsf_roundExact_normal s (P := 62) _ (by decide) hN1 hN2 (by omega),
    addsf_hot_exp ex L hL (by omega) hex1]
  have hb := addsf_srne_bounds (P := 62) (by decide) hN1 hN2
  generalize shiftRightRNE (z.toNat * 2 ^ (62 - L)) (62 - 23) = r at hfin hb ⊢
  have hR : ex * 2 ^ 23 - (62 - L) * 2 ^ 23 = (ex - (62 - L)) * 2 ^ 23 := (Nat.sub_mul _ _ _).symm
  rw [hR] at hfin
  have hR2 := addsf_hot_R (E := ex - (62 - L)) (by omega) hb.2
  have hsb := addsf_signBit_le s
  clear hmodel hN1 hN2 hL1 hL2 hz0 hz1 hz2 hLd he hb hR
  generalize (ex - (62 - L)) * 2 ^ 23 + r = R at hfin hR2 ⊢
  simp only [Nat.reducePow, Nat.reduceMul] at hR2 hsb
  have hR64 : R < 2 ^ 64 := by simp only [Nat.reducePow]; omega
  have hfin' : finP 62 z e = BitVec.ofNat 64 R := by
    apply BitVec.eq_of_toNat_eq
    rw [hfin, BitVec.toNat_ofNat]
  rw [hfin']
  by_cases hinf : 255 * 2 ^ 23 ≤ R
  · rw [ite_eq_left hinf, ite_eq_left ((addsf_lt_ofNat hR64).2 (by
      simp only [Nat.reducePow, Nat.reduceMul] at hinf; omega))]
    unfold Binary32.infBits
    rw [addsf_setWidth _ (by simp only [Nat.reducePow, Nat.reduceMul]; omega), BitVec.or_comm,
      show (0x7f800000#64 : BitVec 64) = BitVec.ofNat 64 (255 * 2 ^ 23) from rfl,
      addsf_or_sign s (by decide)]
  · rw [ite_eq_right hinf, ite_eq_right (mt (addsf_lt_ofNat hR64).1 (by
      simp only [Nat.reducePow, Nat.reduceMul] at hinf; omega)),
      addsf_or_sign s (by simp only [Nat.reducePow, Nat.reduceMul] at hinf ⊢; omega),
      addsf_setWidth _ (by simp only [Nat.reducePow, Nat.reduceMul] at hinf ⊢; omega)]

end Builtins.Float.Addsf3
