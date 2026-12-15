import Builtins.Float.Addsf3.Fields

/-!
# `__addsf3`, layer 2: both operands below `2^24` in magnitude (proved)

`addsf_linear_eq`: when `|x|` (so `|y|`) is below `2^24`, both values are their
magnitudes times `2^-149` (`addsf_decode_lin`), and `addsfLinear`'s integer arithmetic on
the patterns is the model's sum: the difference is exact (`+0` when it vanishes); so is
the sum below `2^24`; from `2^24` it is halved, rounding to nearest even, into exponent
field 2 (`addsf_round_lin2`).
-/

namespace Builtins.Float.Addsf3

open Ieee754
open Ieee754.Binary64 (shiftRightRNE)

theorem addsf_ofNat_or_sign (s : Bool) {v : Nat} (hv : v < 2 ^ 31) (b : BitVec 64)
    (hb : b.toNat = v) :
    b ||| BitVec.ofNat 64 (Binary32.signBit s) = BitVec.ofNat 64 (Binary32.signBit s + v) := by
  rw [show b = BitVec.ofNat 64 v from BitVec.eq_of_toNat_eq (by
    rw [hb, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)])]
  exact addsf_or_sign s hv

theorem addsf_linear_eq (x y : BitVec 64) (hx : x.toNat < 2 ^ 32) (hy : y.toNat < 2 ^ 32)
    (hx0 : x.toNat % 2 ^ 31 ≠ 0) (hxl : x.toNat % 2 ^ 31 < 2 ^ 24)
    (hle : y.toNat % 2 ^ 31 ≤ x.toNat % 2 ^ 31) :
    addsfLinear (x &&& 0x80000000#64) (decide (x ^^^ y < 0x80000000#64)) (x &&& 0x7fffffff#64)
      (y &&& 0x7fffffff#64) = (Binary32.add (x.setWidth 32) (y.setWidth 32)).setWidth 64 := by
  rw [addsf_sign_reg x hx]
  have hxa := addsf_toNat_abs x
  have hya := addsf_toNat_abs y
  have hsb := addsf_signBit_le (addsf_sgn x.toNat)
  have hdx : Binary32.decode (x.setWidth 32) =
      .finite (addsf_sgn x.toNat) (x.toNat % 2 ^ 31) (-149) := by
    rw [addsf_decode_lin (by rw [addsf_f32_toNat x hx]; exact hx0)
      (by rw [addsf_f32_toNat x hx]; exact hxl), addsf_sign32 x hx, addsf_f32_toNat x hx]
  have hpat := addsf_pattern x hx
  generalize x &&& 0x7fffffff#64 = xa at hxa
  generalize y &&& 0x7fffffff#64 = ya at hya
  generalize hA : x.toNat % 2 ^ 31 = A at *
  generalize hB : y.toNat % 2 ^ 31 = B at *
  unfold addsfLinear
  by_cases hB0 : B = 0
  · -- `y` is a zero: the sum is `x`
    subst hB0
    have hdy : Binary32.decode (y.setWidth 32) = .zero (Binary32.sign (y.setWidth 32)) :=
      addsf_decode_zero (by rw [addsf_f32_toNat y hy]; exact hB)
    have hm : Binary32.add (x.setWidth 32) (y.setWidth 32) = x.setWidth 32 := by
      unfold Binary32.add; rw [hdx, hdy]
    rw [hm, hpat, addsf_setWidth _ (by omega)]
    cases decide (x ^^^ y < 0x80000000#64)
    · simp only [Bool.false_eq_true, ↓reduceIte]
      rw [ite_eq_right (fun h => hx0 (by rw [← hxa, ← hya, h])),
        addsf_ofNat_or_sign (v := A) _ (by omega) _ (by rw [BitVec.toNat_sub_of_le (by
          rw [BitVec.le_def, hxa, hya]; omega), hxa, hya, Nat.sub_zero])]
    · simp only [↓reduceIte]
      have hs : (xa + ya).toNat = A := by
        rw [BitVec.toNat_add, hxa, hya, Nat.add_zero, Nat.mod_eq_of_lt (by omega)]
      rw [ite_eq_left (by rw [BitVec.lt_def, hs]; simp only [Nat.reducePow] at hxl; exact hxl),
        addsf_ofNat_or_sign (v := A) _ (by omega) _ hs]
  · -- both finite at the smallest exponent
    have hdy : Binary32.decode (y.setWidth 32) =
        .finite (addsf_sgn y.toNat) B (-149) := by
      rw [addsf_decode_lin (by rw [addsf_f32_toNat y hy]; rw [hB]; exact hB0)
        (by rw [addsf_f32_toNat y hy, hB]; omega), addsf_sign32 y hy, addsf_f32_toNat y hy, hB]
    rw [addsf_add_finite hdx hdy A B (by simp) (by simp) hle, Int.min_self]
    rw [show decide (x ^^^ y < 0x80000000#64) = decide (addsf_sgn x.toNat = addsf_sgn y.toNat) from
      decide_eq_decide.2 (addsf_xor_lt x y hx hy)]
    by_cases hs : addsf_sgn x.toNat = addsf_sgn y.toNat
    · -- a sum
      rw [decide_eq_true hs]
      simp only [hs, ↓reduceIte]
      rw [ite_eq_right (show ¬ (A + B = 0) by omega)]
      have hsum : (xa + ya).toNat = A + B := by
        rw [BitVec.toNat_add, hxa, hya, Nat.mod_eq_of_lt (by omega)]
      by_cases hl : A + B < 2 ^ 24
      · rw [ite_eq_left (by rw [BitVec.lt_def, hsum]; simp only [Nat.reducePow] at hl; exact hl),
          addsf_ofNat_or_sign (v := A + B) _ (by omega) _ hsum, ← hs,
          addsf_round_lin _ (show A + B ≠ 0 by omega) hl,
          addsf_setWidth (Binary32.signBit (addsf_sgn x.toNat) + (A + B)) (by omega)]
      · rw [ite_eq_right (by rw [BitVec.lt_def, hsum]; simp only [Nat.reducePow] at hl; exact hl), ← hs,
          addsf_round_lin2 _ (show 2 ^ 24 ≤ A + B by omega) (show A + B < 2 ^ 25 by omega)]
        have hr := rne_add (A + B) 1 (by decide)
        simp only [Nat.sub_self, Nat.pow_zero, Nat.pow_one, Nat.add_zero] at hr
        have hrb := Binary64.shiftRightRNE_le (A + B) 1
        simp only [Nat.pow_one] at hrb
        have hv : ((((xa + ya) >>> 1) &&& 1#64) + (xa + ya)) >>> 1 + 0x800000#64 =
            BitVec.ofNat 64 (2 ^ 23 + shiftRightRNE (A + B) 1) := by
          apply BitVec.eq_of_toNat_eq
          rw [BitVec.toNat_add, BitVec.toNat_ushiftRight, BitVec.toNat_add, BitVec.toNat_and,
            BitVec.toNat_ushiftRight, hsum, show (1#64).toNat = 1 from rfl, Nat.and_one_is_mod,
            Nat.shiftRight_eq_div_pow, Nat.shiftRight_eq_div_pow, BitVec.toNat_ofNat,
            BitVec.toNat_ofNat]
          simp only [Nat.pow_one]
          rw [show (A + B) / 2 % 2 + (A + B) = A + B + (A + B) / 2 % 2 from Nat.add_comm _ _,
            Nat.mod_eq_of_lt (show A + B + (A + B) / 2 % 2 < 2 ^ 64 by omega), hr]
          omega
        have hb1 : 2 ^ 23 + shiftRightRNE (A + B) 1 < 2 ^ 31 := by
          simp only [Nat.reducePow] at *; omega
        have hb2 : Binary32.signBit (addsf_sgn x.toNat) + (2 ^ 23 + shiftRightRNE (A + B) 1) <
            2 ^ 32 := by simp only [Nat.reducePow] at *; omega
        rw [hv, addsf_or_sign _ hb1, addsf_setWidth _ hb2]
    · -- a difference
      rw [decide_eq_false hs]
      simp only [hs, ↓reduceIte, Bool.false_eq_true]
      by_cases he : A = B
      · rw [ite_eq_left (BitVec.eq_of_toNat_eq (by rw [hxa, hya, he])),
          ite_eq_left (show A - B = 0 by omega)]
        rfl
      · rw [ite_eq_right (fun h => he (by rw [← hxa, ← hya, h])),
          ite_eq_right (show ¬ (A - B = 0) by omega),
          addsf_ofNat_or_sign (v := A - B) _ (by omega) _ (by
            rw [BitVec.toNat_sub_of_le (by rw [BitVec.le_def, hxa, hya]; omega), hxa, hya]),
          addsf_round_lin _ (show A - B ≠ 0 by omega) (show A - B < 2 ^ 24 by omega),
          addsf_setWidth (Binary32.signBit (addsf_sgn x.toNat) + (A - B)) (by omega)]

end Builtins.Float.Addsf3
