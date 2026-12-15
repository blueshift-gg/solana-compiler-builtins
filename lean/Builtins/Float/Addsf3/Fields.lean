import Builtins.Float.Addsf3.Hot
import Builtins.Float.Addsf3.Cold
import Builtins.Float.U32Bits
import Builtins.Float.CmpSfSpec

/-!
# `__addsf3`, layer 2: the operands' fields as numbers (proved)

For an f32 register `x` below `2^32` (zero-extended): its pattern `x.setWidth 32` is
`signBit s + |x|`; the registers the transcription computes from it (`|x|`, the exponent
field, the significand with or without its implicit bit) as numbers; and the model's
`decode` of the pattern through them.
-/

namespace Builtins.Float.Addsf3

open Ieee754

theorem addsf_f32_toNat (x : BitVec 64) (hx : x.toNat < 2 ^ 32) : (x.setWidth 32).toNat = x.toNat := by
  rw [BitVec.toNat_setWidth, Nat.mod_eq_of_lt hx]

theorem addsf_sign32 (x : BitVec 64) (hx : x.toNat < 2 ^ 32) :
    Binary32.sign (x.setWidth 32) = addsf_sgn x.toNat := by
  unfold Binary32.sign addsf_sgn; rw [addsf_f32_toNat x hx]

/-- The pattern is the sign bit plus the magnitude. -/
theorem addsf_pattern (x : BitVec 64) (hx : x.toNat < 2 ^ 32) :
    x.setWidth 32 = BitVec.ofNat 32 (Binary32.signBit (addsf_sgn x.toNat) + x.toNat % 2 ^ 31) := by
  apply BitVec.eq_of_toNat_eq
  rw [addsf_f32_toNat x hx, BitVec.toNat_ofNat]
  unfold Binary32.signBit addsf_sgn
  simp only [Nat.reducePow] at *
  split <;> rename_i h <;> simp only [decide_eq_true_eq] at h <;> omega

/-- `x` itself, as the pattern zero-extended. -/
theorem addsf_self_reg (x : BitVec 64) (hx : x.toNat < 2 ^ 32) :
    x = (x.setWidth 32).setWidth 64 := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_setWidth, addsf_f32_toNat x hx, Nat.mod_eq_of_lt (by omega)]

theorem addsf_toNat_expF (x : BitVec 64) :
    (x &&& 0x7f800000#64).toNat = x.toNat % 2 ^ 31 / 2 ^ 23 * 2 ^ 23 := by
  have h : (0x7f800000#64 : BitVec 64) = (0xff#64) <<< 23 := rfl
  rw [h, BitVec.toNat_and, BitVec.toNat_shiftLeft, Nat.shiftLeft_eq,
    show (0xff#64).toNat = 2 ^ 8 - 1 from rfl, Nat.mod_eq_of_lt (by decide)]
  apply Nat.eq_of_testBit_eq
  intro i
  rw [Nat.testBit_and, Nat.testBit_mul_two_pow, Nat.testBit_mul_two_pow]
  by_cases hi : 23 ≤ i
  · rw [Nat.testBit_div_two_pow, Nat.testBit_mod_two_pow, Nat.testBit_two_pow_sub_one,
      show i - 23 + 23 = i by omega]
    by_cases h31 : i < 31
    · simp [hi, h31, show i - 23 < 8 by omega]
    · simp [hi, h31, show ¬ (i - 23 < 8) by omega]
  · simp [hi]

theorem addsf_toNat_or_imp (y : BitVec 64) :
    ((y &&& 0x7fffff#64) ||| 0x800000#64).toNat = 2 ^ 23 + y.toNat % 2 ^ 23 := by
  rw [BitVec.toNat_or, addsf_toNat_frac, show (0x800000#64).toNat = 2 ^ 23 from rfl, Nat.or_comm]
  have := Nat.two_pow_add_eq_or_of_lt (Nat.mod_lt y.toNat (show 0 < 2 ^ 23 by decide)) 1
  simp only [Nat.mul_one] at this
  exact this.symm

theorem addsf_toNat_shr23 (x : BitVec 64) :
    ((x &&& 0x7fffffff#64) >>> 23).toNat = x.toNat % 2 ^ 31 / 2 ^ 23 := by
  rw [BitVec.toNat_ushiftRight, addsf_toNat_abs, Nat.shiftRight_eq_div_pow]

/-- A pattern below `2^24` in magnitude: the significand the code takes for it (without the
implicit bit when subnormal) is the magnitude itself. -/
theorem addsf_my_lin (y : BitVec 64) (hy : y.toNat % 2 ^ 31 < 2 ^ 24) :
    (if (y &&& 0x7fffffff#64) >>> 23 = 0#64 then y &&& 0x7fffff#64
      else (y &&& 0x7fffff#64) ||| 0x800000#64).toNat = y.toNat % 2 ^ 31 := by
  have hs := addsf_toNat_shr23 y
  by_cases h : (y &&& 0x7fffffff#64) >>> 23 = 0#64
  · rw [ite_eq_left h, addsf_toNat_frac]
    rw [h] at hs
    simp only [BitVec.toNat_ofNat, Nat.zero_mod] at hs
    have : y.toNat % 2 ^ 31 < 2 ^ 23 := by
      have h1 := Nat.div_add_mod (y.toNat % 2 ^ 31) (2 ^ 23)
      have h2 := Nat.mod_lt (y.toNat % 2 ^ 31) (show 0 < 2 ^ 23 by decide)
      rw [← hs] at h1
      omega
    rw [← Nat.mod_mod_of_dvd y.toNat (show 2 ^ 23 ∣ 2 ^ 31 by decide), Nat.mod_eq_of_lt this]
  · rw [ite_eq_right h, addsf_toNat_or_imp]
    have h1 : y.toNat % 2 ^ 31 / 2 ^ 23 ≠ 0 := by
      intro h0; apply h; apply BitVec.eq_of_toNat_eq; rw [hs, h0]; rfl
    have h2 : y.toNat % 2 ^ 31 / 2 ^ 23 = 1 := by
      have : y.toNat % 2 ^ 31 / 2 ^ 23 < 2 := (Nat.div_lt_iff_lt_mul (by decide)).2 (by simpa using hy)
      omega
    rw [← Nat.mod_mod_of_dvd y.toNat (show 2 ^ 23 ∣ 2 ^ 31 by decide)]
    have := Nat.div_add_mod (y.toNat % 2 ^ 31) (2 ^ 23)
    rw [h2] at this
    omega

end Builtins.Float.Addsf3
