import Builtins.Float.FixunssfdiMath

/-!
# `__fixsfdi`: the transcription meets the model

`fixs32Impl` transcribes the bytecode of `__fixsfdi` (`src/float/fixsfdi.rs`) in
`BitVec 64`: `d = (x << 33) - 1.0·2^33` (the f32's bits below the sign on top, offset by
`1.0`, wrapping), one unsigned comparison of `d` for the conversion range `1 ≤ |x| < 2^63`
and one for `[2^63, ∞]`; on the conversion range the shift
`((x << 32 >> 32 << 40) | 2^63) >> ((d >> 56) ^ 63)` negated branch-free by the sign mask
`s = (x << 32) >>s 63` (`(r ^ s) - s`), on the saturation range `s ^ i64::MAX`.
`fixs32Impl_eq` proves it equal to the model's `Binary32.toInt64Sat` of the low half.

As for `__fixunssfdi` (`FixunssfdiMath.lean`, whose lemmas it reuses), the proof works in
`Nat` on the low half `a` and its bits below the sign `A = a mod 2^31`:
`d = (A - 0x3f800000)·2^33 mod 2^64`, and on the conversion range `d >> 56 = E - 127`.
-/

namespace Builtins.Float

open Ieee754

/-- The bytecode of `__fixsfdi`, transcribed: the two `if`s are its unsigned comparisons
of `d` (`if r3 > r2`). -/
def fixs32Impl (x : BitVec 64) : BitVec 64 :=
  if x <<< 33 + 0x8100000000000000#64 < 0x3f00000000000000#64 then
    ((((x <<< 32 >>> 32 <<< 40) ||| 0x8000000000000000#64) >>>
      (((x <<< 33 + 0x8100000000000000#64) >>> 56 ^^^ 63#64).toNat % 64)) ^^^
        (x <<< 32).sshiftRight 63) - (x <<< 32).sshiftRight 63
  else if x <<< 33 + 0x8100000000000000#64 < 0x8000000000000001#64 then
    (x <<< 32).sshiftRight 63 ^^^ 0x7fffffffffffffff#64
  else 0#64


/-- The significand with the implicit bit on bit 63: setting bit 63 of `b << 40`. -/
theorem sig40 (b : Nat) : (BitVec.ofNat 64 b <<< 40 ||| 0x8000000000000000#64).toNat =
    (2 ^ 23 + b % 2 ^ 23) * 2 ^ 40 := by
  rw [BitVec.toNat_or, BitVec.toNat_shiftLeft, Nat.shiftLeft_eq, BitVec.toNat_ofNat,
    show (0x8000000000000000#64).toNat = 2 ^ 63 from rfl,
    or_two_pow63 _ (Nat.mod_lt _ (by decide))]
  have : b % 2 ^ 64 * 2 ^ 40 % 2 ^ 64 % 2 ^ 63 = b % 2 ^ 23 * 2 ^ 40 := by
    rw [Nat.mod_mod_of_dvd _ (by decide : 2 ^ 63 ∣ 2 ^ 64),
      show (2 : Nat) ^ 63 = 2 ^ 23 * 2 ^ 40 by decide, Nat.mul_mod_mul_right,
      Nat.mod_mod_of_dvd _ (by decide : 2 ^ 23 ∣ 2 ^ 64)]
  rw [this, Nat.add_mul]; omega

/-- `sshiftRight 63` of `x << 32`: all ones if bit 31 of `x` is set, else 0. -/
theorem sign_mask (x : BitVec 64) :
    (x <<< 32).sshiftRight 63 = if 2 ^ 31 ≤ x.toNat % 2 ^ 32 then -1#64 else 0#64 := by
  have hk := toNat_shl32 x
  rw [toNat_f32Arg] at hk
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_sshiftRight, BitVec.msb_eq_decide, hk]
  split
  · rename_i h
    simp only [decide_eq_true_eq] at h
    rw [ite_eq_left (by omega)]
    rw [Nat.shiftRight_eq_div_pow, show (-1#64).toNat = 2 ^ 64 - 1 from rfl]
    have := Nat.mod_lt x.toNat (show 0 < 2 ^ 32 by decide)
    omega
  · rename_i h
    simp only [decide_eq_true_eq] at h
    rw [ite_eq_right (by omega), Nat.shiftRight_eq_div_pow, show (0#64).toNat = 0 from rfl]
    omega


/-- `(r ^ -1) - (-1) = -r`: the negation of the branch-free `(r ^ s) - s`. -/
theorem xor_neg_one_sub (r : BitVec 64) : (r ^^^ -1#64) - -1#64 = -r := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.neg_one_eq_allOnes, BitVec.xor_allOnes, BitVec.toNat_sub, BitVec.toNat_not,
    BitVec.toNat_neg, BitVec.toNat_allOnes]
  have := r.isLt
  omega

/-- `(x << 33).toNat` is the f32's bits below the sign, times `2^33`. -/
theorem toNat_shl33 (x : BitVec 64) : (x <<< 33).toNat = x.toNat % 2 ^ 32 % 2 ^ 31 * 2 ^ 33 := by
  rw [BitVec.toNat_shiftLeft, Nat.shiftLeft_eq,
    show (2 : Nat) ^ 64 = 2 ^ 31 * 2 ^ 33 by decide, Nat.mul_mod_mul_right,
    Nat.mod_mod_of_dvd _ (by decide : 2 ^ 31 ∣ 2 ^ 32)]

/-- The value for `E ≤ 189`: below `2^63`. -/
theorem truncNat_lt63 (f E : Nat) (hf : f < 2 ^ 23) (hE : E ≤ 189) :
    Binary32.truncNat (2 ^ 23 + f) ((E : Int) - 150) < 2 ^ 63 := by
  unfold Binary32.truncNat
  split
  · have : 2 ^ ((E : Int) - 150).toNat ≤ 2 ^ 39 := Nat.pow_le_pow_right (by decide) (by omega)
    calc (2 ^ 23 + f) * 2 ^ ((E : Int) - 150).toNat < 2 ^ 24 * 2 ^ 39 :=
          Nat.mul_lt_mul_of_lt_of_le (by omega) this (Nat.two_pow_pos _)
      _ = 2 ^ 63 := by decide
  · exact Nat.lt_of_le_of_lt (Nat.div_le_self _ _) (by omega)

/-- The value for `E ≥ 190`: at least `2^63`. -/
theorem truncNat_ge63 (f E : Nat) (hE : 190 ≤ E) :
    2 ^ 63 ≤ Binary32.truncNat (2 ^ 23 + f) ((E : Int) - 150) := by
  unfold Binary32.truncNat
  rw [ite_eq_left (by omega)]
  calc 2 ^ 63 = 2 ^ 23 * 2 ^ 40 := by decide
    _ ≤ (2 ^ 23 + f) * 2 ^ ((E : Int) - 150).toNat :=
      Nat.mul_le_mul (by omega) (Nat.pow_le_pow_right (by decide) (by omega))

/-- The transcription is the model: `fixs32Impl x = toInt64Sat` of the low half. -/
theorem fixs32Impl_eq (x : BitVec 64) : fixs32Impl x = Binary32.toInt64Sat (f32Arg x) := by
  have hk := toNat_shl32 x
  have h33 := toNat_shl33 x
  have hm := sign_mask x
  have ha := toNat_f32Arg x
  rw [← ha] at h33 hm
  rw [toNat_f32Arg] at hk
  rw [← ha] at hk
  generalize hy : f32Arg x = y at *
  have hy32 := y.isLt
  generalize hA : y.toNat = a at *
  have hd : (x <<< 33 + 0x8100000000000000#64).toNat =
      (a % 2 ^ 31 * 2 ^ 33 + 0x8100000000000000) % 2 ^ 64 := by
    rw [BitVec.toNat_add, h33]; rfl
  have hsign : Binary32.sign y = decide (2 ^ 31 ≤ a) := by simp [Binary32.sign, hA]
  unfold fixs32Impl Binary32.toInt64Sat
  simp only [BitVec.lt_def, hd, BitVec.toNat_ofNat, hm]
  by_cases h1 : a % 2 ^ 31 < 0x3f800000
  · -- `|x| < 1`: 0
    rw [ite_eq_right (by omega), ite_eq_right (by omega)]
    by_cases hz : a % 2 ^ 31 = 0
    · rw [decodeSf_zero y (by omega)]; rfl
    · by_cases hs : a % 2 ^ 31 < 2 ^ 23
      · rw [decodeSf_sub y (by omega) (by omega)]
        simp only [hA]
        rw [truncNat_sub _ (by omega)]
        simp
      · rw [decodeSf_normal y (by omega) (by omega)]
        simp only [hA]
        rw [truncNat_zero _ _ (by omega) (by omega)]
        simp
  by_cases h2 : a % 2 ^ 31 < 0x5f000000
  · -- the conversion range `1 ≤ |x| < 2^63`
    rw [ite_eq_left (by omega)]
    rw [decodeSf_normal y (by omega) (by omega), hsign]
    simp only [hA]
    rw [ite_eq_right (Nat.not_le.2 (truncNat_lt63 _ _ (by omega) (by omega)))]
    have hx : x <<< 32 >>> 32 = BitVec.ofNat 64 a := by
      apply BitVec.eq_of_toNat_eq
      rw [BitVec.toNat_ushiftRight, hk, Nat.shiftRight_eq_div_pow, BitVec.toNat_ofNat]
      omega
    have hsh : ((x <<< 33 + 0x8100000000000000#64) >>> 56 ^^^ 63#64).toNat % 64 =
        190 - a % 2 ^ 31 / 2 ^ 23 := by
      have hd56 : ((x <<< 33 + 0x8100000000000000#64) >>> 56).toNat = a % 2 ^ 31 / 2 ^ 23 - 127 := by
        rw [BitVec.toNat_ushiftRight, hd, Nat.shiftRight_eq_div_pow]
        omega
      have hE : a % 2 ^ 31 / 2 ^ 23 - 127 < 64 := by omega
      have hx63 := xor63 ⟨_, hE⟩
      simp only at hx63
      rw [BitVec.toNat_xor, hd56, show (63#64).toNat = 63 from rfl, hx63]
      omega
    have hr : ((BitVec.ofNat 64 a <<< 40 ||| 0x8000000000000000#64) >>>
        (((x <<< 33 + 0x8100000000000000#64) >>> 56 ^^^ 63#64).toNat % 64)) =
        BitVec.ofNat 64 (Binary32.truncNat (2 ^ 23 + a % 2 ^ 31 % 2 ^ 23)
          ((a % 2 ^ 31 / 2 ^ 23 : Nat) - 150)) := by
      apply BitVec.eq_of_toNat_eq
      rw [BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow, sig40, hsh,
        conv_trunc _ _ (by omega) (by omega), BitVec.toNat_ofNat,
        Nat.mod_eq_of_lt (Nat.lt_trans (truncNat_lt63 _ _ (by omega) (by omega)) (by decide)),
        show a % 2 ^ 23 = a % 2 ^ 31 % 2 ^ 23 by omega]
    rw [hx, hr]
    by_cases hs : 2 ^ 31 ≤ a
    · simp only [hs, ite_true, decide_true, xor_neg_one_sub]
    · simp only [hs, ite_false, decide_false, Bool.false_eq_true, BitVec.xor_zero, BitVec.sub_zero]
  by_cases h3 : a % 2 ^ 31 ≤ 0x7f800000
  · -- `2^63 ≤ |x| ≤ ∞`: saturate by the sign
    rw [ite_eq_right (by omega), ite_eq_left (by omega)]
    by_cases hi : a % 2 ^ 31 = 0x7f800000
    · rw [decodeSf_inf y (by omega), hsign]
      by_cases hs : 2 ^ 31 ≤ a <;> simp only [hs, ite_true, ite_false, decide_true, decide_false,
        Bool.false_eq_true] <;> decide
    · rw [decodeSf_normal y (by omega) (by omega), hsign]
      simp only [hA]
      rw [ite_eq_left (truncNat_ge63 _ _ (by omega))]
      by_cases hs : 2 ^ 31 ≤ a <;> simp only [hs, ite_true, ite_false, decide_true, decide_false,
        Bool.false_eq_true] <;> decide
  · -- NaN: 0
    rw [ite_eq_right (by omega), ite_eq_right (by omega), decodeSf_nan y (by omega)]
    rfl

end Builtins.Float
