import Ieee754.Binary32.IntConv
import Builtins.Float.CmpSf
import Builtins.Float.Extendsfdf2Math
import Builtins.Float.FixunsdfdiMath

/-!
# `__fixunssfdi`: the transcription meets the model

`fixu32Impl` transcribes the bytecode of `__fixunssfdi` (`src/float/fixunssfdi.rs`) in
`BitVec 64`: `k = x << 32` (the f32 bits on top, the high half of the register gone),
`d = k - 1.0·2^32` (as bit patterns, wrapping), one unsigned comparison of `d` for the
conversion range `[1.0, 2^64)` and one for `[2^64, +∞]`, and on the conversion range the
shift `((k >> 32 << 40) | 2^63) >> ((d >> 55) ^ 63)` (the shift amount taken mod 64).
`fixu32Impl_eq` proves it equal to the model's `Binary32.toNat64Sat` of the low half.

The proof works in `Nat` on the low half `a = x mod 2^32` (`omega` with literal
divisors): `d = (a - 0x3f800000)·2^32 mod 2^64`, so the comparisons split `a` at `1.0`,
`2^64` and `+∞`; on the conversion range `d >> 55 = E - 127` for the biased exponent
`E ∈ [127, 190]`, so the shift is `190 - E`, and the shifted value
`(2^23 + f)·2^40 / 2^(190 - E)` is `truncNat (2^23 + f) (E - 150)`.
-/

namespace Builtins.Float

open Ieee754

/-- The bytecode of `__fixunssfdi`, transcribed: the two `if`s are its unsigned
comparisons of `d` (`if r2 > r1`). -/
def fixu32Impl (x : BitVec 64) : BitVec 64 :=
  if x <<< 32 + 0xc080000000000000#64 < 0x2000000000000000#64 then
    ((x <<< 32 >>> 32 <<< 40) ||| 0x8000000000000000#64) >>>
      (((x <<< 32 + 0xc080000000000000#64) >>> 55 ^^^ 63#64).toNat % 64)
  else if x <<< 32 + 0xc080000000000000#64 < 0x4000000000000001#64 then -1#64
  else 0#64


/-- `n ^^^ 63 = 63 - n` below 64. -/
theorem xor63 : ∀ n : Fin 64, n.val ^^^ 63 = 63 - n.val := by decide

/-- The shifted significand: `m · 2^40 / 2^(190 - E)` is `truncNat m (E - 150)`, for
`E ≤ 190`. -/
theorem conv_trunc (m E : Nat) (hE : E ≤ 190) (_ : 0 < E) :
    m * 2 ^ 40 / 2 ^ (190 - E) = Binary32.truncNat m ((E : Int) - 150) := by
  unfold Binary32.truncNat
  by_cases h : 150 ≤ E
  · rw [ite_eq_left (by omega), show ((E : Int) - 150).toNat = E - 150 by omega,
      show 40 = (E - 150) + (190 - E) by omega, Nat.pow_add, ← Nat.mul_assoc,
      Nat.mul_div_cancel _ (Nat.two_pow_pos _)]
  · rw [ite_eq_right (by omega), show (-((E : Int) - 150)).toNat = 150 - E by omega,
      show 190 - E = 40 + (150 - E) by omega, Nat.pow_add, ← Nat.div_div_eq_div_mul,
      Nat.mul_div_cancel _ (Nat.two_pow_pos _)]

/-- The conversion: the significand `2^23 + f` (`f < 2^23`), implicit bit on bit 63,
shifted right by `190 - E`, is `truncNat (2^23 + f) (E - 150)`, for `127 ≤ E ≤ 190`.
`a` is the f32's bits (`a < 2^31`), `E = a / 2^23`, `f = a mod 2^23`. -/
theorem fix32_conv (a : Nat) (h1 : 0x3f800000 ≤ a) (h2 : a < 0x5f800000) :
    ((BitVec.ofNat 64 a <<< 40 ||| 0x8000000000000000#64) >>>
      ((BitVec.ofNat 64 ((a - 0x3f800000) * 2 ^ 32) >>> 55 ^^^ 63#64).toNat % 64)).toNat =
      Binary32.truncNat (2 ^ 23 + a % 2 ^ 23) ((a / 2 ^ 23 : Nat) - 150) := by
  have hd : (BitVec.ofNat 64 ((a - 0x3f800000) * 2 ^ 32) >>> 55).toNat = a / 2 ^ 23 - 127 := by
    rw [BitVec.toNat_ushiftRight, BitVec.toNat_ofNat, Nat.shiftRight_eq_div_pow]
    omega
  have hE : a / 2 ^ 23 - 127 < 64 := by omega
  have hs : ((BitVec.ofNat 64 ((a - 0x3f800000) * 2 ^ 32) >>> 55 ^^^ 63#64).toNat % 64) =
      190 - a / 2 ^ 23 := by
    have hx := xor63 ⟨_, hE⟩
    simp only at hx
    rw [BitVec.toNat_xor, hd, show (63#64).toNat = 63 from rfl, hx]
    omega
  have hm : (BitVec.ofNat 64 a <<< 40 ||| 0x8000000000000000#64).toNat =
      (2 ^ 23 + a % 2 ^ 23) * 2 ^ 40 := by
    rw [BitVec.toNat_or, BitVec.toNat_shiftLeft, Nat.shiftLeft_eq, BitVec.toNat_ofNat,
      show (0x8000000000000000#64).toNat = 2 ^ 63 from rfl,
      or_two_pow63 _ (Nat.mod_lt _ (by decide))]
    have : a % 2 ^ 64 * 2 ^ 40 % 2 ^ 64 % 2 ^ 63 = a % 2 ^ 23 * 2 ^ 40 := by
      rw [Nat.mod_eq_of_lt (by omega : a < 2 ^ 64),
        Nat.mod_mod_of_dvd _ (by decide : 2 ^ 63 ∣ 2 ^ 64),
        show (2 : Nat) ^ 63 = 2 ^ 23 * 2 ^ 40 by decide, Nat.mul_mod_mul_right]
    rw [this, Nat.add_mul]; omega
  rw [BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow, hm, hs]
  exact conv_trunc _ _ (by omega) (by omega)


/-- The value `toNat64Sat` gives a finite positive input `(2^23 + f) · 2^(E - 150)` with
`127 ≤ E ≤ 190`: the truncation, below `2^64`. -/
theorem truncNat_lt (f E : Nat) (hf : f < 2 ^ 23) (hE : E ≤ 190) :
    Binary32.truncNat (2 ^ 23 + f) ((E : Int) - 150) < 2 ^ 64 := by
  unfold Binary32.truncNat
  split
  · have : 2 ^ ((E : Int) - 150).toNat ≤ 2 ^ 40 := Nat.pow_le_pow_right (by decide) (by omega)
    calc (2 ^ 23 + f) * 2 ^ ((E : Int) - 150).toNat < 2 ^ 24 * 2 ^ 40 :=
          Nat.mul_lt_mul_of_lt_of_le (by omega) this (Nat.two_pow_pos _)
      _ = 2 ^ 64 := by decide
  · exact Nat.lt_of_le_of_lt (Nat.div_le_self _ _) (by omega)

/-- The value for `E ≥ 191`: at least `2^64`. -/
theorem truncNat_ge (f E : Nat) (hE : 191 ≤ E) :
    2 ^ 64 ≤ Binary32.truncNat (2 ^ 23 + f) ((E : Int) - 150) := by
  unfold Binary32.truncNat
  rw [ite_eq_left (by omega)]
  calc 2 ^ 64 = 2 ^ 23 * 2 ^ 41 := by decide
    _ ≤ (2 ^ 23 + f) * 2 ^ ((E : Int) - 150).toNat :=
      Nat.mul_le_mul (by omega) (Nat.pow_le_pow_right (by decide) (by omega))

/-- The value for `E ≤ 126` (below 1): 0. -/
theorem truncNat_zero (f E : Nat) (hf : f < 2 ^ 23) (hE : E ≤ 126) :
    Binary32.truncNat (2 ^ 23 + f) ((E : Int) - 150) = 0 := by
  unfold Binary32.truncNat
  rw [ite_eq_right (by omega)]
  apply Nat.div_eq_of_lt
  calc 2 ^ 23 + f < 2 ^ 24 := by omega
    _ ≤ 2 ^ (-((E : Int) - 150)).toNat := Nat.pow_le_pow_right (by decide) (by omega)

/-- A subnormal truncates to 0. -/
theorem truncNat_sub (f : Nat) (hf : f < 2 ^ 23) : Binary32.truncNat f (-149) = 0 := by
  unfold Binary32.truncNat
  rw [ite_eq_right (by omega)]
  exact Nat.div_eq_of_lt (Nat.lt_of_lt_of_le hf (Nat.pow_le_pow_right (by decide) (by decide)))

/-- The transcription is the model: `fixu32Impl x = toNat64Sat` of the low half. -/
theorem fixu32Impl_eq (x : BitVec 64) : fixu32Impl x = Binary32.toNat64Sat (f32Arg x) := by
  have hk := toNat_shl32 x
  have ha := toNat_f32Arg x
  generalize hy : f32Arg x = y at *
  have hy32 := y.isLt
  generalize hA : y.toNat = a at *
  have hd : (x <<< 32 + 0xc080000000000000#64).toNat = (a * 2 ^ 32 + 0xc080000000000000) % 2 ^ 64 := by
    rw [BitVec.toNat_add, hk]; rfl
  have hsign : Binary32.sign y = decide (2 ^ 31 ≤ a) := by simp [Binary32.sign, hA]
  unfold fixu32Impl Binary32.toNat64Sat
  simp only [BitVec.lt_def, hd, BitVec.toNat_ofNat]
  by_cases h1 : a < 0x3f800000
  · -- below 1.0 (positive): 0
    rw [ite_eq_right (by omega), ite_eq_right (by omega)]
    by_cases hz : a = 0
    · rw [decodeSf_zero y (by omega)]; rfl
    · by_cases hs : a < 2 ^ 23
      · rw [decodeSf_sub y (by omega) (by omega), hsign, decide_eq_false (by omega)]
        simp only [Bool.false_eq_true, ite_false]
        rw [truncNat_sub _ (by omega)]; rfl
      · rw [decodeSf_normal y (by omega) (by omega), hsign, decide_eq_false (by omega)]
        simp only [Bool.false_eq_true, ite_false]
        rw [truncNat_zero _ _ (by omega) (by omega)]; rfl
  by_cases h2 : a < 0x5f800000
  · -- the conversion range `[1, 2^64)`
    rw [ite_eq_left (by omega)]
    rw [decodeSf_normal y (by omega) (by omega), hsign, decide_eq_false (by omega)]
    simp only [Bool.false_eq_true, ite_false]
    rw [ite_eq_right (Nat.not_le.2 (truncNat_lt _ _ (by omega) (by omega)))]
    apply BitVec.eq_of_toNat_eq
    have hx : x <<< 32 >>> 32 = BitVec.ofNat 64 a := by
      apply BitVec.eq_of_toNat_eq
      rw [BitVec.toNat_ushiftRight, hk, Nat.shiftRight_eq_div_pow, BitVec.toNat_ofNat]
      omega
    have hd' : x <<< 32 + 0xc080000000000000#64 = BitVec.ofNat 64 ((a - 0x3f800000) * 2 ^ 32) := by
      apply BitVec.eq_of_toNat_eq
      rw [hd, BitVec.toNat_ofNat]
      omega
    rw [hx, hd', fix32_conv a (by omega) h2, BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt (truncNat_lt _ _ (by omega) (by omega)), hA,
      Nat.mod_eq_of_lt (show a < 2 ^ 31 by omega)]
  by_cases h3 : a ≤ 0x7f800000
  · -- `[2^64, +∞]`: `u64::MAX`
    rw [ite_eq_right (by omega), ite_eq_left (by omega)]
    by_cases hi : a = 0x7f800000
    · rw [decodeSf_inf y (by omega), hsign, decide_eq_false (by omega)]
      rfl
    · rw [decodeSf_normal y (by omega) (by omega), hsign, decide_eq_false (by omega)]
      simp only [Bool.false_eq_true, ite_false]
      rw [ite_eq_left (truncNat_ge _ _ (by omega))]
      rfl
  · -- NaN and the negatives: 0
    rw [ite_eq_right (by omega), ite_eq_right (by omega)]
    by_cases hs : 2 ^ 31 ≤ a
    · have hs' : Binary32.sign y = true := by rw [hsign]; simp [hs]
      by_cases hA0 : a % 2 ^ 31 = 0
      · rw [decodeSf_zero y (by omega)]; rfl
      by_cases hAs : a % 2 ^ 31 < 2 ^ 23
      · rw [decodeSf_sub y (by omega) (by omega), hs']; rfl
      by_cases hAn : a % 2 ^ 31 < 0x7f800000
      · rw [decodeSf_normal y (by omega) (by omega), hs']; rfl
      by_cases hAi : a % 2 ^ 31 = 0x7f800000
      · rw [decodeSf_inf y (by omega), hs']; rfl
      · rw [decodeSf_nan y (by omega)]; rfl
    · rw [decodeSf_nan y (by omega)]; rfl

end Builtins.Float
