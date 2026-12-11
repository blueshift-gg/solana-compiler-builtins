import Ieee754.Binary32.Int128Conv
import Builtins.Float.FixunssftiMath
import Builtins.Float.FixdftiMath

/-!
# `__fixsfti`: the transcription meets the model

`fixsftiLo`/`fixsftiHi` transcribe the two result halves of `__fixsfti`'s bytecode
(`Builtins/Float/Fixsfti.lean`, Rust `src/float/fixsfti.rs`) in `BitVec 64`, on
`d = (x << 33) - 1.0·2^33` (`fixsftiD`, as `__fixsfdi`'s) and the sign mask `s`
(`fixsftiS`): on `[1, 2^64)` `__fixsfdi`'s shift negated by `s` (high half `s`), on
`[2^64, 2^127)` the halves of `±m · 2^(E - 189)` with the significand negated first
(`fixsfti_two_word`, through `toi128_shl_sext`), and the saturation `i128::MAX ^ s`.
`fixsfti_eq` proves `hi ++ lo = toInt128Sat (f32Arg x)` for every register `x`, one case per
range of the low half's magnitude bits, as `fixs32Impl_eq` does for `__fixsfdi`.
-/

namespace Builtins.Float

open Ieee754

/-- `d = (x << 33) - 1.0·2^33` (wrapping): `|x|`'s bits on top, offset by `1.0`. -/
def fixsftiD (x : BitVec 64) : BitVec 64 := x <<< 33 + 0x8100000000000000#64

/-- The sign mask of the low half: all ones for a negative `x`, else 0. -/
def fixsftiS (x : BitVec 64) : BitVec 64 := (x <<< 32).sshiftRight 63

/-- The significand of `|x|` with the implicit bit on bit 62, negated for a negative `x`
(`(m ^ s) - s`): the two-word path of `__fixsfti`. -/
def fixsftiSm (x : BitVec 64) : BitVec 64 :=
  ((x <<< 32 >>> 32 <<< 39 &&& 0x3fffff8000000000#64 ||| 0x4000000000000000#64) ^^^
    fixsftiS x) - fixsftiS x

/-- The low half (`r0`) of `__fixsfti`'s bytecode, transcribed. -/
def fixsftiLo (x : BitVec 64) : BitVec 64 :=
  if fixsftiD x < 0x4000000000000000#64 then
    (((x <<< 32 >>> 32 <<< 40 ||| 0x8000000000000000#64) >>>
      ((fixsftiD x >>> 56 ^^^ 63#64).toNat % 64)) ^^^ fixsftiS x) - fixsftiS x
  else if fixsftiD x < 0x7f00000000000000#64 then
    fixsftiSm x <<< 1 <<< ((fixsftiD x >>> 56 + 0xffffffffffffffc1#64).toNat % 64)
  else if fixsftiD x < 0x8000000000000001#64 then fixsftiS x ^^^ -1#64
  else 0

/-- The high half (`r2`) of `__fixsfti`'s bytecode, transcribed. -/
def fixsftiHi (x : BitVec 64) : BitVec 64 :=
  if fixsftiD x < 0x4000000000000000#64 then fixsftiS x
  else if fixsftiD x < 0x7f00000000000000#64 then
    (fixsftiSm x).sshiftRight ((fixsftiD x >>> 56 + 0xffffffffffffffc1#64 ^^^ 63#64).toNat % 64)
  else if fixsftiD x < 0x8000000000000001#64 then fixsftiS x ^^^ 0x7fffffffffffffff#64
  else 0

/-- The significand with the implicit bit on bit 62: `m >> 1`, as the source writes it
(LLVM turns it into a mask). -/
theorem fixsfti_m62_eq (A : BitVec 64) :
    A <<< 39 &&& 0x3fffff8000000000#64 ||| 0x4000000000000000#64 =
      ((A <<< 40) ||| 0x8000000000000000#64) >>> 1 := by
  have c1 : ∀ i : Fin 64, (0x3fffff8000000000#64).getLsbD i = decide (39 ≤ i.val ∧ i.val < 62) := by
    decide
  have c2 : ∀ i : Fin 64, (0x4000000000000000#64).getLsbD i = decide (i.val = 62) := by decide
  have c3 : ∀ i : Fin 64, (0x8000000000000000#64).getLsbD i = decide (i.val = 63) := by decide
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  simp only [BitVec.getLsbD_or, BitVec.getLsbD_and, BitVec.getLsbD_shiftLeft,
    BitVec.getLsbD_ushiftRight, c1 ⟨i, hi⟩, c2 ⟨i, hi⟩]
  by_cases h : 1 + i < 64
  · rw [c3 ⟨1 + i, h⟩]
    by_cases h10 : i < 39
    · simp [h10, show 1 + i < 40 by omega]; omega
    · simp [h10, show ¬ 1 + i < 40 by omega, show 1 + i - 40 = i - 39 by omega]
      by_cases h62 : i = 62
      · simp [h62]
      · simp [h62, hi, h, show 39 ≤ i by omega, show i < 62 by omega,
          show ¬ 1 + i = 63 by omega]
  · have : i = 63 := by omega
    subst this
    simp

/-- The two-word path of `__fixsfti`: for `2^64 ≤ |x| < 2^127` (the low half `a`, `|x|`'s
bits `A = a mod 2^31`), the halves are those of `±m · 2^(E - 189)`
(`m = (2^23 + f) · 2^39`), the value `±(2^23 + f) · 2^(E - 150)`. -/
theorem fixsfti_two_word (x : BitVec 64) (h1 : 0x5f800000 ≤ x.toNat % 2 ^ 32 % 2 ^ 31)
    (h2 : x.toNat % 2 ^ 32 % 2 ^ 31 < 0x7f000000) :
    (fixsftiSm x).sshiftRight ((fixsftiD x >>> 56 + 0xffffffffffffffc1#64 ^^^ 63#64).toNat % 64) ++
      fixsftiSm x <<< 1 <<< ((fixsftiD x >>> 56 + 0xffffffffffffffc1#64).toNat % 64) =
      if 2 ^ 31 ≤ x.toNat % 2 ^ 32 then
        -BitVec.ofNat 128 ((2 ^ 23 + x.toNat % 2 ^ 32 % 2 ^ 31 % 2 ^ 23) *
          2 ^ (x.toNat % 2 ^ 32 % 2 ^ 31 / 2 ^ 23 - 150))
      else BitVec.ofNat 128 ((2 ^ 23 + x.toNat % 2 ^ 32 % 2 ^ 31 % 2 ^ 23) *
          2 ^ (x.toNat % 2 ^ 32 % 2 ^ 31 / 2 ^ 23 - 150)) := by
  have hk := toNat_shl32 x
  have h33 := toNat_shl33 x
  have hm := sign_mask x
  rw [toNat_f32Arg] at hk
  have hA : (x <<< 32 >>> 32).toNat = x.toNat % 2 ^ 32 := by
    rw [BitVec.toNat_ushiftRight, hk, Nat.shiftRight_eq_div_pow]; omega
  generalize ha : x.toNat % 2 ^ 32 = a at hk h33 hm hA h1 h2 ⊢
  generalize hb : a % 2 ^ 31 = b at h33 h1 h2 ⊢
  have hd : (fixsftiD x >>> 56).toNat = b / 2 ^ 23 - 127 := by
    unfold fixsftiD
    rw [BitVec.toNat_ushiftRight, BitVec.toNat_add, h33, Nat.shiftRight_eq_div_pow]
    simp only [BitVec.toNat_ofNat]
    omega
  have hj : (fixsftiD x >>> 56 + 0xffffffffffffffc1#64).toNat = b / 2 ^ 23 - 190 := by
    rw [BitVec.toNat_add, hd]
    simp only [BitVec.toNat_ofNat]
    omega
  have hj64 : b / 2 ^ 23 - 190 < 64 := by omega
  have hx := toi128_xor63 ⟨_, hj64⟩
  simp only at hx
  have hj' : (fixsftiD x >>> 56 + 0xffffffffffffffc1#64 ^^^ 63#64).toNat % 64 =
      64 - (b / 2 ^ 23 - 189) := by
    rw [BitVec.toNat_xor, hj, show (63#64).toNat = 63 from rfl, hx]
    omega
  rw [hj', hj, Nat.mod_eq_of_lt hj64, show b / 2 ^ 23 - 190 = (b / 2 ^ 23 - 189) - 1 by omega,
    toi128_shl_sext _ _ (by omega) (by omega)]
  unfold fixsftiSm fixsftiS
  rw [hm]
  have hm62 : (x <<< 32 >>> 32 <<< 39 &&& 0x3fffff8000000000#64 ||| 0x4000000000000000#64).toNat =
      (2 ^ 23 + b % 2 ^ 23) * 2 ^ 39 := by
    rw [fixsfti_m62_eq, BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow,
      show x <<< 32 >>> 32 = BitVec.ofNat 64 a from by
        apply BitVec.eq_of_toNat_eq; rw [hA, BitVec.toNat_ofNat]; omega,
      sig40]
    omega
  generalize x <<< 32 >>> 32 <<< 39 &&& 0x3fffff8000000000#64 ||| 0x4000000000000000#64 = m
    at hm62
  have hv : m.toNat * 2 ^ (b / 2 ^ 23 - 189) = (2 ^ 23 + b % 2 ^ 23) * 2 ^ (b / 2 ^ 23 - 150) := by
    rw [hm62, Nat.mul_assoc, ← Nat.pow_add, show 39 + (b / 2 ^ 23 - 189) = b / 2 ^ 23 - 150 by
      omega]
  have hbd : (2 ^ 23 + b % 2 ^ 23) * 2 ^ (b / 2 ^ 23 - 150) < 2 ^ 127 :=
    calc (2 ^ 23 + b % 2 ^ 23) * 2 ^ (b / 2 ^ 23 - 150) < 2 ^ 24 * 2 ^ 103 :=
          Nat.mul_lt_mul_of_lt_of_le (by omega)
            (Nat.pow_le_pow_right (by decide) (by omega)) (Nat.two_pow_pos _)
      _ = 2 ^ 127 := by decide
  have hz : m.setWidth 128 <<< (b / 2 ^ 23 - 189) =
      BitVec.ofNat 128 ((2 ^ 23 + b % 2 ^ 23) * 2 ^ (b / 2 ^ 23 - 150)) := by
    apply BitVec.eq_of_toNat_eq
    rw [toi128_zext_shl_toNat _ _ (by rw [hv]; omega), hv, BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt (Nat.lt_trans hbd (by decide))]
  have hmsb : m.msb = false := by
    rw [BitVec.msb_eq_decide]; simp only [decide_eq_false_iff_not]; omega
  by_cases hs : 2 ^ 31 ≤ a
  · simp only [hs, ite_true]
    rw [xor_neg_one_sub, toi128_signExtend_neg _ (by omega) (by omega), toi128_neg_shiftLeft, hz]
  · simp only [hs, ite_false, BitVec.xor_zero, BitVec.sub_zero]
    rw [BitVec.signExtend_eq_setWidth_of_msb_false hmsb, hz]

/-- The value for `E ≥ 254`: at least `2^127`. -/
theorem fixsfti_truncNat_ge (f E : Nat) (hE : 254 ≤ E) :
    2 ^ 127 ≤ Binary32.truncNat (2 ^ 23 + f) ((E : Int) - 150) := by
  unfold Binary32.truncNat
  rw [ite_eq_left (by omega)]
  calc 2 ^ 127 = 2 ^ 23 * 2 ^ 104 := by decide
    _ ≤ (2 ^ 23 + f) * 2 ^ ((E : Int) - 150).toNat :=
      Nat.mul_le_mul (by omega) (Nat.pow_le_pow_right (by decide) (by omega))

/-- The transcription is the model: `hi ++ lo = toInt128Sat` of the low half. -/
theorem fixsfti_eq (x : BitVec 64) :
    fixsftiHi x ++ fixsftiLo x = Binary32.toInt128Sat (f32Arg x) := by
  have hk := toNat_shl32 x
  have h33 := toNat_shl33 x
  have hm := sign_mask x
  have ha := toNat_f32Arg x
  have htw := fixsfti_two_word x
  rw [← ha] at h33 hm htw
  rw [toNat_f32Arg] at hk
  rw [← ha] at hk
  have hx32 : x <<< 32 >>> 32 = BitVec.ofNat 64 (f32Arg x).toNat := by
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_ushiftRight, hk, Nat.shiftRight_eq_div_pow, BitVec.toNat_ofNat]
    have := (f32Arg x).isLt
    omega
  generalize hy : f32Arg x = y at *
  have hy32 := y.isLt
  generalize hA : y.toNat = a at *
  have hd : (fixsftiD x).toNat = (a % 2 ^ 31 * 2 ^ 33 + 0x8100000000000000) % 2 ^ 64 := by
    unfold fixsftiD; rw [BitVec.toNat_add, h33]; rfl
  have hsign : Binary32.sign y = decide (2 ^ 31 ≤ a) := by simp [Binary32.sign, hA]
  unfold fixsftiHi fixsftiLo Binary32.toInt128Sat
  simp only [BitVec.lt_def, hd, BitVec.toNat_ofNat]
  unfold fixsftiS
  rw [hm]
  by_cases h1 : a % 2 ^ 31 < 0x3f800000
  · -- `|x| < 1`: 0
    simp (disch := omega) only [toi128_ite_pos, toi128_ite_neg]
    have h0 : (0 : BitVec 64) ++ (0 : BitVec 64) = (0 : BitVec 128) := by decide
    rw [h0]
    by_cases hz : a % 2 ^ 31 = 0
    · rw [decodeSf_zero y (by omega)]
    · by_cases hs : a % 2 ^ 31 < 2 ^ 23
      · rw [decodeSf_sub y (by omega) (by omega)]
        simp only [hA]
        rw [truncNat_sub _ (by omega)]
        simp
      · rw [decodeSf_normal y (by omega) (by omega)]
        simp only [hA]
        rw [truncNat_zero _ _ (by omega) (by omega)]
        simp
  by_cases h2 : a % 2 ^ 31 < 0x5f800000
  · -- `[1, 2^64)`: one word, negated for a negative `x`
    simp (disch := omega) only [toi128_ite_pos]
    rw [decodeSf_normal y (by omega) (by omega), hsign]
    simp only [hA]
    have hlt := truncNat_lt (a % 2 ^ 31 % 2 ^ 23) (a % 2 ^ 31 / 2 ^ 23) (by omega) (by omega)
    rw [ite_eq_right (Nat.not_le.2 (Nat.lt_trans hlt (by decide)))]
    have hsh : (fixsftiD x >>> 56 ^^^ 63#64).toNat % 64 = 190 - a % 2 ^ 31 / 2 ^ 23 := by
      have hd56 : (fixsftiD x >>> 56).toNat = a % 2 ^ 31 / 2 ^ 23 - 127 := by
        rw [BitVec.toNat_ushiftRight, hd, Nat.shiftRight_eq_div_pow]
        omega
      have hE : a % 2 ^ 31 / 2 ^ 23 - 127 < 64 := by omega
      have hx63 := toi128_xor63 ⟨_, hE⟩
      simp only at hx63
      rw [BitVec.toNat_xor, hd56, show (63#64).toNat = 63 from rfl, hx63]
      omega
    have hr : ((BitVec.ofNat 64 a <<< 40 ||| 0x8000000000000000#64) >>>
        ((fixsftiD x >>> 56 ^^^ 63#64).toNat % 64)) =
        BitVec.ofNat 64 (Binary32.truncNat (2 ^ 23 + a % 2 ^ 31 % 2 ^ 23)
          ((a % 2 ^ 31 / 2 ^ 23 : Nat) - 150)) := by
      apply BitVec.eq_of_toNat_eq
      rw [BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow, sig40, hsh,
        conv_trunc _ _ (by omega) (by omega), BitVec.toNat_ofNat, Nat.mod_eq_of_lt hlt,
        show a % 2 ^ 23 = a % 2 ^ 31 % 2 ^ 23 by omega]
    have hv1 : 1 ≤ Binary32.truncNat (2 ^ 23 + a % 2 ^ 31 % 2 ^ 23)
        ((a % 2 ^ 31 / 2 ^ 23 : Nat) - 150) := by
      rw [← conv_trunc _ _ (by omega) (by omega)]
      exact (Nat.le_div_iff_mul_le (Nat.two_pow_pos _)).2 (by
        rw [Nat.one_mul]
        calc 2 ^ (190 - a % 2 ^ 31 / 2 ^ 23) ≤ 2 ^ 63 := Nat.pow_le_pow_right (by decide) (by omega)
          _ ≤ _ := by omega)
    rw [hx32, hr]
    generalize Binary32.truncNat (2 ^ 23 + a % 2 ^ 31 % 2 ^ 23)
      ((a % 2 ^ 31 / 2 ^ 23 : Nat) - 150) = v at hlt hv1 ⊢
    have hv : (BitVec.ofNat 64 v).toNat = v := by rw [BitVec.toNat_ofNat]; omega
    by_cases hs : 2 ^ 31 ≤ a
    · simp only [hs, ite_true, decide_true, xor_neg_one_sub]
      rw [toi128_neg_append _ (by omega), hv]
    · simp only [hs, ite_false, decide_false, Bool.false_eq_true, BitVec.xor_zero,
        BitVec.sub_zero]
      rw [show (0#64) = (0 : BitVec 64) from rfl, toi128_zero_append, hv]
  by_cases h3 : a % 2 ^ 31 < 0x7f000000
  · -- `[2^64, 2^127)`: two words
    simp (disch := omega) only [toi128_ite_pos, toi128_ite_neg]
    rw [htw (by omega) h3, decodeSf_normal y (by omega) (by omega), hsign]
    simp only [hA]
    unfold Binary32.truncNat
    simp (disch := omega) only [toi128_ite_pos]
    rw [show ((a % 2 ^ 31 / 2 ^ 23 : Nat) - 150 : Int).toNat = a % 2 ^ 31 / 2 ^ 23 - 150 by
      omega]
    have hb : (2 ^ 23 + a % 2 ^ 31 % 2 ^ 23) * 2 ^ (a % 2 ^ 31 / 2 ^ 23 - 150) < 2 ^ 127 :=
      calc (2 ^ 23 + a % 2 ^ 31 % 2 ^ 23) * 2 ^ (a % 2 ^ 31 / 2 ^ 23 - 150) < 2 ^ 24 * 2 ^ 103 :=
            Nat.mul_lt_mul_of_lt_of_le (by omega)
              (Nat.pow_le_pow_right (by decide) (by omega)) (Nat.two_pow_pos _)
        _ = 2 ^ 127 := by decide
    rw [ite_eq_right (Nat.not_le.2 hb)]
    by_cases hs : 2 ^ 31 ≤ a <;> simp [hs]
  by_cases h4 : a % 2 ^ 31 ≤ 0x7f800000
  · -- `[2^127, ∞]`: saturate by the sign
    simp (disch := omega) only [toi128_ite_pos, toi128_ite_neg]
    by_cases hi : a % 2 ^ 31 = 0x7f800000
    · rw [decodeSf_inf y (by omega), hsign]
      by_cases hs : 2 ^ 31 ≤ a <;> simp [hs] <;> decide
    · rw [decodeSf_normal y (by omega) (by omega), hsign]
      simp only [hA]
      rw [ite_eq_left (fixsfti_truncNat_ge _ _ (by omega))]
      by_cases hs : 2 ^ 31 ≤ a <;> simp [hs] <;> decide
  · -- NaN: 0
    simp (disch := omega) only [toi128_ite_pos, toi128_ite_neg]
    rw [decodeSf_nan y (by omega)]
    decide

end Builtins.Float
