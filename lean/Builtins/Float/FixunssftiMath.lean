import Ieee754.Binary32.Int128Conv
import Builtins.Float.ToI128Math
import Builtins.Float.FixsfdiMath

/-!
# `__fixunssfti`: the transcription meets the model

`fixunssftiLo`/`fixunssftiHi` transcribe the two result halves of `__fixunssfti`'s bytecode
(`Builtins/Float/Fixunssfti.lean`, Rust `src/float/fixunssfti.rs`) in `BitVec 64`, on
`d = (x << 32) - 1.0·2^32` (wrapping) as `__fixunssfdi`'s: on `[1, 2^64)` its shift
(`fix32_conv`), on `[2^64, ∞)` the halves of `m · 2^(E - 190)` (`fixunssfti_two_word`,
through `toi128_shl_zext`), `u128::MAX` for `+∞`. `fixunssfti_eq` proves
`hi ++ lo = toNat128Sat (f32Arg x)` for every register `x`, by `Nat` reasoning on the low
half `a` and its exponent and fraction.
-/

namespace Builtins.Float

open Ieee754

/-- The low half (`r0`) of `__fixunssfti`'s bytecode, transcribed. -/
def fixunssftiLo (x : BitVec 64) : BitVec 64 :=
  if x <<< 32 + 0xc080000000000000#64 < 0x2000000000000000#64 then
    (x <<< 40 ||| 0x8000000000000000#64) >>>
      (((x <<< 32 + 0xc080000000000000#64) >>> 55 ^^^ 63#64).toNat % 64)
  else if x <<< 32 + 0xc080000000000000#64 < 0x4000000000000000#64 then
    x <<< 32 >>> 32 <<< 41 <<< (((x <<< 32 + 0xc080000000000000#64) >>> 55 ^^^ 64#64).toNat % 64)
  else if x <<< 32 + 0xc080000000000000#64 = 0x4000000000000000#64 then -1#64
  else 0

/-- The high half (`r2`) of `__fixunssfti`'s bytecode, transcribed. -/
def fixunssftiHi (x : BitVec 64) : BitVec 64 :=
  if x <<< 32 + 0xc080000000000000#64 < 0x2000000000000000#64 then 0
  else if x <<< 32 + 0xc080000000000000#64 < 0x4000000000000000#64 then
    (x <<< 40 ||| 0x8000000000000000#64) >>>
      (((x <<< 32 + 0xc080000000000000#64) >>> 55 ^^^ 127#64).toNat % 64)
  else if x <<< 32 + 0xc080000000000000#64 = 0x4000000000000000#64 then -1#64
  else 0

/-- `e ^ 127 = 127 - e` and `e ^ 64 = e - 64` for `64 ≤ e < 128`. -/
theorem toi128_xor127 : ∀ n : Fin 64, (64 + n.val) ^^^ 127 = 63 - n.val := by decide

theorem toi128_xor64 : ∀ n : Fin 64, (64 + n.val) ^^^ 64 = n.val := by decide

/-- `x << 40` keeps only the low 24 bits of `x`: those of its low half `a`. -/
theorem fixunssfti_shl40 (x : BitVec 64) :
    x <<< 40 = BitVec.ofNat 64 (x.toNat % 2 ^ 32) <<< 40 := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_shiftLeft, BitVec.toNat_shiftLeft, Nat.shiftLeft_eq, Nat.shiftLeft_eq,
    BitVec.toNat_ofNat, show (2 : Nat) ^ 64 = 2 ^ 24 * 2 ^ 40 by decide, Nat.mul_mod_mul_right,
    Nat.mul_mod_mul_right]
  omega

/-- The two-word path of `__fixunssfti`: for `2^64 ≤ a < ∞` (the low half `a`, as bit
patterns), the halves are those of `m · 2^(E - 190)` (`m = (2^23 + f) · 2^40`), the value
`(2^23 + f) · 2^(E - 150)`. -/
theorem fixunssfti_two_word (x : BitVec 64) (h1 : 0x5f800000 ≤ x.toNat % 2 ^ 32)
    (h2 : x.toNat % 2 ^ 32 < 0x7f800000) :
    (x <<< 40 ||| 0x8000000000000000#64) >>>
        (((x <<< 32 + 0xc080000000000000#64) >>> 55 ^^^ 127#64).toNat % 64) ++
      x <<< 32 >>> 32 <<< 41 <<< (((x <<< 32 + 0xc080000000000000#64) >>> 55 ^^^ 64#64).toNat % 64) =
      BitVec.ofNat 128 ((2 ^ 23 + x.toNat % 2 ^ 32 % 2 ^ 23) * 2 ^ (x.toNat % 2 ^ 32 / 2 ^ 23 - 150)) := by
  have hk := toNat_shl32 x
  rw [toNat_f32Arg] at hk
  generalize ha : x.toNat % 2 ^ 32 = a at hk h1 h2 ⊢
  have he : ((x <<< 32 + 0xc080000000000000#64) >>> 55).toNat = 64 + (a / 2 ^ 23 - 191) := by
    rw [BitVec.toNat_ushiftRight, BitVec.toNat_add, hk, Nat.shiftRight_eq_div_pow]
    simp only [BitVec.toNat_ofNat]
    omega
  have hk64 : a / 2 ^ 23 - 191 < 64 := by omega
  have hx1 := toi128_xor127 ⟨_, hk64⟩
  have hx2 := toi128_xor64 ⟨_, hk64⟩
  simp only at hx1 hx2
  have hs1 : (((x <<< 32 + 0xc080000000000000#64) >>> 55 ^^^ 127#64).toNat % 64) =
      64 - (a / 2 ^ 23 - 190) := by
    rw [BitVec.toNat_xor, he, show (127#64).toNat = 127 from rfl, hx1]
    omega
  have hs2 : (((x <<< 32 + 0xc080000000000000#64) >>> 55 ^^^ 64#64).toNat % 64) =
      (a / 2 ^ 23 - 190) - 1 := by
    rw [BitVec.toNat_xor, he, show (64#64).toNat = 64 from rfl, hx2]
    omega
  have hm : (x <<< 40 ||| 0x8000000000000000#64).toNat = (2 ^ 23 + a % 2 ^ 23) * 2 ^ 40 := by
    rw [fixunssfti_shl40, ha, sig40]
  have hlo : x <<< 32 >>> 32 <<< 41 = (x <<< 40 ||| 0x8000000000000000#64) <<< 1 := by
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_shiftLeft, BitVec.toNat_shiftLeft, hm, BitVec.toNat_ushiftRight, hk,
      Nat.shiftRight_eq_div_pow, Nat.shiftLeft_eq, Nat.shiftLeft_eq,
      Nat.mul_div_cancel _ (Nat.two_pow_pos _)]
    have : a < 2 ^ 32 := by omega
    rw [show (2 : Nat) ^ 64 = 2 ^ 23 * 2 ^ 41 by decide, Nat.mul_mod_mul_right,
      show (2 ^ 23 + a % 2 ^ 23) * 2 ^ 40 * 2 ^ 1 = (2 ^ 23 + a % 2 ^ 23) * 2 ^ 41 by
        rw [Nat.mul_assoc, ← Nat.pow_add], Nat.mul_mod_mul_right]
    omega
  rw [hs1, hs2, hlo, toi128_shl_zext _ _ (by omega) (by omega)]
  have hv : (2 ^ 23 + a % 2 ^ 23) * 2 ^ 40 * 2 ^ (a / 2 ^ 23 - 190) =
      (2 ^ 23 + a % 2 ^ 23) * 2 ^ (a / 2 ^ 23 - 150) := by
    rw [Nat.mul_assoc, ← Nat.pow_add, show 40 + (a / 2 ^ 23 - 190) = a / 2 ^ 23 - 150 by omega]
  have hb : (2 ^ 23 + a % 2 ^ 23) * 2 ^ (a / 2 ^ 23 - 150) < 2 ^ 128 :=
    calc (2 ^ 23 + a % 2 ^ 23) * 2 ^ (a / 2 ^ 23 - 150) < 2 ^ 24 * 2 ^ 104 :=
          Nat.mul_lt_mul_of_lt_of_le (by omega)
            (Nat.pow_le_pow_right (by decide) (by omega)) (Nat.two_pow_pos _)
      _ = 2 ^ 128 := by decide
  apply BitVec.eq_of_toNat_eq
  rw [toi128_zext_shl_toNat _ _ (by rw [hm, hv]; exact hb), hm, hv, BitVec.toNat_ofNat,
    Nat.mod_eq_of_lt hb]

/-- The transcription is the model: `hi ++ lo = toNat128Sat` of the low half. -/
theorem fixunssfti_eq (x : BitVec 64) :
    fixunssftiHi x ++ fixunssftiLo x = Binary32.toNat128Sat (f32Arg x) := by
  have hk := toNat_shl32 x
  have ha := toNat_f32Arg x
  have htw := fixunssfti_two_word x
  have h40 := fixunssfti_shl40 x
  rw [← ha] at htw h40
  generalize hy : f32Arg x = y at *
  have hy32 := y.isLt
  generalize hA : y.toNat = a at *
  have hd : (x <<< 32 + 0xc080000000000000#64).toNat =
      (a * 2 ^ 32 + 0xc080000000000000) % 2 ^ 64 := by
    rw [BitVec.toNat_add, hk]; rfl
  have hsign : Binary32.sign y = decide (2 ^ 31 ≤ a) := by simp [Binary32.sign, hA]
  have hq : (x <<< 32 + 0xc080000000000000#64 = 0x4000000000000000#64) =
      ((a * 2 ^ 32 + 0xc080000000000000) % 2 ^ 64 = 0x4000000000000000) := by
    rw [BitVec.toNat_eq, hd]; rfl
  unfold fixunssftiHi fixunssftiLo Binary32.toNat128Sat
  simp only [BitVec.lt_def, hq, hd, BitVec.toNat_ofNat]
  by_cases h1 : a < 0x3f800000
  · -- below 1.0 (positive): 0
    simp (disch := omega) only [toi128_ite_neg]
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
  · -- `[1, 2^64)`: one word
    simp (disch := omega) only [toi128_ite_pos]
    rw [decodeSf_normal y (by omega) (by omega), hsign, decide_eq_false (by omega)]
    simp only [Bool.false_eq_true, ite_false]
    rw [ite_eq_right (Nat.not_le.2 (Nat.lt_trans (truncNat_lt _ _ (by omega) (by omega))
      (by decide))), toi128_zero_append]
    have hd' : x <<< 32 + 0xc080000000000000#64 =
        BitVec.ofNat 64 ((a - 0x3f800000) * 2 ^ 32) := by
      apply BitVec.eq_of_toNat_eq
      rw [hd, BitVec.toNat_ofNat]
      omega
    rw [h40, hd', fix32_conv a (by omega) h2, hA, Nat.mod_eq_of_lt (show a < 2 ^ 31 by omega)]
  by_cases h3 : a < 0x7f800000
  · -- `[2^64, ∞)`: two words
    simp (disch := omega) only [toi128_ite_pos, toi128_ite_neg]
    rw [decodeSf_normal y (by omega) (by omega), hsign, decide_eq_false (by omega)]
    simp only [Bool.false_eq_true, ite_false]
    rw [htw (by omega) (by omega), hA, Nat.mod_eq_of_lt (show a < 2 ^ 31 by omega)]
    unfold Binary32.truncNat
    simp (disch := omega) only [toi128_ite_pos]
    rw [show ((a / 2 ^ 23 : Nat) - 150 : Int).toNat = a / 2 ^ 23 - 150 by omega]
    have hb : (2 ^ 23 + a % 2 ^ 23) * 2 ^ (a / 2 ^ 23 - 150) < 2 ^ 128 :=
      calc (2 ^ 23 + a % 2 ^ 23) * 2 ^ (a / 2 ^ 23 - 150) < 2 ^ 24 * 2 ^ 104 :=
            Nat.mul_lt_mul_of_lt_of_le (by omega)
              (Nat.pow_le_pow_right (by decide) (by omega)) (Nat.two_pow_pos _)
        _ = 2 ^ 128 := by decide
    rw [ite_eq_right (Nat.not_le.2 hb)]
  by_cases h4 : a = 0x7f800000
  · -- `+∞`: `u128::MAX`
    simp (disch := omega) only [toi128_ite_pos, toi128_ite_neg]
    rw [decodeSf_inf y (by omega), hsign, decide_eq_false (by omega), toi128_allOnes]
    rfl
  · -- NaN and the negatives: 0
    simp (disch := omega) only [toi128_ite_neg]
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
