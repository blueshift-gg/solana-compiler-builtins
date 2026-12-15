import Ieee754.Binary64.Int128Conv
import Builtins.Float.ToI128Math

/-!
# `__fixunsdfti`: the transcription meets the model

`fixunsdftiLo`/`fixunsdftiHi` transcribe the two result halves of `__fixunsdfti`'s bytecode
(`Builtins/Float/Fixunsdfti.lean`, Rust `src/float/fixunsdfti.rs`) in `BitVec 64`: unsigned
comparisons of the bit pattern `x` against `2^64`, `1.0`, `2^128` and `+∞ + 1`; on
`[1.0, 2^64)` `__fixunsdfdi`'s shift (`conv_toNat`), on `[2^64, 2^128)` the halves of
`m · 2^(E - 1086)` (`fixunsdfti_two_word`, through `toi128_shl_zext`). `fixunsdfti_eq`
proves `hi ++ lo = toNat128Sat x` on all `2^64` inputs, by `Nat` reasoning on the exponent
`E = x / 2^52` and the fraction `f = x mod 2^52`, one case per range.
-/

namespace Builtins.Float

open Ieee754.Binary64

/-- The low half (`r0`) of `__fixunsdfti`'s bytecode, transcribed. -/
def fixunsdftiLo (x : BitVec 64) : BitVec 64 :=
  if x < 0x43f0000000000000#64 then
    if x < 0x3ff0000000000000#64 then 0
    else ((x <<< 11) ||| 0x8000000000000000#64) >>> ((1086#64 - x >>> 52).toNat % 64)
  else if x < 0x47f0000000000000#64 then
    x <<< 12 <<< ((x >>> 52 + 0xfffffffffffffbc1#64).toNat % 64)
  else if x < 0x7ff0000000000001#64 then -1#64
  else 0

/-- The high half (`r2`) of `__fixunsdfti`'s bytecode, transcribed. -/
def fixunsdftiHi (x : BitVec 64) : BitVec 64 :=
  if x < 0x43f0000000000000#64 then 0
  else if x < 0x47f0000000000000#64 then
    ((x <<< 11) ||| 0x8000000000000000#64) >>>
      ((x >>> 52 + 0xfffffffffffffbc1#64 ^^^ 63#64).toNat % 64)
  else if x < 0x7ff0000000000001#64 then -1#64
  else 0

/-- The two-word path: for `2^64 ≤ x < 2^128` (as bit patterns), the halves are those of
`m · 2^(E - 1086)` (`m = (2^52 + f) · 2^11`), the value `(2^52 + f) · 2^(E - 1075)`. -/
theorem fixunsdfti_two_word (x : BitVec 64) (h1 : 0x43f0000000000000 ≤ x.toNat)
    (h2 : x.toNat < 0x47f0000000000000) :
    ((x <<< 11) ||| 0x8000000000000000#64) >>>
        ((x >>> 52 + 0xfffffffffffffbc1#64 ^^^ 63#64).toNat % 64) ++
      x <<< 12 <<< ((x >>> 52 + 0xfffffffffffffbc1#64).toNat % 64) =
      BitVec.ofNat 128 ((2 ^ 52 + x.toNat % 2 ^ 52) * 2 ^ (x.toNat / 2 ^ 52 - 1075)) := by
  have hn := x.isLt
  have hf : x.toNat % 2 ^ 52 < 2 ^ 52 := Nat.mod_lt _ (by decide)
  have hk : (x >>> 52 + 0xfffffffffffffbc1#64).toNat = x.toNat / 2 ^ 52 - 1087 := by
    rw [BitVec.toNat_add, BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow]
    simp only [BitVec.toNat_ofNat]
    omega
  have hk64 : x.toNat / 2 ^ 52 - 1087 < 64 := by omega
  have hx := toi128_xor63 ⟨_, hk64⟩
  simp only at hx
  have hk' : (x >>> 52 + 0xfffffffffffffbc1#64 ^^^ 63#64).toNat % 64 =
      64 - (x.toNat / 2 ^ 52 - 1086) := by
    rw [BitVec.toNat_xor, hk, show (63#64).toNat = 63 from rfl, hx]
    omega
  rw [hk', hk, Nat.mod_eq_of_lt hk64, toi128_m64_shl1,
    show x.toNat / 2 ^ 52 - 1087 = (x.toNat / 2 ^ 52 - 1086) - 1 by omega,
    toi128_shl_zext _ _ (by omega) (by omega)]
  have hv : (2 ^ 52 + x.toNat % 2 ^ 52) * 2 ^ 11 * 2 ^ (x.toNat / 2 ^ 52 - 1086) =
      (2 ^ 52 + x.toNat % 2 ^ 52) * 2 ^ (x.toNat / 2 ^ 52 - 1075) := by
    rw [Nat.mul_assoc, ← Nat.pow_add, show 11 + (x.toNat / 2 ^ 52 - 1086) =
      x.toNat / 2 ^ 52 - 1075 by omega]
  have hb : (2 ^ 52 + x.toNat % 2 ^ 52) * 2 ^ (x.toNat / 2 ^ 52 - 1075) < 2 ^ 128 :=
    calc (2 ^ 52 + x.toNat % 2 ^ 52) * 2 ^ (x.toNat / 2 ^ 52 - 1075) < 2 ^ 53 * 2 ^ 75 :=
          Nat.mul_lt_mul_of_lt_of_le (by omega)
            (Nat.pow_le_pow_right (by decide) (by omega)) (Nat.two_pow_pos _)
      _ = 2 ^ 128 := by decide
  apply BitVec.eq_of_toNat_eq
  rw [toi128_zext_shl_toNat _ _ (by rw [toi128_m64_toNat, hv]; exact hb), toi128_m64_toNat, hv,
    BitVec.toNat_ofNat, Nat.mod_eq_of_lt hb]

-- `2^1074` (the subnormal scale) appears in a goal; let it evaluate.
set_option exponentiation.threshold 1100 in
/-- The transcription is the model: `hi ++ lo = toNat128Sat x` for every bit pattern. -/
theorem fixunsdfti_eq (x : BitVec 64) : fixunsdftiHi x ++ fixunsdftiLo x = toNat128Sat x := by
  have hn := x.isLt
  have hf : x.toNat % 2 ^ 52 < 2 ^ 52 := Nat.mod_lt _ (by decide)
  have hdm := Nat.div_add_mod x.toNat (2 ^ 52)
  unfold fixunsdftiHi fixunsdftiLo toNat128Sat decode truncNat
  simp only [sign, biasedExp, fraction, BitVec.lt_def, BitVec.toNat_ofNat]
  by_cases h2 : x.toNat < 4895412794951729152
  · have hs : ¬ 2 ^ 63 ≤ x.toNat := by omega
    have hE : x.toNat / 2 ^ 52 % 2 ^ 11 = x.toNat / 2 ^ 52 := Nat.mod_eq_of_lt (by omega)
    have hE' : x.toNat / 2 ^ 52 ≠ 2047 := by omega
    have h2' : x.toNat < 4895412794951729152 % 2 ^ 64 := h2
    simp only [h2', ite_true, hs, decide_false, hE, hE', ite_false]
    by_cases h1 : x.toNat < 4607182418800017408
    · -- below 1.0 (and positive): 0
      have h1' : x.toNat < 4607182418800017408 % 2 ^ 64 := h1
      simp only [h1', ite_true]
      by_cases hz : x.toNat / 2 ^ 52 = 0
      · by_cases hf0 : x.toNat % 2 ^ 52 = 0
        · simp [hz, hf0]
        · have : x.toNat % 2 ^ 52 / 2 ^ 1074 = 0 := Nat.div_eq_of_lt
            (Nat.lt_of_lt_of_le hf (Nat.pow_le_pow_right (by decide) (by decide)))
          simp [hz, hf0, this]
      · have hlt : x.toNat / 2 ^ 52 < 1075 := by omega
        have hq : (2 ^ 52 + x.toNat % 2 ^ 52) / 2 ^ (1075 - x.toNat / 2 ^ 52) = 0 :=
          Nat.div_eq_of_lt (Nat.lt_of_lt_of_le (by omega : 2 ^ 52 + x.toNat % 2 ^ 52 < 2 ^ 53)
            (Nat.pow_le_pow_right (by decide) (by omega)))
        simp only [hz, ite_false, trunc_neg _ _ hlt, hq]
        decide
    · -- `[1, 2^64)`: one word
      have h1' : ¬ x.toNat < 4607182418800017408 % 2 ^ 64 := h1
      have hE0 : x.toNat / 2 ^ 52 ≠ 0 := by omega
      simp only [h1', hE0, ite_false]
      have hc := conv_toNat x (by omega) h2
      rw [toi128_zero_append, hc]
      simp only [Bool.false_eq_true, ite_false]
      generalize hEd : x.toNat / 2 ^ 52 = E at *
      generalize hfd : x.toNat % 2 ^ 52 = f at *
      have hm : 2 ^ 52 + f < 2 ^ 53 := by omega
      by_cases hlt : E < 1075
      · rw [trunc_neg _ _ hlt]
        have hq : (2 ^ 52 + f) * 2 ^ 11 / 2 ^ (1086 - E) = (2 ^ 52 + f) / 2 ^ (1075 - E) := by
          rw [show 1086 - E = (1075 - E) + 11 by omega, Nat.pow_add, Nat.mul_comm (2 ^ (1075 - E)),
            ← Nat.div_div_eq_div_mul, Nat.mul_div_cancel _ (by decide)]
        have hb : (2 ^ 52 + f) / 2 ^ (1075 - E) < 2 ^ 128 :=
          Nat.lt_of_le_of_lt (Nat.div_le_self _ _) (by omega)
        rw [ite_eq_right (Nat.not_le.mpr hb), hq]
      · rw [trunc_pos _ _ (by omega)]
        have hq : (2 ^ 52 + f) * 2 ^ 11 / 2 ^ (1086 - E) = (2 ^ 52 + f) * 2 ^ (E - 1075) := by
          rw [show 11 = (E - 1075) + (1086 - E) by omega, Nat.pow_add, ← Nat.mul_assoc,
            Nat.mul_div_cancel _ (Nat.two_pow_pos _)]
        have hb : (2 ^ 52 + f) * 2 ^ (E - 1075) < 2 ^ 128 := by
          have : 2 ^ (E - 1075) ≤ 2 ^ 11 := Nat.pow_le_pow_right (by decide) (by omega)
          calc (2 ^ 52 + f) * 2 ^ (E - 1075) < 2 ^ 53 * 2 ^ 11 :=
                Nat.mul_lt_mul_of_lt_of_le hm this (Nat.two_pow_pos _)
            _ ≤ 2 ^ 128 := by decide
        rw [ite_eq_right (Nat.not_le.mpr hb), hq]
  have h2' : ¬ x.toNat < 4895412794951729152 % 2 ^ 64 := h2
  simp only [h2', ite_false]
  by_cases h3 : x.toNat < 5183643171103440896
  · -- `[2^64, 2^128)`: two words
    have hs : ¬ 2 ^ 63 ≤ x.toNat := by omega
    have hE : x.toNat / 2 ^ 52 % 2 ^ 11 = x.toNat / 2 ^ 52 := Nat.mod_eq_of_lt (by omega)
    have hE' : x.toNat / 2 ^ 52 ≠ 2047 := by omega
    have hE0 : x.toNat / 2 ^ 52 ≠ 0 := by omega
    have h3' : x.toNat < 5183643171103440896 % 2 ^ 64 := h3
    simp only [h3', ite_true, hs, decide_false, hE, hE', hE0, ite_false, Bool.false_eq_true]
    rw [fixunsdfti_two_word x (by omega) h3, trunc_pos _ _ (by omega)]
    have hb : (2 ^ 52 + x.toNat % 2 ^ 52) * 2 ^ (x.toNat / 2 ^ 52 - 1075) < 2 ^ 128 :=
      calc (2 ^ 52 + x.toNat % 2 ^ 52) * 2 ^ (x.toNat / 2 ^ 52 - 1075) < 2 ^ 53 * 2 ^ 75 :=
            Nat.mul_lt_mul_of_lt_of_le (by omega)
              (Nat.pow_le_pow_right (by decide) (by omega)) (Nat.two_pow_pos _)
        _ = 2 ^ 128 := by decide
    rw [ite_eq_right (Nat.not_le.mpr hb)]
  have h3' : ¬ x.toNat < 5183643171103440896 % 2 ^ 64 := h3
  simp only [h3', ite_false]
  by_cases h4 : x.toNat < 9218868437227405313
  · -- `[2^128, +∞]`: `u128::MAX`
    have hs : ¬ 2 ^ 63 ≤ x.toNat := by omega
    have hE : x.toNat / 2 ^ 52 % 2 ^ 11 = x.toNat / 2 ^ 52 := Nat.mod_eq_of_lt (by omega)
    have hE0 : x.toNat / 2 ^ 52 ≠ 0 := by omega
    have h4' : x.toNat < 9218868437227405313 % 2 ^ 64 := h4
    simp only [h4', ite_true, hs, decide_false, hE, hE0, ite_false, toi128_allOnes]
    by_cases hI : x.toNat / 2 ^ 52 = 2047
    · have hf0 : x.toNat % 2 ^ 52 = 0 := by omega
      simp only [hI, hf0, ite_true]
      decide
    · have hge : 1151 ≤ x.toNat / 2 ^ 52 := by omega
      generalize hEd : x.toNat / 2 ^ 52 = E at *
      have hb : 2 ^ 128 ≤ (2 ^ 52 + x.toNat % 2 ^ 52) * 2 ^ (E - 1075) :=
        calc 2 ^ 128 = 2 ^ 52 * 2 ^ 76 := by decide
          _ ≤ (2 ^ 52 + x.toNat % 2 ^ 52) * 2 ^ (E - 1075) :=
            Nat.mul_le_mul (by omega) (Nat.pow_le_pow_right (by decide) (by omega))
      simp only [hI, ite_false, Bool.false_eq_true, trunc_pos _ _ (by omega : 1075 ≤ E), hb,
        ite_true]
  · -- NaN and negatives: 0
    have h4' : ¬ x.toNat < 9218868437227405313 % 2 ^ 64 := h4
    simp only [h4', ite_false]
    by_cases hs : 2 ^ 63 ≤ x.toNat
    · simp only [hs, decide_true]
      by_cases hA : x.toNat / 2 ^ 52 % 2 ^ 11 = 2047 <;>
        by_cases hB : x.toNat % 2 ^ 52 = 0 <;>
        by_cases hC : x.toNat / 2 ^ 52 % 2 ^ 11 = 0 <;>
        simp only [hA, hB, hC, ite_true, ite_false, show (0 : Nat) ≠ 2047 by decide] <;> decide
    · have hE : x.toNat / 2 ^ 52 % 2 ^ 11 = 2047 := by omega
      have hf0 : x.toNat % 2 ^ 52 ≠ 0 := by omega
      simp [hE, hf0]

end Builtins.Float
