import Ieee754.Binary64

/-!
# `__fixunsdfdi`: the transcription meets the model

`fixImpl` transcribes the bytecode of `__fixunsdfdi` (`Builtins/Float/Fixunsdfdi.lean`,
Rust `src/float/fixunsdfdi.rs`) in `BitVec 64`: three unsigned comparisons of the bit
pattern `x` against `1.0` (`0x3ff0…`), `2^64` (`0x43f0…`) and `+∞ + 1` (`0x7ff0…01`),
and on `[1.0, 2^64)` the shift `((x <<< 11) ||| 2^63) >>> (0x43e - (x >>> 52))`
(the shift amount taken mod 64, as `rsh64_reg` does). `fixImpl_eq` proves it equal to
the reference model's `Ieee754.Binary64.toNat64Sat` on all `2^64` inputs.

The proof works in `Nat` on `x.toNat`, its biased exponent `E = x / 2^52` and its
fraction `f = x mod 2^52` (`omega` with literal divisors), one case per range:

* `x < 0x3ff0…`: `+0`, a positive subnormal (`f / 2^1074 = 0`), or a normal below 1
  (`E ≤ 1022`, so `(2^52 + f) / 2^(1075 - E) = 0`): result 0.
* `0x3ff0… ≤ x < 0x43f0…`: `E ∈ [1023, 1086]`; `conv_toNat` turns the shift into
  `m · 2^11 / 2^(1086 - E)` (`or_two_pow63`: setting bit 63 of the shifted word adds
  the hidden bit), which is `m / 2^(1075 - E)` or `m · 2^(E - 1075)`, below `2^64`.
* `0x43f0… ≤ x ≤ 0x7ff0…`: `+∞`, or a normal with `E ≥ 1087`, so `≥ 2^64`: `u64::MAX`.
* `x > 0x7ff0…`: a positive NaN, or the sign bit is set (negative or NaN): 0.

Kernel-checked only (`propext`, `Quot.sound`): no `bv_decide`, no `native_decide`.
-/

namespace Builtins.Float

open Ieee754.Binary64

/-- The bytecode of `__fixunsdfdi`, transcribed: each `if` is one of its unsigned
comparisons (`if r2 > r1`), in order. -/
def fixImpl (x : BitVec 64) : BitVec 64 :=
  if x < 0x3ff0000000000000#64 then 0
  else if x < 0x43f0000000000000#64 then
    ((x <<< 11) ||| 0x8000000000000000#64) >>> ((0x43e#64 - (x >>> 52)).toNat % 64)
  else if x < 0x7ff0000000000001#64 then -1
  else 0

/-- Setting bit 63 of a 64-bit number: `a ||| 2^63 = a % 2^63 + 2^63`. -/
theorem or_two_pow63 (a : Nat) (ha : a < 2 ^ 64) : a ||| 2 ^ 63 = a % 2 ^ 63 + 2 ^ 63 := by
  have hr : a % 2 ^ 63 < 2 ^ 63 := Nat.mod_lt _ (by decide)
  have hdm := Nat.div_add_mod a (2 ^ 63)
  have hq : a / 2 ^ 63 < 2 := by omega
  rcases (by omega : a / 2 ^ 63 = 0 ∨ a / 2 ^ 63 = 1) with h | h
  · rw [h] at hdm
    have : a = a % 2 ^ 63 := by omega
    rw [this, Nat.mod_mod, Nat.or_two_pow_eq_add_of_lt hr]
  · rw [h] at hdm
    have : a = 2 ^ 63 + a % 2 ^ 63 := by omega
    generalize hb : a % 2 ^ 63 = b at hr this
    subst this
    have h' := Nat.two_pow_add_eq_or_of_lt hr 1
    rw [Nat.mul_one] at h'
    rw [h', Nat.or_comm (2 ^ 63) b, Nat.or_assoc, Nat.or_self, Nat.or_two_pow_eq_add_of_lt hr]

/-- The value `toNat64Sat` truncates for a normal number `m · 2^(E - 1075)` with
`E < 1075` (a negative exponent): `m / 2^(1075 - E)`. -/
theorem trunc_neg (m E : Nat) (hE : E < 1075) :
    (if (0 : Int) ≤ (E : Int) - 1075 then m * 2 ^ ((E : Int) - 1075).toNat
      else m / 2 ^ (-((E : Int) - 1075)).toNat) = m / 2 ^ (1075 - E) := by
  rw [ite_eq_right (by omega), show (-((E : Int) - 1075)).toNat = 1075 - E by omega]

/-- The same value for `E ≥ 1075` (a nonnegative exponent): `m · 2^(E - 1075)`. -/
theorem trunc_pos (m E : Nat) (hE : 1075 ≤ E) :
    (if (0 : Int) ≤ (E : Int) - 1075 then m * 2 ^ ((E : Int) - 1075).toNat
      else m / 2 ^ (-((E : Int) - 1075)).toNat) = m * 2 ^ (E - 1075) := by
  rw [ite_eq_left (by omega), show ((E : Int) - 1075).toNat = E - 1075 by omega]

/-- The conversion path of the bytecode as a `Nat`: for `1.0 ≤ x < 2^64` (as bit
patterns), `((x <<< 11) ||| 2^63) >>> ((0x43e - (x >>> 52)) mod 64)` is
`m · 2^11 / 2^(1086 - E)`, with `E = x / 2^52` (the sign bit is clear) and
`m = 2^52 + (x mod 2^52)`. The shift amount `1086 - E` is in `[0, 63]`. -/
theorem conv_toNat (x : BitVec 64) (h1 : 4607182418800017408 ≤ x.toNat)
    (h2 : x.toNat < 4895412794951729152) :
    (((x <<< 11) ||| 9223372036854775808#64) >>> ((1086#64 - x >>> 52).toNat % 64)).toNat =
      (2 ^ 52 + x.toNat % 2 ^ 52) * 2 ^ 11 / 2 ^ (1086 - x.toNat / 2 ^ 52) := by
  have hn := x.isLt
  have hdm := Nat.div_add_mod x.toNat (2 ^ 52)
  have hf : x.toNat % 2 ^ 52 < 2 ^ 52 := Nat.mod_lt _ (by decide)
  have hk : (1086#64 - x >>> 52).toNat % 64 = 1086 - x.toNat / 2 ^ 52 := by
    rw [BitVec.toNat_sub, BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow]
    simp only [BitVec.toNat_ofNat]
    omega
  have hsh : (x.toNat * 2 ^ 11 % 2 ^ 64) % 2 ^ 63 = x.toNat % 2 ^ 52 * 2 ^ 11 := by
    rw [Nat.mod_mod_of_dvd _ (by decide : 2 ^ 63 ∣ 2 ^ 64),
      show (2 : Nat) ^ 63 = 2 ^ 52 * 2 ^ 11 by decide, Nat.mul_mod_mul_right]
  rw [BitVec.toNat_ushiftRight, hk, BitVec.toNat_or, BitVec.toNat_shiftLeft,
    Nat.shiftLeft_eq, BitVec.toNat_ofNat, Nat.shiftRight_eq_div_pow,
    show 9223372036854775808 % 2 ^ 64 = 2 ^ 63 by decide,
    or_two_pow63 _ (Nat.mod_lt _ (by decide)), hsh, Nat.add_mul, show (2 : Nat) ^ 52 * 2 ^ 11 = 2 ^ 63 by decide, Nat.add_comm]

-- `2^1074` (the subnormal scale) appears in a goal; let it evaluate.
set_option exponentiation.threshold 1100 in
/-- The transcription is the model: `fixImpl x = toNat64Sat x` for every bit pattern. -/
theorem fixImpl_eq (x : BitVec 64) : fixImpl x = toNat64Sat x := by
  have hn := x.isLt
  have hf : x.toNat % 2 ^ 52 < 2 ^ 52 := Nat.mod_lt _ (by decide)
  have hdm := Nat.div_add_mod x.toNat (2 ^ 52)
  unfold fixImpl toNat64Sat decode
  simp only [sign, biasedExp, fraction, BitVec.lt_def, BitVec.toNat_ofNat]
  by_cases h1 : x.toNat < 4607182418800017408
  · -- below 1.0 (and positive): 0
    have hs : ¬ 2 ^ 63 ≤ x.toNat := by omega
    have hE : x.toNat / 2 ^ 52 % 2 ^ 11 = x.toNat / 2 ^ 52 := Nat.mod_eq_of_lt (by omega)
    have hE' : x.toNat / 2 ^ 52 ≠ 2047 := by omega
    simp only [hs, decide_false, hE, hE', ite_eq_left (show x.toNat < 4607182418800017408 % 2 ^ 64 from h1), ite_false]
    by_cases hz : x.toNat / 2 ^ 52 = 0
    · by_cases hf0 : x.toNat % 2 ^ 52 = 0
      · simp [hz, hf0]
      · have : x.toNat % 2 ^ 52 / 2 ^ 1074 = 0 := Nat.div_eq_of_lt (Nat.lt_of_lt_of_le hf (Nat.pow_le_pow_right (by decide) (by decide)))
        simp [hz, hf0, this]
    · have hlt : x.toNat / 2 ^ 52 < 1075 := by omega
      have hq : (2 ^ 52 + x.toNat % 2 ^ 52) / 2 ^ (1075 - x.toNat / 2 ^ 52) = 0 :=
        Nat.div_eq_of_lt (Nat.lt_of_lt_of_le (by omega : 2 ^ 52 + x.toNat % 2 ^ 52 < 2 ^ 53)
          (Nat.pow_le_pow_right (by decide) (by omega)))
      simp only [hz, ite_false, Bool.false_eq_true, trunc_neg _ _ hlt, hq]
      decide
  have h1' : ¬ x.toNat < 4607182418800017408 % 2 ^ 64 := h1
  simp only [h1', ite_false]
  by_cases h2 : x.toNat < 4895412794951729152
  · -- the integer range `[1, 2^64)`: the shift
    have hs : ¬ 2 ^ 63 ≤ x.toNat := by omega
    have hE : x.toNat / 2 ^ 52 % 2 ^ 11 = x.toNat / 2 ^ 52 := Nat.mod_eq_of_lt (by omega)
    have hE' : x.toNat / 2 ^ 52 ≠ 2047 := by omega
    have hE0 : x.toNat / 2 ^ 52 ≠ 0 := by omega
    have h2' : x.toNat < 4895412794951729152 % 2 ^ 64 := h2
    simp only [hs, decide_false, hE, hE', hE0, h2', ite_true, ite_false, Bool.false_eq_true]
    have hc := conv_toNat x (by omega) h2
    generalize hEd : x.toNat / 2 ^ 52 = E at *
    generalize hfd : x.toNat % 2 ^ 52 = f at *
    have hm : 2 ^ 52 + f < 2 ^ 53 := by omega
    by_cases hlt : E < 1075
    · rw [trunc_neg _ _ hlt]
      have hq : (2 ^ 52 + f) * 2 ^ 11 / 2 ^ (1086 - E) = (2 ^ 52 + f) / 2 ^ (1075 - E) := by
        rw [show 1086 - E = (1075 - E) + 11 by omega, Nat.pow_add, Nat.mul_comm (2 ^ (1075 - E)),
          ← Nat.div_div_eq_div_mul, Nat.mul_div_cancel _ (by decide)]
      have hb : (2 ^ 52 + f) / 2 ^ (1075 - E) < 2 ^ 64 :=
        Nat.lt_of_le_of_lt (Nat.div_le_self _ _) (by omega)
      rw [ite_eq_right (Nat.not_le.mpr hb)]
      apply BitVec.eq_of_toNat_eq
      rw [hc, hq, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hb]
    · rw [trunc_pos _ _ (by omega)]
      have hq : (2 ^ 52 + f) * 2 ^ 11 / 2 ^ (1086 - E) = (2 ^ 52 + f) * 2 ^ (E - 1075) := by
        rw [show 11 = (E - 1075) + (1086 - E) by omega, Nat.pow_add, ← Nat.mul_assoc,
          Nat.mul_div_cancel _ (Nat.two_pow_pos _)]
      have hb : (2 ^ 52 + f) * 2 ^ (E - 1075) < 2 ^ 64 := by
        have : 2 ^ (E - 1075) ≤ 2 ^ 11 := Nat.pow_le_pow_right (by decide) (by omega)
        calc (2 ^ 52 + f) * 2 ^ (E - 1075) < 2 ^ 53 * 2 ^ 11 :=
              Nat.mul_lt_mul_of_lt_of_le hm this (Nat.two_pow_pos _)
          _ = 2 ^ 64 := by decide
      rw [ite_eq_right (Nat.not_le.mpr hb)]
      apply BitVec.eq_of_toNat_eq
      rw [hc, hq, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hb]
  have h2' : ¬ x.toNat < 4895412794951729152 % 2 ^ 64 := h2
  simp only [h2', ite_false]
  by_cases h3 : x.toNat < 9218868437227405313
  · -- `[2^64, +∞]`: `u64::MAX`
    have hs : ¬ 2 ^ 63 ≤ x.toNat := by omega
    have hE : x.toNat / 2 ^ 52 % 2 ^ 11 = x.toNat / 2 ^ 52 := Nat.mod_eq_of_lt (by omega)
    have hE0 : x.toNat / 2 ^ 52 ≠ 0 := by omega
    have h3' : x.toNat < 9218868437227405313 % 2 ^ 64 := h3
    simp only [hs, decide_false, hE, hE0, h3', ite_true, ite_false]
    by_cases hI : x.toNat / 2 ^ 52 = 2047
    · have hf0 : x.toNat % 2 ^ 52 = 0 := by omega
      simp only [hI, hf0, ite_true]
      decide
    · have hge : 1087 ≤ x.toNat / 2 ^ 52 := by omega
      generalize hEd : x.toNat / 2 ^ 52 = E at *
      have hb : 2 ^ 64 ≤ (2 ^ 52 + x.toNat % 2 ^ 52) * 2 ^ (E - 1075) :=
        calc 2 ^ 64 = 2 ^ 52 * 2 ^ 12 := by decide
          _ ≤ (2 ^ 52 + x.toNat % 2 ^ 52) * 2 ^ (E - 1075) :=
            Nat.mul_le_mul (by omega) (Nat.pow_le_pow_right (by decide) (by omega))
      simp only [hI, ite_false, trunc_pos _ _ (by omega : 1075 ≤ E), hb, ite_true]
      decide
  · -- NaN and negatives: 0
    have h3' : ¬ x.toNat < 9218868437227405313 % 2 ^ 64 := h3
    simp only [h3', ite_false]
    by_cases hs : 2 ^ 63 ≤ x.toNat
    · simp only [hs, decide_true]
      by_cases hA : x.toNat / 2 ^ 52 % 2 ^ 11 = 2047 <;>
        by_cases hB : x.toNat % 2 ^ 52 = 0 <;>
        by_cases hC : x.toNat / 2 ^ 52 % 2 ^ 11 = 0 <;>
        simp only [hA, hB, hC, ite_true, ite_false, show (0 : Nat) ≠ 2047 by decide]
    · have hE : x.toNat / 2 ^ 52 % 2 ^ 11 = 2047 := by omega
      have hf0 : x.toNat % 2 ^ 52 ≠ 0 := by omega
      simp [hE, hf0]
end Builtins.Float
