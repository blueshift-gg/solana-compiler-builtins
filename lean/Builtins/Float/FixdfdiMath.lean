import Builtins.Float.FixunsdfdiMath
import Ieee754.Binary64.IntConv

namespace Builtins.Float

open Ieee754.Binary64

/-- The bytecode of `__fixdfdi`, transcribed: `a = x << 1` (the sign shifted out) against
`1.0`, `2^63` and `+∞ + 1` (doubled), the conversion shift on `[1, 2^63)` with the
negation `(r ^ s) - s` by the sign mask `s = x s>> 63`, and the saturation
`(x >> 63) + i64::MAX`. -/
def fixdiImpl (x : BitVec 64) : BitVec 64 :=
  if x <<< 1 < 0x7fe0000000000000#64 then 0
  else if x <<< 1 < 0x87c0000000000000#64 then
    (((x <<< 11 ||| 0x8000000000000000#64) >>> ((0x43e#64 - (x <<< 1) >>> 53).toNat % 64)) ^^^
      x.sshiftRight 63) - x.sshiftRight 63
  else if x <<< 1 < 0xffe0000000000001#64 then x >>> 63 + 0x7fffffffffffffff#64
  else 0

end Builtins.Float

namespace Builtins.Float

open Ieee754.Binary64

/-! ## The model through `toNat64Sat` of `|x|` -/

/-- `|x|`'s bits: the sign cleared. -/
def absBits (x : BitVec 64) : BitVec 64 := x &&& 0x7fffffffffffffff#64

theorem absBits_toNat (x : BitVec 64) : (absBits x).toNat = x.toNat % 2 ^ 63 := by
  unfold absBits
  rw [show (0x7fffffffffffffff#64) = BitVec.ofNat 64 (2 ^ 63 - 1) from rfl,
    BitVec.toNat_and, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by decide), Nat.and_two_pow_sub_one_eq_mod]

/-- The finite case of `toInt64Sat_eq`, for the truncated magnitude `v`. -/
theorem sat_of_trunc (s : Bool) (v : Nat) :
    (if 2 ^ 63 ≤ v then (if s = true then int64Min else int64Max)
      else if s = true then -BitVec.ofNat 64 v else BitVec.ofNat 64 v) =
    (if 2 ^ 63 ≤ (if 2 ^ 64 ≤ v then BitVec.allOnes 64 else BitVec.ofNat 64 v).toNat then
        (if s = true then int64Min else int64Max)
      else if s = true then -(if 2 ^ 64 ≤ v then BitVec.allOnes 64 else BitVec.ofNat 64 v)
      else (if 2 ^ 64 ≤ v then BitVec.allOnes 64 else BitVec.ofNat 64 v)) := by
  by_cases hv : 2 ^ 64 ≤ v
  · simp [hv, show 2 ^ 63 ≤ v by omega]
  · have hv' : (BitVec.ofNat 64 v).toNat = v := by
      rw [BitVec.toNat_ofNat]; exact Nat.mod_eq_of_lt (by omega)
    simp only [hv, ite_false, hv']

/-- Rust's `as i64` is `as u64` of `|x|`, saturated at `2^63` and signed. -/
theorem toInt64Sat_eq (x : BitVec 64) :
    toInt64Sat x =
      if 2 ^ 63 ≤ (toNat64Sat (absBits x)).toNat then (if sign x then int64Min else int64Max)
      else if sign x then -toNat64Sat (absBits x) else toNat64Sat (absBits x) := by
  have hp := absBits_toNat x
  have hx := x.isLt
  have hs : sign (absBits x) = false := by
    unfold sign; rw [hp]; simp only [decide_eq_false_iff_not]; omega
  have hE : biasedExp (absBits x) = biasedExp x := by
    unfold biasedExp; rw [hp]; omega
  have hf : fraction (absBits x) = fraction x := by
    unfold fraction; rw [hp]; omega
  unfold toInt64Sat toNat64Sat decode
  rw [hs, hE, hf]
  generalize sign x = s
  generalize biasedExp x = E
  generalize fraction x = f
  by_cases h1 : E = 2047
  · by_cases h2 : f = 0
    · cases s <;> simp [h1, h2, int64Min, int64Max]
    · cases s <;> simp [h1, h2]
  · by_cases h3 : E = 0
    · by_cases h2 : f = 0
      · cases s <;> simp [h1, h2, h3]
      · simp only [h1, h3, h2, ite_false, Bool.false_eq_true]
        exact sat_of_trunc s _
    · simp only [h1, h3, ite_false, Bool.false_eq_true]
      exact sat_of_trunc s _

/-! ## The bytecode through `fixImpl` of `|x|` -/

theorem sshiftRight63 (x : BitVec 64) :
    x.sshiftRight 63 = if 2 ^ 63 ≤ x.toNat then BitVec.allOnes 64 else 0#64 := by
  have hm := BitVec.msb_eq_decide x
  simp only [Nat.reduceSub] at hm
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  rw [BitVec.getLsbD_sshiftRight]
  have hb : (if 63 + i < 64 then x.getLsbD (63 + i) else x.msb) = x.msb := by
    by_cases h0 : i = 0
    · subst h0; simp [BitVec.msb_eq_getLsbD_last]
    · simp [show ¬ 63 + i < 64 by omega]
  rw [hb, hm, show decide (64 ≤ i) = false from decide_eq_false (by omega), Bool.not_false,
    Bool.true_and]
  by_cases h : 2 ^ 63 ≤ x.toNat
  · rw [if_pos h, BitVec.getLsbD_allOnes]; simp [h, hi]
  · rw [if_neg h]; simp [h]

/-- The conversion shift of `fixImpl` (`conv_toNat`) on `|x|` in `[1, 2^63)`: below `2^63`. -/
theorem conv_lt (p : BitVec 64) (h1 : 4607182418800017408 ≤ p.toNat)
    (h2 : p.toNat < 4890909195324358656) :
    (((p <<< 11) ||| 9223372036854775808#64) >>> ((1086#64 - p >>> 52).toNat % 64)).toNat < 2 ^ 63 := by
  rw [conv_toNat p h1 (by omega)]
  have hf : p.toNat % 2 ^ 52 < 2 ^ 52 := Nat.mod_lt _ (by decide)
  have hE : p.toNat / 2 ^ 52 ≤ 1085 := by omega
  calc (2 ^ 52 + p.toNat % 2 ^ 52) * 2 ^ 11 / 2 ^ (1086 - p.toNat / 2 ^ 52)
      ≤ (2 ^ 52 + p.toNat % 2 ^ 52) * 2 ^ 11 / 2 ^ 1 :=
        Nat.div_le_div_left (Nat.pow_le_pow_right (by decide) (by omega)) (by decide)
    _ < 2 ^ 63 := by
      have : (2 ^ 52 + p.toNat % 2 ^ 52) * 2 ^ 11 < 2 ^ 64 := by omega
      simp only [Nat.pow_one]; omega

/-- On `[2^63, 2^64)` (`E = 1086`) the shift is `0`: the value is at least `2^63`. -/
theorem conv_ge (p : BitVec 64) (h1 : 4890909195324358656 ≤ p.toNat)
    (h2 : p.toNat < 4895412794951729152) :
    2 ^ 63 ≤ (((p <<< 11) ||| 9223372036854775808#64) >>> ((1086#64 - p >>> 52).toNat % 64)).toNat := by
  rw [conv_toNat p (by omega) h2, show 1086 - p.toNat / 2 ^ 52 = 0 by omega]
  omega

theorem fixdiImpl_eq_abs (x : BitVec 64) :
    fixdiImpl x =
      if 2 ^ 63 ≤ (fixImpl (absBits x)).toNat then (if sign x then int64Min else int64Max)
      else if sign x then -fixImpl (absBits x) else fixImpl (absBits x) := by
  have hp := absBits_toNat x
  have hx := x.isLt
  have h1 : (x <<< 1).toNat = 2 * (x.toNat % 2 ^ 63) := by
    rw [BitVec.toNat_shiftLeft, Nat.shiftLeft_eq]; omega
  have h11 : x <<< 11 = absBits x <<< 11 := by
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_shiftLeft, BitVec.toNat_shiftLeft, Nat.shiftLeft_eq, Nat.shiftLeft_eq, hp]
    omega
  have h53 : (x <<< 1) >>> 53 = absBits x >>> 52 := by
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_ushiftRight, BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow,
      Nat.shiftRight_eq_div_pow, h1, hp]
    omega
  have hsx : sign x = decide (2 ^ 63 ≤ x.toNat) := rfl
  unfold fixdiImpl fixImpl
  simp only [BitVec.lt_def, h1, hp, BitVec.toNat_ofNat]
  rw [h11, h53, sshiftRight63, hsx]
  by_cases c1 : x.toNat % 2 ^ 63 < 4607182418800017408
  · have c1' : 2 * (x.toNat % 2 ^ 63) < 9214364837600034816 := by omega
    simp only [c1, c1', ite_true]
    by_cases hs : 2 ^ 63 ≤ x.toNat <;> simp [hs]
  have c1' : ¬ 2 * (x.toNat % 2 ^ 63) < 9214364837600034816 := by omega
  simp only [c1, c1', ite_false]
  by_cases c2 : x.toNat % 2 ^ 63 < 4890909195324358656
  · have c2' : 2 * (x.toNat % 2 ^ 63) < 9781818390648717312 := by omega
    have c3 : x.toNat % 2 ^ 63 < 4895412794951729152 := by omega
    have hlt := conv_lt (absBits x) (by omega) (by omega)
    simp only [c2', c3, ite_true]
    generalize ((absBits x <<< 11) ||| 9223372036854775808#64) >>>
      ((1086#64 - absBits x >>> 52).toNat % 64) = r at hlt ⊢
    simp only [show ¬ (2 ^ 63 ≤ r.toNat) from by omega, ite_false]
    by_cases hs : 2 ^ 63 ≤ x.toNat
    · simp only [hs, ite_true, decide_true]
      rw [BitVec.xor_allOnes, BitVec.neg_eq_not_add, BitVec.sub_eq_add_neg,
        show -BitVec.allOnes 64 = 1#64 by decide]
    · simp [hs]
  have c2' : ¬ 2 * (x.toNat % 2 ^ 63) < 9781818390648717312 := by omega
  simp only [c2', ite_false]
  have hsh : x >>> 63 = if 2 ^ 63 ≤ x.toNat then 1#64 else 0#64 := by
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow]
    split <;> simp only [BitVec.toNat_ofNat] <;> omega
  have hsat : x >>> 63 + 9223372036854775807#64 =
      if decide (2 ^ 63 ≤ x.toNat) = true then int64Min else int64Max := by
    rw [hsh]; by_cases hs : 2 ^ 63 ≤ x.toNat <;> simp [hs] <;> rfl
  by_cases c4 : 2 * (x.toNat % 2 ^ 63) < 18437736874454810625
  · simp only [c4, ite_true, hsat]
    by_cases c3 : x.toNat % 2 ^ 63 < 4895412794951729152
    · have hge := conv_ge (absBits x) (by omega) (by omega)
      simp only [c3, ite_true, hge]
    · have c5 : x.toNat % 2 ^ 63 < 9218868437227405313 := by omega
      have hge : 2 ^ 63 ≤ (-1 : BitVec 64).toNat := by decide
      simp only [c3, c5, ite_false, ite_true]
      rw [ite_eq_left_of_eq_true _ _ (eq_true hge)]
  · have c5 : ¬ x.toNat % 2 ^ 63 < 9218868437227405313 := by omega
    have c3 : ¬ x.toNat % 2 ^ 63 < 4895412794951729152 := by omega
    simp only [c4, c3, c5, ite_false]
    by_cases hs : 2 ^ 63 ≤ x.toNat <;> simp [hs]

/-- The transcription is the model: `fixdiImpl x = toInt64Sat x` for every bit pattern. -/
theorem fixdiImpl_eq (x : BitVec 64) : fixdiImpl x = toInt64Sat x := by
  rw [fixdiImpl_eq_abs, fixImpl_eq, toInt64Sat_eq]

end Builtins.Float
