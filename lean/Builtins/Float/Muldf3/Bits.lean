import Builtins.Float.Muldf3.Pack
import Builtins.Float.FloatundidfMath

/-!
# `__muldf3`, layer 2: bit-pattern facts and operand normalization (proved)

* `decode_cases`: the model's `decode x` is `nan`, `inf`, `zero` or `finite` exactly as
  the magnitude `|x| = x mod 2^63` is above, at, zero, or strictly between `0` and the
  infinity pattern `0x7ff0000000000000`, always with the sign `sign x`.
* `toNat_abs`, `expSpecial_iff`: the transcription's tests on `x & abs_mask` and on the
  exponent field (`expSpecial`: field `0` or `0x7ff`) read the magnitude.
* `signOf_eq`: `(a ^ b) & SIGN_BIT` is the model's sign bit of `sign a ^^ sign b`.
* `isNaN_or_quiet`: setting the quiet bit of a NaN gives a NaN.
* `clz64_eq'`: the leading-zero count is the `__floatundidf` one (`clz64_eq`, the same
  smear and SWAR popcount), `63 - log2 x`.
* `norm_normal`, `norm_sub`: a finite nonzero operand `x = m·2^e` hands the product a
  significand register whose value or-ed with the implicit bit is `M = m·2^u ∈ [2^52,
  2^53)` and an exponent contribution register holding `e + 1075 - u` (signed):
  `u = 0` and the exponent field for a normal `x`; for a subnormal `x` (fraction `f`,
  `L = log2 f`), `normSig f = f·2^(52 - L)` (the `u32` shift `clz - 11 = 52 - L`) and
  `12 - clz = L - 51`.
-/

namespace Builtins.Float.Muldf3

open Ieee754.Binary64

/-- The model's classification of a bit pattern by its magnitude `x mod 2^63`. -/
theorem decode_cases (x : BitVec 64) :
    (decode x = .nan ∧ 0x7ff0000000000000 < x.toNat % 2 ^ 63) ∨
    (decode x = .inf (Ieee754.Binary64.sign x) ∧ x.toNat % 2 ^ 63 = 0x7ff0000000000000) ∨
    (decode x = .zero (Ieee754.Binary64.sign x) ∧ x.toNat % 2 ^ 63 = 0) ∨
    (∃ m e, decode x = .finite (Ieee754.Binary64.sign x) m e ∧ 0 < x.toNat % 2 ^ 63 ∧
      x.toNat % 2 ^ 63 < 0x7ff0000000000000) := by
  have hl := x.isLt
  unfold decode biasedExp fraction
  simp only [Nat.reducePow] at hl ⊢
  by_cases h1 : x.toNat / 4503599627370496 % 2048 = 2047
  · by_cases h2 : x.toNat % 4503599627370496 = 0
    · right; left; simp only [h1, h2, ↓reduceIte, true_and]; omega
    · left; simp only [h1, h2, ↓reduceIte, true_and]; omega
  · by_cases h3 : x.toNat / 4503599627370496 % 2048 = 0
    · by_cases h2 : x.toNat % 4503599627370496 = 0
      · right; right; left; simp [h3, h2]; omega
      · right; right; right
        simp only [h3, h2, ↓reduceIte]
        exact ⟨_, _, rfl, by omega, by omega⟩
    · right; right; right
      simp only [h1, h3, ↓reduceIte]
      exact ⟨_, _, rfl, by omega, by omega⟩

theorem toNat_abs (x : BitVec 64) :
    (x &&& 0x7fffffffffffffff#64).toNat = x.toNat % 2 ^ 63 := by
  rw [BitVec.toNat_and, show (0x7fffffffffffffff#64).toNat = 2 ^ 63 - 1 from rfl,
    Nat.and_two_pow_sub_one_eq_mod]

theorem toNat_sig (x : BitVec 64) : (x &&& 0xfffffffffffff#64).toNat = x.toNat % 2 ^ 52 := by
  rw [BitVec.toNat_and, show (0xfffffffffffff#64).toNat = 2 ^ 52 - 1 from rfl,
    Nat.and_two_pow_sub_one_eq_mod]

theorem toNat_expOf (x : BitVec 64) : (expOf x).toNat = x.toNat / 2 ^ 52 % 2 ^ 11 := by
  unfold expOf
  rw [BitVec.toNat_and, BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow,
    show (0x7ff#64).toNat = 2 ^ 11 - 1 from rfl, Nat.and_two_pow_sub_one_eq_mod]

/-- The exponent field is `0` or `0x7ff` exactly when the magnitude is below `2^52` or
at least the infinity pattern. -/
theorem expSpecial_iff (x : BitVec 64) :
    expSpecial (expOf x) ↔
      (x.toNat % 2 ^ 63 < 2 ^ 52 ∨ 0x7ff0000000000000 ≤ x.toNat % 2 ^ 63) := by
  unfold expSpecial
  rw [BitVec.lt_def, BitVec.toNat_add, toNat_expOf]
  have := x.isLt
  simp only [BitVec.toNat_ofNat, Nat.reducePow, Nat.reduceMod] at this ⊢
  omega

/-- Bit 63 is the model's sign. -/
theorem testBit63 (x : BitVec 64) : x.toNat.testBit 63 = Ieee754.Binary64.sign x := by
  have := x.isLt
  rw [Nat.testBit_eq_decide_div_mod_eq]
  unfold Ieee754.Binary64.sign
  simp only [Nat.reducePow] at this ⊢
  by_cases h : 9223372036854775808 ≤ x.toNat
  · rw [decide_eq_true h, decide_eq_true (by omega)]
  · rw [decide_eq_false h, decide_eq_false (by omega)]

/-- Masking bit `i`: `x &&& 2^i` is `2^i` or `0` as bit `i` of `x` is set or not. -/
theorem and_two_pow_eq (x i : Nat) : x &&& 2 ^ i = if x.testBit i then 2 ^ i else 0 := by
  apply Nat.eq_of_testBit_eq
  intro j
  rw [Nat.testBit_and, Nat.testBit_two_pow]
  by_cases hj : i = j
  · subst hj; split <;> simp_all
  · split <;> simp [hj]

/-- `(a ^ b) & SIGN_BIT` is the sign bit of `sign a ^^ sign b`. -/
theorem signOf_eq (a b : BitVec 64) :
    signOf a b = BitVec.ofNat 64
      (signBit (Ieee754.Binary64.sign a ^^ Ieee754.Binary64.sign b)) := by
  apply BitVec.eq_of_toNat_eq
  unfold signOf
  rw [BitVec.toNat_and, BitVec.toNat_xor, show (0x8000000000000000#64).toNat = 2 ^ 63 from rfl,
    and_two_pow_eq, Nat.testBit_xor, testBit63, testBit63, BitVec.toNat_ofNat]
  cases Ieee754.Binary64.sign a <;> cases Ieee754.Binary64.sign b <;> decide

/-- A pattern whose magnitude exceeds the infinity pattern is a NaN. -/
theorem isNaN_of_gt {x : BitVec 64} (h : 0x7ff0000000000000 < x.toNat % 2 ^ 63) :
    isNaN x = true := by
  rcases decode_cases x with ⟨hd, _⟩ | ⟨_, h'⟩ | ⟨_, h'⟩ | ⟨_, _, _, _, h'⟩
  · simp [isNaN, hd]
  all_goals omega

/-- `x | QUIET_BIT` is a NaN when `x` is. -/
theorem isNaN_or_quiet {x : BitVec 64} (h : 0x7ff0000000000000 < x.toNat % 2 ^ 63) :
    isNaN (x ||| 0x8000000000000#64) = true := by
  apply isNaN_of_gt
  rw [← toNat_abs, BitVec.and_or_distrib_right,
    show (0x8000000000000#64 &&& 0x7fffffffffffffff#64) = 0x8000000000000#64 from rfl,
    BitVec.toNat_or, toNat_abs]
  exact Nat.lt_of_lt_of_le h Nat.left_le_or

/-- Any result agrees with itself. -/
theorem agreesNaN_refl (r : BitVec 64) : AgreesNaN r r := by
  unfold AgreesNaN; split <;> simp_all

/-! ## Normalization -/

/-- `clz64` is the `__floatundidf` leading-zero count. -/
theorem clz64_eq' (x : BitVec 64) (hx : x ≠ 0) :
    clz64 x = BitVec.ofNat 64 (63 - Nat.log2 x.toNat) := by
  unfold clz64
  rw [ite_eq_right (show ¬ x = 0#64 from hx)]
  exact Builtins.Float.clz64_eq x hx

/-- A normal operand: its fraction register or-ed with the implicit bit is `m`, and its
exponent field is `e + 1075`. -/
theorem norm_normal {x : BitVec 64} {s : Bool} {m : Nat} {e : Int}
    (h : decode x = .finite s m e) (hn : 2 ^ 52 ≤ x.toNat % 2 ^ 63) :
    (x &&& 0xfffffffffffff#64).toNat < 2 ^ 53 ∧
    (x &&& 0xfffffffffffff#64).toNat ||| 2 ^ 52 = m * 2 ^ 0 ∧
    2 ^ 52 ≤ m * 2 ^ 0 ∧ m * 2 ^ 0 < 2 ^ 53 ∧
    (expOf x).toInt = e + 1075 - (0 : Nat) ∧ 1 ≤ e + 1075 ∧ e + 1075 ≤ 2046 := by
  have hxl := x.isLt
  have hEf := toNat_expOf x
  have hf := toNat_sig x
  unfold decode biasedExp fraction at h
  simp only at h
  by_cases h2047 : x.toNat / 2 ^ 52 % 2 ^ 11 = 2047
  · simp only [h2047, ↓reduceIte] at h; split at h <;> cases h
  simp only [h2047, ↓reduceIte] at h
  have h0 : ¬ x.toNat / 2 ^ 52 % 2 ^ 11 = 0 := by
    simp only [Nat.reducePow] at hn ⊢; omega
  simp only [h0, ↓reduceIte] at h
  cases h
  have hfb : x.toNat % 2 ^ 52 < 2 ^ 52 := Nat.mod_lt _ (by decide)
  refine ⟨by omega, ?_, by simp, by simp; omega, ?_, by omega, by omega⟩
  · rw [hf, Nat.pow_zero, Nat.mul_one, Nat.or_two_pow_eq_add_of_lt hfb, Nat.add_comm]
  · apply toInt_of_toNat _ (by omega) (by omega)
    rw [hEf]; omega

/-- A subnormal operand (magnitude below `2^52`): `normSig` of its fraction is `m·2^u`
with bit 52 set, and `12 - clz` is `e + 1075 - u`; its exponent field is `0`. -/
theorem norm_sub {x : BitVec 64} {s : Bool} {m : Nat} {e : Int}
    (h : decode x = .finite s m e) (hn : x.toNat % 2 ^ 63 < 2 ^ 52) :
    ∃ u : Nat, u ≤ 52 ∧
      (normSig (x &&& 0xfffffffffffff#64)).toNat < 2 ^ 53 ∧
      (normSig (x &&& 0xfffffffffffff#64)).toNat ||| 2 ^ 52 = m * 2 ^ u ∧
      2 ^ 52 ≤ m * 2 ^ u ∧ m * 2 ^ u < 2 ^ 53 ∧
      (12#64 - clz64 (x &&& 0xfffffffffffff#64)).toInt = e + 1075 - u ∧
      -51 ≤ e + 1075 - u ∧ e + 1075 - u ≤ 0 ∧ expOf x = 0#64 ∧
      0 < (clz64 (x &&& 0xfffffffffffff#64)).toInt ∧
      (clz64 (x &&& 0xfffffffffffff#64)).toInt ≤ 63 := by
  have hxl := x.isLt
  have hEf := toNat_expOf x
  have hf := toNat_sig x
  unfold decode biasedExp fraction at h
  simp only at h
  have h0 : x.toNat / 2 ^ 52 % 2 ^ 11 = 0 := by simp only [Nat.reducePow] at hn ⊢; omega
  simp only [h0, ↓reduceIte, show ¬ (0 = 2047) by decide] at h
  split at h
  · cases h
  rename_i hf0
  cases h
  have hE0 : expOf x = 0#64 := BitVec.eq_of_toNat_eq (by rw [hEf, h0]; rfl)
  have hfb : x.toNat % 2 ^ 52 < 2 ^ 52 := Nat.mod_lt _ (by decide)
  have hne : x &&& 0xfffffffffffff#64 ≠ 0#64 := fun h' => hf0 (by rw [← hf, h']; rfl)
  obtain ⟨hL1, hL2⟩ := log2_bounds hf0
  have hL : Nat.log2 (x.toNat % 2 ^ 52) < 52 := (Nat.log2_lt hf0).2 hfb
  have hclz : clz64 (x &&& 0xfffffffffffff#64) =
      BitVec.ofNat 64 (63 - Nat.log2 (x.toNat % 2 ^ 52)) := by
    rw [clz64_eq' _ hne, hf]
  generalize Nat.log2 (x.toNat % 2 ^ 52) = L at hL1 hL2 hL hclz
  generalize x.toNat % 2 ^ 52 = f at hL1 hL2 hL hclz hf hfb hf0
  have hp1 : 2 ^ L * 2 ^ (52 - L) = 2 ^ 52 := by rw [← Nat.pow_add]; congr 1; omega
  have hp2 : 2 ^ (L + 1) * 2 ^ (52 - L) = 2 ^ 53 := by rw [← Nat.pow_add]; congr 1; omega
  have hpos := Nat.two_pow_pos (52 - L)
  have hM1 : 2 ^ 52 ≤ f * 2 ^ (52 - L) := hp1 ▸ Nat.mul_le_mul_right _ hL1
  have hM2 : f * 2 ^ (52 - L) < 2 ^ 53 := hp2 ▸ Nat.mul_lt_mul_of_pos_right hL2 hpos
  have hsig : (normSig (x &&& 0xfffffffffffff#64)).toNat = f * 2 ^ (52 - L) := by
    unfold normSig shl normShift
    rw [hclz, BitVec.toNat_shiftLeft, Nat.shiftLeft_eq, hf, BitVec.toNat_ushiftRight,
      BitVec.toNat_shiftLeft, Nat.shiftLeft_eq, Nat.shiftRight_eq_div_pow, BitVec.toNat_add,
      BitVec.toNat_ofNat, BitVec.toNat_ofNat]
    simp only [Nat.reducePow, Nat.reduceMod] at hM1 hM2 ⊢
    rw [show ((63 - L) % 18446744073709551616 + 4294967285) % 18446744073709551616 *
        4294967296 % 18446744073709551616 / 4294967296 % 64 = 52 - L by omega,
      Nat.mod_eq_of_lt (by omega)]
  have hclzI : (clz64 (x &&& 0xfffffffffffff#64)).toInt = 63 - L := by
    rw [hclz]
    apply toInt_of_toNat _ (by omega) (by omega)
    rw [BitVec.toNat_ofNat]; omega
  refine ⟨52 - L, by omega, by rw [hsig]; exact hM2, ?_, hM1, hM2, ?_, by omega, by omega, hE0,
    by omega, by omega⟩
  · rw [hsig]
    have hr : f * 2 ^ (52 - L) - 2 ^ 52 < 2 ^ 52 := by omega
    have e := Nat.or_two_pow_eq_add_of_lt hr
    rw [show f * 2 ^ (52 - L) = f * 2 ^ (52 - L) - 2 ^ 52 + 2 ^ 52 by omega, ← e, Nat.or_assoc,
      Nat.or_self]
  · rw [hclz]
    apply toInt_of_toNat _ (by omega) (by omega)
    rw [BitVec.toNat_sub, BitVec.toNat_ofNat, BitVec.toNat_ofNat]
    omega

end Builtins.Float.Muldf3
