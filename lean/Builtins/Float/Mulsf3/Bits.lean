/-!
# `__mulsf3`: the bytecode's masks as `Nat` arithmetic

The masks `__mulsf3` applies to a register, as `Nat` arithmetic on its value, for `omega`
(the layer-1 obligations, `Builtins/Float/Mulsf3/Annot.lean`) and the layer-2 proof
(`Builtins/Float/Mulsf3/Math.lean`).
-/

namespace Builtins.Float

/-- The masks of the bytecode as `Nat` arithmetic. -/
theorem mulsf_toNat_exp (x : BitVec 64) :
    (((x >>> 23).setWidth 8).setWidth 64).toNat = x.toNat / 2 ^ 23 % 2 ^ 8 := by
  simp [BitVec.toNat_setWidth, BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow]
  omega

theorem mulsf_toNat_abs (x : BitVec 64) : (x &&& 0x7fffffff#64).toNat = x.toNat % 2 ^ 31 := by
  rw [BitVec.toNat_and, show (0x7fffffff#64).toNat = 2 ^ 31 - 1 from rfl,
    Nat.and_two_pow_sub_one_eq_mod]

theorem mulsf_toNat_frac (x : BitVec 64) : (x &&& 0x7fffff#64).toNat = x.toNat % 2 ^ 23 := by
  rw [BitVec.toNat_and, show (0x7fffff#64).toNat = 2 ^ 23 - 1 from rfl,
    Nat.and_two_pow_sub_one_eq_mod]

theorem mulsf_toNat_field (x : BitVec 64) :
    (x &&& 0x7f800000#64).toNat = x.toNat % 2 ^ 31 / 2 ^ 23 * 2 ^ 23 := by
  rw [BitVec.toNat_and, show (0x7f800000#64).toNat = (2 ^ 8 - 1) * 2 ^ 23 from rfl]
  apply Nat.eq_of_testBit_eq; intro i
  rw [Nat.testBit_and, Nat.testBit_mul_two_pow, Nat.testBit_two_pow_sub_one,
    Nat.testBit_mul_two_pow, Nat.testBit_div_two_pow, Nat.testBit_mod_two_pow]
  by_cases h1 : 23 ≤ i
  · by_cases h2 : i < 31
    · simp [h1, h2, show i - 23 < 8 by omega, show i - 23 + 23 = i by omega]
    · simp [h1, show ¬ i - 23 < 8 by omega]; omega
  · simp [h1]

end Builtins.Float
