import Builtins.Float.Muldf3.Impl

/-!
# `__muldf3`: two bit facts for the tight CU bound (proved)

The variants of the layer-1 annotation (`Builtins/Float/Muldf3/Annot.lean`) are split by
whether both operands are zero or subnormal (`bothSub`). Two facts make that class's
variants hold:

* `expOf_eq_zero_of_abs_lt`: `|x| < 2^52` gives the exponent field `0`, so the entry's
  test on the fields (`expSpecial`) takes the jump at `e + 21`.
* `flush_of`: an exponent `x ∈ [-2048, -948]` (as `x + 2048 ≤ 1100`, unsigned) is `≤ 0`
  (signed) and its shift `1 - x` exceeds 63, so `muldf3RoundFinite` flushes to `±0`.

Both by `toNat`/`toInt` and `omega`.
-/

namespace Builtins.Float.Muldf3

/-- A zero or subnormal magnitude has exponent field `0`. -/
theorem expOf_eq_zero_of_abs_lt {x : BitVec 64}
    (h : x &&& 0x7fffffffffffffff#64 < 0x10000000000000#64) : expOf x = 0#64 := by
  have h1 : (x &&& 0x7fffffffffffffff#64).toNat = x.toNat % 2 ^ 63 := by
    rw [BitVec.toNat_and, show (0x7fffffffffffffff#64).toNat = 2 ^ 63 - 1 from rfl,
      Nat.and_two_pow_sub_one_eq_mod]
  have h2 : (expOf x).toNat = x.toNat / 2 ^ 52 % 2 ^ 11 := by
    unfold expOf
    rw [BitVec.toNat_and, BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow,
      show (0x7ff#64).toNat = 2 ^ 11 - 1 from rfl, Nat.and_two_pow_sub_one_eq_mod]
  have h3 : x.toNat % 2 ^ 63 < 2 ^ 52 := by
    rw [← h1]; exact h
  apply BitVec.eq_of_toNat_eq
  rw [h2, show (0#64).toNat = 0 from rfl]
  omega

/-- The two tests of `muldf3RoundFinite` on an exponent in `[-2048, -948]`: `x ≤ 0` (signed)
and `1 - x > 63`, so the result is the flushed sign. -/
theorem flush_of {x : BitVec 64} (h : x + 2048#64 ≤ 1100#64) :
    x.slt 1#64 = true ∧ ¬ (1#64 - x ≤ 63#64) := by
  rw [BitVec.le_def] at h
  constructor
  · rw [BitVec.slt_eq_decide, decide_eq_true_eq, BitVec.toInt_eq_toNat_cond, BitVec.toInt_eq_toNat_cond]
    simp only [BitVec.toNat_add, BitVec.toNat_ofNat] at h ⊢
    have := x.isLt
    split <;> split <;> omega
  · rw [BitVec.le_def]
    simp only [BitVec.toNat_add, BitVec.toNat_sub, BitVec.toNat_ofNat] at h ⊢
    have := x.isLt
    omega

end Builtins.Float.Muldf3
