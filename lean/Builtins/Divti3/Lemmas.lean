/-!
# Signed 128-bit division on 64-bit halves

The lemmas the proofs of `__divti3` and `__modti3` share: how the bytecode's sign tests and
its 128-bit negation on `hi:lo` halves read in `BitVec 128`, and the bridge from
`BitVec.sdiv`/`BitVec.srem` (core's signed division on magnitudes) to truncating division on
`Int` (`Int.tdiv`, `Int.tmod`).
-/

namespace Builtins.Divti3

/-- The bytecode's sign test `if x s> -1`: taken when `x` is not negative. -/
theorem nonneg_iff (x : BitVec 64) : (18446744073709551615#64).slt x = true ↔ x.msb = false := by
  rw [BitVec.slt_eq_decide, BitVec.msb_eq_toInt]
  have : (18446744073709551615#64).toInt = -1 := by decide
  rw [this]
  simp only [decide_eq_true_eq, decide_eq_false_iff_not, Int.not_lt]
  omega

theorem nonneg_false (x : BitVec 64) :
    (18446744073709551615#64).slt x = false ↔ x.msb = true := by
  have := nonneg_iff x
  cases h1 : (18446744073709551615#64).slt x <;> cases h2 : x.msb <;> simp_all

/-- The sign of `hi:lo` is the sign of `hi`. -/
theorem msb_append (hi lo : BitVec 64) : (hi ++ lo).msb = hi.msb := by
  rw [BitVec.msb_append]; simp

/-- `-(hi:lo)` on halves, as the bytecode computes it: the low half negated, and the high
half `-hi` when the low half is 0 (no borrow), else `-1 - hi`. -/
theorem neg_append (hi lo : BitVec 64) :
    -(hi ++ lo) = (if lo = 0#64 then -hi else 18446744073709551615#64 - hi) ++ -lo := by
  apply BitVec.eq_of_toNat_eq
  split <;>
  · simp only [BitVec.toNat_neg, BitVec.toNat_append_eq_mul_add]
    bv_omega

/-- Truncating division on `Int`, wrapped to 128 bits, is core's `sdiv` (division of the
magnitudes, negated when the signs differ). -/
theorem ofInt_tdiv (a b : BitVec 128) : BitVec.ofInt 128 (a.toInt.tdiv b.toInt) = a.sdiv b := by
  apply BitVec.eq_of_toInt_eq
  rw [BitVec.toInt_ofInt, BitVec.toInt_sdiv]

/-! ## Magnitudes

What the CU bounds of `__divti3`/`__modti3` need from the magnitudes they pass their callees
(`Udivti3.specMag`, `Umodti3.specMag`): their high word is at most `2^63`. -/

theorem hi_le_of_msb_false {x : BitVec 64} (h : x.msb = false) : x.toNat ≤ 2 ^ 63 := by
  rw [BitVec.msb_eq_decide] at h; simp only [decide_eq_false_iff_not] at h; omega

theorem neg_hi_le {x : BitVec 64} (h : x.msb = true) : (-x).toNat ≤ 2 ^ 63 := by
  rw [BitVec.msb_eq_decide] at h; simp only [decide_eq_true_eq] at h
  rw [BitVec.toNat_neg]; have := x.isLt; omega

theorem notneg_hi_le {x : BitVec 64} (h : x.msb = true) :
    (18446744073709551615#64 - x).toNat ≤ 2 ^ 63 := by
  rw [BitVec.msb_eq_decide] at h; simp only [decide_eq_true_eq] at h
  rw [BitVec.toNat_sub]; have := x.isLt; simp only [BitVec.toNat_ofNat]; omega

/-- The low word of `hi:lo`. -/
theorem setWidth_append64 (hi lo : BitVec 64) : (hi ++ lo).setWidth 64 = lo := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_setWidth, BitVec.toNat_append_eq_mul_add]
  have := lo.isLt; omega

/-- A quotient returned in `hi:lo` with `lo = 0` has a zero low word. -/
theorem lo_zero_contra {x : BitVec 128} {hi lo : BitVec 64} (h1 : x = hi ++ lo) (h2 : lo = 0#64)
    (h3 : ¬ x.setWidth 64 = 0#64) : False := by
  subst h1 h2; exact h3 (setWidth_append64 _ _)

/-- A result returned in `hi:lo` with `lo ≠ 0` has a nonzero low word. -/
theorem lo_nonzero_contra {x : BitVec 128} {hi lo : BitVec 64} (h1 : x = hi ++ lo)
    (h2 : ¬ lo = 0#64) (h3 : x.setWidth 64 = 0#64) : False := by
  subst h1; exact h2 ((setWidth_append64 _ _).symm.trans h3)

end Builtins.Divti3
