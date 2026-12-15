import Builtins.Float.Divdf3.Pack

/-!
# `__divdf3`, layer 2: bit-pattern facts and the special cases (proved)

* `decode_cases`: the model's `decode x` is `nan`, `inf`, `zero` or `finite` exactly as
  the magnitude `|x| = x mod 2^63` is above, at, zero, or strictly between `0` and the
  infinity pattern `0x7ff0000000000000`, always with the sign `sign x`.
* `absMask_lt`, `absMask_eq`, `absMask_eq_zero`: the transcription's tests
  `INFINITY < x & !SIGN_BIT`, `x & !SIGN_BIT = INFINITY`, `x & !SIGN_BIT = 0` on that
  magnitude.
* `sign_eq`: the transcription's `sign a b = (a ^ b) & SIGN_BIT` is the model's sign bit
  of `sign a ^^ sign b`.
* `isNaN_or_quiet`: setting the quiet bit of a NaN gives a NaN (the result of the two
  NaN-operand returns).
-/

namespace Builtins.Float.Divdf3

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

theorem toNat_absMask (x : BitVec 64) : (x &&& absMask).toNat = x.toNat % 2 ^ 63 := by
  rw [BitVec.toNat_and, show absMask.toNat = 2 ^ 63 - 1 from rfl,
    Nat.and_two_pow_sub_one_eq_mod]

theorem absMask_lt (x : BitVec 64) :
    infRep < x &&& absMask ↔ 0x7ff0000000000000 < x.toNat % 2 ^ 63 := by
  rw [BitVec.lt_def, toNat_absMask]; rfl

theorem absMask_eq (x : BitVec 64) :
    x &&& absMask = infRep ↔ x.toNat % 2 ^ 63 = 0x7ff0000000000000 := by
  rw [← BitVec.toNat_inj, toNat_absMask]; rfl

theorem absMask_eq_zero (x : BitVec 64) : x &&& absMask = 0#64 ↔ x.toNat % 2 ^ 63 = 0 := by
  rw [← BitVec.toNat_inj, toNat_absMask]; rfl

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
theorem sign_eq (a b : BitVec 64) :
    Divdf3.sign a b = BitVec.ofNat 64
      (Ieee754.Binary64.signBit (Ieee754.Binary64.sign a ^^ Ieee754.Binary64.sign b)) := by
  apply BitVec.eq_of_toNat_eq
  unfold Divdf3.sign
  rw [BitVec.toNat_and, BitVec.toNat_xor, show signBit.toNat = 2 ^ 63 from rfl,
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
    isNaN (x ||| quietBit) = true := by
  apply isNaN_of_gt
  rw [← toNat_absMask, BitVec.and_or_distrib_right,
    show quietBit &&& absMask = quietBit from rfl, BitVec.toNat_or, toNat_absMask]
  exact Nat.lt_of_lt_of_le h Nat.left_le_or

end Builtins.Float.Divdf3
