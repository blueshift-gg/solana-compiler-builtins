import Builtins.Float.Cmp
import Builtins.Float.CmpSpec

/-!
# The comparison of `__ledf2` / `__ltdf2` / `__eqdf2` / `__nedf2` and the NaN test of `__unorddf2`

`__ledf2`, `__ltdf2`, `__eqdf2` and `__nedf2` compile to the same bytecode: Rust's
`cmp_f64_le` (`src/float/cmp.rs`), which is `cmp_f64_gt_ge` (`cmpGtGe`, `Cmp.lean`) but
for its unordered result, `1` where `__gedf2` returns `-1`. `cmpLe` transcribes it in
`BitVec 64` (the `if` conditions are the ones the bytecode tests), and `unordBits`
transcribes `unord_f64` (`__unorddf2`). This module proves, with no reference to the
bytecode, that they compute the values of `CmpSpec.lean`, and what a caller reads off
them:

* `cmpLe_eq_leResult`: `cmpLe a b = leResult a b`. On non-NaN operands `cmpLe` agrees
  with `cmpGtGe` (`cmpLe_eq_cmpGtGe`), which is the three-way comparison `cmp3` of the
  model's integer images (`cmpGtGe_eq_cmp3`), and so is `leResult` (`leResult_eq_cmp3`);
  on a NaN operand both are `1`.
* `leResult_lt`, `leResult_le`, `leResult_eq`, `leResult_ne` (and their `lo32` twins):
  the result read as an `i64` or as the `i32` of its low half answers `<`, `≤`, `=`, `≠`.
* `unordBits_eq_unordResult` and `unordResult_ne`, `lo32_unordResult_ne`.
-/

namespace Builtins.Float

open Ieee754.Binary64

/-- The bytecode's algorithm, as written in `src/float/cmp.rs` (`cmp_f64_le`): `1` if
either operand is NaN; otherwise as `cmpGtGe`. -/
def cmpLe (a b : BitVec 64) : BitVec 64 :=
  if 0x7ff0000000000000#64 < a &&& 0x7fffffffffffffff#64 then 1
  else if 0x7ff0000000000000#64 < b &&& 0x7fffffffffffffff#64 then 1
  else if (b &&& 0x7fffffffffffffff#64) ||| (a &&& 0x7fffffffffffffff#64) = 0 then 0
  else if (-1#64).slt (b &&& a) then
    (if a.slt b then -1 else if a = b then 0 else 1)
  else (if b.slt a then -1 else if a = b then 0 else 1)

/-- The bytecode of `__unorddf2` (`unord_f64`): the NaN test of each operand's bits below
the sign, as `1`/`0`, or-ed. -/
def unordBits (a b : BitVec 64) : BitVec 64 :=
  (if 0x7ff0000000000000#64 < a &&& 0x7fffffffffffffff#64 then 1 else 0) |||
  (if 0x7ff0000000000000#64 < b &&& 0x7fffffffffffffff#64 then 1 else 0)

/-! ## NaN in the bits and in the model -/

theorem nan_bits_iff (x : Bits) :
    0x7ff0000000000000#64 < x &&& 0x7fffffffffffffff#64 ↔ 0x7ff0000000000000 < x.toNat % 2 ^ 63 := by
  rw [BitVec.lt_def, toNat_and_abs]; simp

theorem isNaN_iff_scaled (x : Bits) : isNaN x = true ↔ scaled (decode x) = none := by
  unfold isNaN
  cases decode x <;>
    simp only [scaled, beq_iff_eq, reduceCtorEq, Option.some_ne_none] <;> rfl

theorem isNaN_iff_bits (x : Bits) : isNaN x = true ↔ 0x7ff0000000000000 < x.toNat % 2 ^ 63 := by
  rw [isNaN_iff_scaled]
  by_cases h : 0x7ff0000000000000 < x.toNat % 2 ^ 63
  · simp [h, scaled_decode_nan x h]
  · simp [h, scaled_decode x (by omega)]

/-! ## The ordered predicates against each other -/

theorem lt_eq_false_of_eq (a b : Bits) (h : eq a b = true) : lt a b = false := by
  unfold eq lt at *
  revert h
  cases scaled (decode a) <;> cases scaled (decode b) <;> simp
  omega

theorem le_iff_lt_or_eq (a b : Bits) : le a b = true ↔ lt a b = true ∨ eq a b = true := by
  unfold le lt eq
  cases scaled (decode a) <;> cases scaled (decode b) <;> simp <;> omega

/-! ## `cmpLe` is `leResult` -/

theorem cmpLe_eq_cmpGtGe (a b : Bits) (ha : a.toNat % 2 ^ 63 ≤ 0x7ff0000000000000)
    (hb : b.toNat % 2 ^ 63 ≤ 0x7ff0000000000000) : cmpLe a b = cmpGtGe a b := by
  have h1 : ¬ 0x7ff0000000000000#64 < a &&& 0x7fffffffffffffff#64 := by rw [nan_bits_iff]; omega
  have h2 : ¬ 0x7ff0000000000000#64 < b &&& 0x7fffffffffffffff#64 := by rw [nan_bits_iff]; omega
  unfold cmpLe cmpGtGe
  rw [ite_eq_right h1, ite_eq_right h2, ite_eq_right h1, ite_eq_right h2]

theorem leResult_eq_cmp3 (a b : Bits) (ha : a.toNat % 2 ^ 63 ≤ 0x7ff0000000000000)
    (hb : b.toNat % 2 ^ 63 ≤ 0x7ff0000000000000) : leResult a b = cmp3 (key a) (key b) := by
  unfold leResult cmp3
  simp only [lt, eq, scaled_decode a ha, scaled_decode b hb, decide_eq_true_eq]
  rfl

theorem leResult_nan (a b : Bits) (h : scaled (decode a) = none ∨ scaled (decode b) = none) :
    leResult a b = 1 := by
  unfold leResult lt eq
  rcases h with h | h <;> simp [h] <;> split <;> simp_all

/-- The bytecode's value is compiler-builtins' (`leResult`). -/
theorem cmpLe_eq_leResult (a b : Bits) : cmpLe a b = leResult a b := by
  by_cases ha : 0x7ff0000000000000 < a.toNat % 2 ^ 63
  · rw [leResult_nan a b (Or.inl (scaled_decode_nan a ha))]
    unfold cmpLe
    rw [ite_eq_left ((nan_bits_iff a).2 ha)]
  by_cases hb : 0x7ff0000000000000 < b.toNat % 2 ^ 63
  · rw [leResult_nan a b (Or.inr (scaled_decode_nan b hb))]
    unfold cmpLe
    rw [ite_eq_right (by rw [nan_bits_iff]; exact ha), ite_eq_left ((nan_bits_iff b).2 hb)]
  rw [cmpLe_eq_cmpGtGe a b (by omega) (by omega), cmpGtGe_eq_cmp3 a b (by omega) (by omega),
    leResult_eq_cmp3 a b (by omega) (by omega)]

/-! ## What the caller reads off `leResult` -/

theorem toInt_leResult (a b : Bits) :
    (leResult a b).toInt = if lt a b then -1 else if eq a b then 0 else 1 := by
  unfold leResult; split <;> (try split) <;> rfl

theorem lo32_leResult (a b : Bits) :
    lo32 (leResult a b) = if lt a b then -1 else if eq a b then 0 else 1 := by
  unfold leResult lo32; split <;> (try split) <;> rfl

/-- The caller's view (`toInt` or `lo32`) of `leResult` is `-1`, `0`, `1` as
`lt`, `eq`, neither. -/
theorem leView {v : Int} (a b : Bits) (hv : v = if lt a b then -1 else if eq a b then 0 else 1) :
    (v < 0 ↔ lt a b = true) ∧ (v ≤ 0 ↔ le a b = true) ∧ (v = 0 ↔ eq a b = true) ∧
      (v ≠ 0 ↔ eq a b = false) := by
  rw [le_iff_lt_or_eq]
  have hx := lt_eq_false_of_eq a b
  subst hv
  cases hl : lt a b <;> cases he : eq a b <;> simp_all

theorem leResult_lt (a b : Bits) : (leResult a b).toInt < 0 ↔ lt a b = true :=
  (leView a b (toInt_leResult a b)).1
theorem leResult_le (a b : Bits) : (leResult a b).toInt ≤ 0 ↔ le a b = true :=
  (leView a b (toInt_leResult a b)).2.1
theorem leResult_eq (a b : Bits) : leResult a b = 0 ↔ eq a b = true := by
  rw [← (leView a b (toInt_leResult a b)).2.2.1, ← BitVec.toInt_inj]; rfl
theorem leResult_ne (a b : Bits) : leResult a b ≠ 0 ↔ eq a b = false := by
  rw [← (leView a b (toInt_leResult a b)).2.2.2, ne_eq, ne_eq, ← BitVec.toInt_inj]; rfl
theorem lo32_leResult_lt (a b : Bits) : lo32 (leResult a b) < 0 ↔ lt a b = true :=
  (leView a b (lo32_leResult a b)).1
theorem lo32_leResult_le (a b : Bits) : lo32 (leResult a b) ≤ 0 ↔ le a b = true :=
  (leView a b (lo32_leResult a b)).2.1
theorem lo32_leResult_eq (a b : Bits) : lo32 (leResult a b) = 0 ↔ eq a b = true :=
  (leView a b (lo32_leResult a b)).2.2.1
theorem lo32_leResult_ne (a b : Bits) : lo32 (leResult a b) ≠ 0 ↔ eq a b = false :=
  (leView a b (lo32_leResult a b)).2.2.2

/-! ## `__unorddf2` -/

/-- The bytecode's value is compiler-builtins' (`unordResult`). -/
theorem unordBits_eq_unordResult (a b : Bits) : unordBits a b = unordResult a b := by
  unfold unordBits unordResult unord
  by_cases ha : 0x7ff0000000000000 < a.toNat % 2 ^ 63 <;>
    by_cases hb : 0x7ff0000000000000 < b.toNat % 2 ^ 63 <;>
    simp [nan_bits_iff, isNaN_iff_bits, ha, hb]

theorem unordResult_ne (a b : Bits) : unordResult a b ≠ 0 ↔ unord a b = true := by
  unfold unordResult; split <;> simp_all

theorem lo32_unordResult_ne (a b : Bits) : lo32 (unordResult a b) ≠ 0 ↔ unord a b = true := by
  unfold unordResult lo32; split <;> simp_all <;> decide

end Builtins.Float
