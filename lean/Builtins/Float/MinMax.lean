import Builtins.Float.CmpLe
import Ieee754.Binary64.MinMax

/-!
# `fminimum_num`, `fmaximum_num`, `fminimum`, `fmaximum`: the transcriptions and their meaning

The four functions of `src/float/{fminimum_num,fmaximum_num,fminimum,fmaximum}.rs` share
`src/float/minmax.rs`: a NaN test of each operand (`is_nan`: the bits shifted out of the
sign, above `0xffe0000000000000`), then `pick_lt`, which returns one of the two
operands by signed comparisons of the bit patterns. `fminimumNumImpl` and its twins
transcribe them in `BitVec 64`, with the conditions the bytecode tests (`pickLt`). This
module proves, with no reference to the bytecode, that they compute the model's
operations (`Ieee754/Binary64/MinMax.lean`), up to the payload of a quiet NaN:

* `nanShl_iff`: the shifted NaN test is the model's `isNaN`.
* `tkey`: an integer image of the bit patterns, strictly monotone in the order of the
  min/max operations on the non-NaN ones (`ltMinMax_iff`: `-0 < +0`), and injective.
  It is the signed magnitude `x % 2^63`, with the negative patterns mapped below `0`
  (`-0 ↦ -1`), which `magScaled`'s monotonicity (`Builtins/Float/Cmp.lean`) relates to
  the model's `scaled`.
* `pickCond_tkey`: `pickLt x y a b` returns `a` only if `tkey x ≤ tkey y` and `b` only
  if `tkey y ≤ tkey x`; so it is the lesser of `x = a` and `y = b`, and the greater of
  `x = b` and `y = a` (`lesser_eq`, `greater_eq`; equal keys are equal patterns).
* `fminimumNumImpl_agrees`, `fmaximumNumImpl_agrees`, `fminimumImpl_agrees`,
  `fmaximumImpl_agrees`: `AgreesQNaN` of the model's result and the transcription's (a
  NaN result is `f64::NAN`, `qnan`, which is quiet).
-/

namespace Builtins.Float

open Ieee754.Binary64

/-! ## The transcriptions -/

/-- `pick_lt(x, y, a, b)` (`src/float/minmax.rs`), on the bit patterns: `a` if `x < y`
in the min/max order, else `b`, by signed comparisons only. -/
def pickLt (x y a b : BitVec 64) : BitVec 64 :=
  if x.slt y then (if y.slt 0#64 then b else a) else (if x.slt 0#64 then a else b)

/-- `is_nan` (`src/float/minmax.rs`): `x << 1 > 0xffe0000000000000`. -/
abbrev nanShl (x : BitVec 64) : Prop := 0xffe0000000000000#64 < x <<< 1

/-- `f64::NAN`, the quiet NaN the four functions return for a NaN result. -/
abbrev qnan : BitVec 64 := 0x7ff8000000000000#64

/-- `fminimum_num`: `f64::NAN` if both are NaN, `b` if `a` is, `a` if `b` is, else the
lesser. -/
def fminimumNumImpl (a b : BitVec 64) : BitVec 64 :=
  if nanShl a then (if nanShl b then qnan else b) else if nanShl b then a else pickLt a b a b

/-- `fmaximum_num`: `f64::NAN` if both are NaN, `b` if `a` is, `a` if `b` is, else the
greater. -/
def fmaximumNumImpl (a b : BitVec 64) : BitVec 64 :=
  if nanShl a then (if nanShl b then qnan else b) else if nanShl b then a else pickLt b a a b

/-- `fminimum`: `f64::NAN` if either is NaN, else the lesser. -/
def fminimumImpl (a b : BitVec 64) : BitVec 64 :=
  if nanShl a then qnan else if nanShl b then qnan else pickLt a b a b

/-- `fmaximum`: `f64::NAN` if either is NaN, else the greater. -/
def fmaximumImpl (a b : BitVec 64) : BitVec 64 :=
  if nanShl a then qnan else if nanShl b then qnan else pickLt b a a b

/-! ## The NaN test -/

theorem nanShl_iff (x : BitVec 64) : nanShl x ↔ 0x7ff0000000000000 < x.toNat % 2 ^ 63 := by
  have := x.isLt
  simp only [nanShl, BitVec.lt_def, BitVec.toNat_shiftLeft, Nat.shiftLeft_eq]
  show 0xffe0000000000000 < x.toNat * 2 ^ 1 % 2 ^ 64 ↔ _
  omega

theorem nanShl_isNaN (x : BitVec 64) : nanShl x ↔ isNaN x = true := by
  rw [nanShl_iff, isNaN_iff_bits]

/-! ## The order key -/

/-- The bits below the sign as an integer, negated below `0` for a negative pattern
(`-0 ↦ -1`): strictly monotone in the min/max order on the non-NaN patterns. -/
def tkey (x : Bits) : Int :=
  if 2 ^ 63 ≤ x.toNat then -((x.toNat % 2 ^ 63 : Nat) : Int) - 1 else ((x.toNat % 2 ^ 63 : Nat) : Int)

theorem eq_of_tkey_eq {x y : Bits} (h : tkey x = tkey y) : x = y := by
  have := x.isLt
  have := y.isLt
  apply BitVec.eq_of_toNat_eq
  unfold tkey at h
  split at h <;> split at h <;> omega

/-- On the non-NaN patterns, `ltMinMax` is the order of `tkey`. -/
theorem ltMinMax_iff (x y : Bits) (hx : x.toNat % 2 ^ 63 ≤ 0x7ff0000000000000)
    (hy : y.toNat % 2 ^ 63 ≤ 0x7ff0000000000000) :
    ltMinMax x y = true ↔ tkey x < tkey y := by
  have hX := x.isLt
  have hY := y.isLt
  have hord : (x.toNat % 2 ^ 63 < y.toNat % 2 ^ 63 ∧
        magScaled (x.toNat % 2 ^ 63) < magScaled (y.toNat % 2 ^ 63)) ∨
      (x.toNat % 2 ^ 63 = y.toNat % 2 ^ 63 ∧
        magScaled (x.toNat % 2 ^ 63) = magScaled (y.toNat % 2 ^ 63)) ∨
      (y.toNat % 2 ^ 63 < x.toNat % 2 ^ 63 ∧
        magScaled (y.toNat % 2 ^ 63) < magScaled (x.toNat % 2 ^ 63)) := by
    rcases Nat.lt_trichotomy (x.toNat % 2 ^ 63) (y.toNat % 2 ^ 63) with h | h | h
    · exact Or.inl ⟨h, magScaled_lt h hy⟩
    · exact Or.inr (Or.inl ⟨h, by rw [h]⟩)
    · exact Or.inr (Or.inr ⟨h, magScaled_lt h hx⟩)
  have hz : ∀ n, n ≤ 0x7ff0000000000000 →
      (n = 0 ∧ magScaled n = 0) ∨ (0 < n ∧ 0 < magScaled n) := fun n hn => by
    rcases Nat.eq_zero_or_pos n with h | h
    · exact Or.inl ⟨h, by rw [h, magScaled_zero]⟩
    · have := magScaled_lt h hn
      rw [magScaled_zero] at this
      exact Or.inr ⟨h, this⟩
  have hzx := hz _ hx
  have hzy := hz _ hy
  clear hz
  unfold ltMinMax lt eq tkey
  rw [scaled_decode x hx, scaled_decode y hy]
  simp only [sign, signed]
  generalize magScaled (x.toNat % 2 ^ 63) = kx at *
  generalize magScaled (y.toNat % 2 ^ 63) = ky at *
  by_cases sx : 2 ^ 63 ≤ x.toNat <;> by_cases sy : 2 ^ 63 ≤ y.toNat <;>
    simp [sx, sy] <;> omega

/-! ## `pickLt` -/

/-- A signed comparison of bit patterns, as integers of their `toNat`. -/
def sval (x : BitVec 64) : Int := if 2 ^ 63 ≤ x.toNat then (x.toNat : Int) - 2 ^ 64 else (x.toNat : Int)

theorem slt_sval (x y : BitVec 64) : x.slt y = decide (sval x < sval y) := by
  rw [BitVec.slt_eq_decide, toInt_cond x, toInt_cond y]; rfl

/-- `pickLt`'s test: it returns its third argument when this holds, else its fourth. -/
def pickCond (x y : BitVec 64) : Bool := (x.slt y && !y.slt 0#64) || (!x.slt y && x.slt 0#64)

theorem pickLt_eq_cond (x y a b : BitVec 64) :
    pickLt x y a b = if pickCond x y then a else b := by
  unfold pickLt pickCond
  cases x.slt y <;> cases y.slt 0#64 <;> cases x.slt 0#64 <;> rfl

/-- `pickLt` returns its third argument only if `tkey x ≤ tkey y`, its fourth only if
`tkey y ≤ tkey x`. -/
theorem pickCond_tkey (x y : BitVec 64) :
    (pickCond x y = true → tkey x ≤ tkey y) ∧ (pickCond x y = false → tkey y ≤ tkey x) := by
  have := x.isLt
  have := y.isLt
  unfold pickCond tkey
  simp only [slt_sval, sval, BitVec.toNat_ofNat, Nat.zero_mod]
  constructor <;> intro h <;> (repeat' split) <;> (repeat' split at h) <;> simp_all <;> omega

/-! ## The model's operations on non-NaN operands -/

theorem not_nan_bits {x : Bits} (h : isNaN x = false) : x.toNat % 2 ^ 63 ≤ 0x7ff0000000000000 := by
  have h2 : ¬ 0x7ff0000000000000 < x.toNat % 2 ^ 63 := fun h' => by
    rw [← isNaN_iff_bits] at h'; simp_all
  omega

theorem agreesQ_self {x : Bits} (h : isNaN x = false) : AgreesQNaN x x := by
  unfold AgreesQNaN; rw [h]; rfl

/-- `pickLt` returns one of its last two arguments. -/
theorem pickLt_not_nan {x y a b : Bits} (ha : isNaN a = false) (hb : isNaN b = false) :
    isNaN (pickLt x y a b) = false := by
  unfold pickLt; (repeat' split) <;> assumption

theorem agreesQ_qnan : AgreesQNaN nanBits qnan := by decide

/-- The lesser of two non-NaN operands: `ltMinMax b a` is `tkey b < tkey a`. -/
theorem lesser_eq {a b : Bits} (ha : isNaN a = false) (hb : isNaN b = false) :
    (if ltMinMax b a then b else a) = pickLt a b a b := by
  have hi := ltMinMax_iff b a (not_nan_bits hb) (not_nan_bits ha)
  have hc := pickCond_tkey a b
  rw [pickLt_eq_cond]
  cases h : pickCond a b
  · have := hc.2 h
    by_cases hl : tkey b < tkey a
    · simp [hi.mpr hl]
    · have hl' : ltMinMax b a = false := by
        cases h' : ltMinMax b a
        · rfl
        · exact absurd (hi.mp h') hl
      simp only [hl', Bool.false_eq_true, ite_false]
      exact eq_of_tkey_eq (by omega)
  · have := hc.1 h
    have hl' : ltMinMax b a = false := by
      cases h' : ltMinMax b a
      · rfl
      · have := hi.mp h'; omega
    simp [hl']

/-- The greater of two non-NaN operands. -/
theorem greater_eq {a b : Bits} (ha : isNaN a = false) (hb : isNaN b = false) :
    (if ltMinMax a b then b else a) = pickLt b a a b := by
  have hi := ltMinMax_iff a b (not_nan_bits ha) (not_nan_bits hb)
  have hc := pickCond_tkey b a
  rw [pickLt_eq_cond]
  cases h : pickCond b a
  · have := hc.2 h
    by_cases hl : tkey a < tkey b
    · simp [hi.mpr hl]
    · have hl' : ltMinMax a b = false := by
        cases h' : ltMinMax a b
        · rfl
        · exact absurd (hi.mp h') hl
      simp only [hl', Bool.false_eq_true, ite_false]
      exact eq_of_tkey_eq (by omega)
  · have := hc.1 h
    have hl' : ltMinMax a b = false := by
      cases h' : ltMinMax a b
      · rfl
      · have := hi.mp h'; omega
    simp [hl']

/-! ## The four operations -/

theorem fminimumNumImpl_agrees (a b : Bits) :
    AgreesQNaN (minimumNumber a b) (fminimumNumImpl a b) := by
  unfold minimumNumber fminimumNumImpl
  simp only [nanShl_isNaN]
  cases ha : isNaN a <;> cases hb : isNaN b <;> simp only [ite_true, ite_false, Bool.false_eq_true]
  · rw [lesser_eq ha hb]; exact agreesQ_self (pickLt_not_nan ha hb)
  · exact agreesQ_self ha
  · exact agreesQ_self hb
  · exact agreesQ_qnan

theorem fmaximumNumImpl_agrees (a b : Bits) :
    AgreesQNaN (maximumNumber a b) (fmaximumNumImpl a b) := by
  unfold maximumNumber fmaximumNumImpl
  simp only [nanShl_isNaN]
  cases ha : isNaN a <;> cases hb : isNaN b <;> simp only [ite_true, ite_false, Bool.false_eq_true]
  · rw [greater_eq ha hb]; exact agreesQ_self (pickLt_not_nan ha hb)
  · exact agreesQ_self ha
  · exact agreesQ_self hb
  · exact agreesQ_qnan

theorem fminimumImpl_agrees (a b : Bits) :
    AgreesQNaN (minimum a b) (fminimumImpl a b) := by
  unfold minimum fminimumImpl
  simp only [nanShl_isNaN]
  cases ha : isNaN a <;> cases hb : isNaN b <;>
    simp only [ite_true, ite_false, Bool.false_eq_true, Bool.or_false, Bool.or_true]
  · rw [lesser_eq ha hb]; exact agreesQ_self (pickLt_not_nan ha hb)
  all_goals exact agreesQ_qnan

theorem fmaximumImpl_agrees (a b : Bits) :
    AgreesQNaN (maximum a b) (fmaximumImpl a b) := by
  unfold maximum fmaximumImpl
  simp only [nanShl_isNaN]
  cases ha : isNaN a <;> cases hb : isNaN b <;>
    simp only [ite_true, ite_false, Bool.false_eq_true, Bool.or_false, Bool.or_true]
  · rw [greater_eq ha hb]; exact agreesQ_self (pickLt_not_nan ha hb)
  all_goals exact agreesQ_qnan

end Builtins.Float
