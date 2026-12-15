import Ieee754.Binary32.Fdim
import Ieee754.Binary32.QNaN
import Builtins.Float.CmpSf
import Builtins.Float.Addsf3.Math

/-!
# `fdimf`: the transcription and its meaning

`src/float/fdimf.rs`: `f32::NAN` (`0x7fc00000`, zero-extended) if either operand is NaN
(`x << 33 > 0xff00000000000000`: the bits below the sign of the low half exceed the
infinity's), then `a > b` on the registers shifted left by 32 (`p`, `q`: the f32 bits in
the high half, whose signed order is the `i32` order of the pattern): for `p` nonnegative
`q <s p`, for `p` negative `p <u q` (`b` negative too, and of larger magnitude); if so
`__addsf3(a, b ^ 0xffffffff80000000)`, else `+0`. `fdimfImpl` transcribes it, with
`Addsf3.addsfImpl` for the call. This module proves, with no reference to the bytecode,
that its low half is the model's `fdim` up to quiet NaNs, and its high half zero
(`fdimfImpl_agrees`):

* `fdimf_nan_iff`: the NaN test is `Binary32.isNaN` of the low half;
* `fdimf_test_iff`: on non-NaN operands the comparisons take the subtraction exactly when
  `keySf b < keySf a` (`Builtins/Float/CmpSf.lean`: the model's `scaled ∘ decode`, so the
  model's `gt`), or `a = +0` and `b = -0`, where the subtraction is `+0` too;
* the subtraction is `sub a b` (`Addsf3.addsfImpl_agrees`: `addsfImpl a (b ^ SIGN)` agrees
  with `add a (neg b)`, which is `sub a b`).
-/

namespace Builtins.Float

open Ieee754
open Ieee754.Binary64 (signed)

/-- `fdimf`'s NaN test on a register: `x << 33 > 0xff00000000000000`. -/
abbrev fdimfNan (x : BitVec 64) : Prop := 0xff00000000000000#64 < x <<< 33

/-- `fdimf`'s comparisons after the NaN tests, the bytecode's: with `p = a << 32` and
`q = b << 32`, the subtraction `s` when `p` is nonnegative (`-1 <s p`) and not `p ≤s q`,
or `p` is negative and `p <u q`; else `+0`. -/
def fdimfTest (a b s : BitVec 64) : BitVec 64 :=
  if (-1#64).slt (a <<< 32) then (if (a <<< 32).sle (b <<< 32) then 0#64 else s)
  else if a <<< 32 < b <<< 32 then s else 0#64

/-- `fdimf` (`src/float/fdimf.rs`): `f32::NAN` if either is NaN, else `fdimfTest` with
`__addsf3(a, b ^ 0xffffffff80000000)`. -/
def fdimfImpl (a b : BitVec 64) : BitVec 64 :=
  if fdimfNan a then 0x7fc00000#64 else if fdimfNan b then 0x7fc00000#64
  else fdimfTest a b (Addsf3.addsfImpl a (b ^^^ 0xffffffff80000000#64))

theorem fdimf_nan_iff (x : BitVec 64) :
    fdimfNan x ↔ Binary32.isNaN (f32Arg x) = true := by
  rw [isNaNSf_iff_bits, toNat_f32Arg]
  have := x.isLt
  simp only [fdimfNan, BitVec.lt_def, BitVec.toNat_shiftLeft, Nat.shiftLeft_eq]
  show 0xff00000000000000 < x.toNat * 2 ^ 33 % 2 ^ 64 ↔ _
  omega

/-- The model's `gt` on non-NaN patterns: `keySf b < keySf a`. -/
theorem fdimf_gt_iff (x y : Binary32.Bits) (hx : x.toNat % 2 ^ 31 ≤ 0x7f800000)
    (hy : y.toNat % 2 ^ 31 ≤ 0x7f800000) :
    Binary32.gt x y = decide (keySf y < keySf x) := by
  simp only [Binary32.gt, Binary32.lt, scaledSf_decode _ hx, scaledSf_decode _ hy]
  rfl

/-- The comparisons of `fdimf` on non-NaN operands: `keySf b < keySf a`, or `a = +0` and
`b = -0`. -/
theorem fdimf_test_iff (a b s : BitVec 64)
    (ha : (f32Arg a).toNat % 2 ^ 31 ≤ 0x7f800000)
    (hb : (f32Arg b).toNat % 2 ^ 31 ≤ 0x7f800000) :
    fdimfTest a b s =
      if keySf (f32Arg b) < keySf (f32Arg a) ∨
        ((f32Arg a).toNat = 0 ∧ (f32Arg b).toNat = 2 ^ 31) then s else 0#64 := by
  have hA := (f32Arg a).isLt
  have hB := (f32Arg b).isLt
  have hA' := toNat_shl32 a
  have hB' := toNat_shl32 b
  have hord : ((f32Arg a).toNat % 2 ^ 31 < (f32Arg b).toNat % 2 ^ 31 ∧
        magSf ((f32Arg a).toNat % 2 ^ 31) < magSf ((f32Arg b).toNat % 2 ^ 31)) ∨
      ((f32Arg a).toNat % 2 ^ 31 = (f32Arg b).toNat % 2 ^ 31 ∧
        magSf ((f32Arg a).toNat % 2 ^ 31) = magSf ((f32Arg b).toNat % 2 ^ 31)) ∨
      ((f32Arg b).toNat % 2 ^ 31 < (f32Arg a).toNat % 2 ^ 31 ∧
        magSf ((f32Arg b).toNat % 2 ^ 31) < magSf ((f32Arg a).toNat % 2 ^ 31)) := by
    rcases Nat.lt_trichotomy ((f32Arg a).toNat % 2 ^ 31) ((f32Arg b).toNat % 2 ^ 31) with
      h | h | h
    · exact Or.inl ⟨h, magSf_lt h hb⟩
    · exact Or.inr (Or.inl ⟨h, by rw [h]⟩)
    · exact Or.inr (Or.inr ⟨h, magSf_lt h ha⟩)
  have hz : ∀ n, n ≤ 0x7f800000 →
      (n = 0 ∧ magSf n = 0) ∨ (0 < n ∧ 0 < magSf n) := fun n hn => by
    rcases Nat.eq_zero_or_pos n with h | h
    · exact Or.inl ⟨h, by rw [h, magSf_zero]⟩
    · have := magSf_lt h hn
      rw [magSf_zero] at this
      exact Or.inr ⟨h, this⟩
  have hza := hz _ ha
  have hzb := hz _ hb
  clear hz
  have hti : ∀ c : BitVec 64, (c <<< 32).toInt =
      if 2 ^ 31 ≤ (f32Arg c).toNat then ((f32Arg c).toNat : Int) * 2 ^ 32 - 2 ^ 64
      else ((f32Arg c).toNat : Int) * 2 ^ 32 := by
    intro c
    have h1 := toNat_shl32 c
    have h2 := (f32Arg c).isLt
    rw [toInt_cond, h1]
    split <;> split <;> omega
  unfold fdimfTest keySf
  rw [BitVec.slt_eq_decide, BitVec.sle_eq_decide, show (-1#64).toInt = -1 from rfl]
  simp only [BitVec.lt_def, hti a, hti b, hA', hB', Binary32.sign, signed]
  generalize magSf ((f32Arg a).toNat % 2 ^ 31) = x at *
  generalize magSf ((f32Arg b).toNat % 2 ^ 31) = y at *
  by_cases sa : 2 ^ 31 ≤ (f32Arg a).toNat <;> by_cases sb : 2 ^ 31 ≤ (f32Arg b).toNat <;>
    simp only [sa, sb, decide_true, decide_false, ite_true, ite_false] <;>
    (repeat' split) <;>
    (try simp only [decide_eq_true_eq, Bool.false_eq_true, not_false_eq_true] at *) <;>
    first | rfl | (exfalso; omega)

/-- The low half of `b ^ 0xffffffff80000000` is the negation of `b`'s. -/
theorem fdimf_f32_neg (b : BitVec 64) :
    f32Arg (b ^^^ 0xffffffff80000000#64) = Binary32.neg (f32Arg b) := by
  unfold f32Arg Binary32.neg
  rw [BitVec.setWidth_xor]
  rfl

/-- The transcription is the model's `fdim` up to quiet NaNs, zero-extended. -/
theorem fdimfImpl_agrees (a b : BitVec 64) :
    (fdimfImpl a b).toNat < 2 ^ 32 ∧
      Binary32.AgreesQNaN (Binary32.fdim (f32Arg a) (f32Arg b)) (f32Arg (fdimfImpl a b)) := by
  have hq : (0x7fc00000#64).toNat < 2 ^ 32 ∧
      Binary32.AgreesQNaN Binary32.nanBits (f32Arg 0x7fc00000#64) := by decide
  unfold fdimfImpl Binary32.fdim
  by_cases ha : fdimfNan a
  · have h := (fdimf_nan_iff a).1 ha
    simp only [ha, h, Bool.true_or, ite_true]
    exact hq
  by_cases hb : fdimfNan b
  · have h := (fdimf_nan_iff b).1 hb
    simp only [ha, hb, h, Bool.or_true, ite_true, ite_false]
    exact hq
  have ha' : Binary32.isNaN (f32Arg a) = false := by
    cases h : Binary32.isNaN (f32Arg a)
    · rfl
    · exact absurd ((fdimf_nan_iff a).2 h) ha
  have hb' : Binary32.isNaN (f32Arg b) = false := by
    cases h : Binary32.isNaN (f32Arg b)
    · rfl
    · exact absurd ((fdimf_nan_iff b).2 h) hb
  simp only [ha, hb, ha', hb', Bool.or_false, Bool.false_eq_true, ite_false]
  have hA : (f32Arg a).toNat % 2 ^ 31 ≤ 0x7f800000 := by
    have h := isNaNSf_iff_bits (f32Arg a); rw [ha'] at h; simp at h; omega
  have hB : (f32Arg b).toNat % 2 ^ 31 ≤ 0x7f800000 := by
    have h := isNaNSf_iff_bits (f32Arg b); rw [hb'] at h; simp at h; omega
  rw [fdimf_test_iff a b _ hA hB, fdimf_gt_iff _ _ hA hB]
  have hs := Addsf3.addsfImpl_agrees a (b ^^^ 0xffffffff80000000#64)
  rw [fdimf_f32_neg] at hs
  by_cases hk : keySf (f32Arg b) < keySf (f32Arg a)
  · simp only [hk, true_or, ite_true, decide_true]
    exact hs
  · have h0 : (0#64).toNat < 2 ^ 32 ∧
        Binary32.AgreesQNaN (Binary32.zeroBits false) (f32Arg 0#64) := by decide
    simp only [hk, false_or, decide_false, Bool.false_eq_true, ite_false]
    by_cases hz : (f32Arg a).toNat = 0 ∧ (f32Arg b).toNat = 2 ^ 31
    · simp only [hz, and_self, ite_true]
      have ea : f32Arg a = 0#32 := BitVec.eq_of_toNat_eq (by rw [hz.1]; rfl)
      have eb : f32Arg b = 0x80000000#32 := BitVec.eq_of_toNat_eq (by rw [hz.2]; rfl)
      rw [ea, eb] at hs
      have hv : Binary32.add 0#32 (Binary32.neg 0x80000000#32) = Binary32.zeroBits false := by
        decide
      rw [hv] at hs
      exact hs
    · simp only [hz, ite_false]
      exact h0

end Builtins.Float
