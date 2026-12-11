import Builtins.Float.MinMax
import Builtins.Float.Adddf3.Math

/-!
# `fdim`: the transcription and its meaning

`src/float/fdim.rs`: `f64::NAN` if either operand is NaN (the NaN test of
`src/float/minmax.rs`), then `a > b` by signed comparisons of the bit patterns, as the
bytecode makes them: `b <s a` with `a` nonnegative, or `a <s b` with `b` negative; if
so `__adddf3(a, b ^ SIGN_BIT)`, else `+0`. `fdimImpl` transcribes it, with
`Adddf3.adddf3Impl` for the call. This module proves, with no reference to the
bytecode, that it is the model's `fdim` up to NaN payloads (`fdimImpl_agrees`), and a
quiet NaN where an operand is NaN (`fdimImpl_quiet`):

* `fdimTest_eq`: the comparisons pick the subtraction exactly when `tkey b < tkey a`
  (`Builtins/Float/MinMax.lean`), the min/max order, where `+0 > -0`;
* where that order and the model's `gt` differ, `a = +0` and `b = -0`
  (`zeros_of_ltMinMax`), and the subtraction is `+0` too;
* the subtraction is `sub a b` (`Adddf3.adddf3Impl_agrees`: `adddf3Impl a (b ^ SIGN_BIT)`
  agrees with `add a (neg b)`, which is `sub a b`).
-/

namespace Builtins.Float

open Ieee754.Binary64

/-- `fdim`'s comparisons after the NaN tests, the bytecode's: the subtraction `s` when
`b <s a` and `a` is nonnegative, or `a <s b` and `b` is negative, else `+0`. -/
def fdimTest (a b s : BitVec 64) : BitVec 64 :=
  if b.slt a then (if a.slt 0#64 then 0#64 else s)
  else if b.sle a then 0#64
  else if b.slt 0#64 then s else 0#64

/-- `fdim` (`src/float/fdim.rs`): `f64::NAN` if either is NaN, else `fdimTest` with
`__adddf3(a, b ^ SIGN_BIT)`. -/
def fdimImpl (a b : BitVec 64) : BitVec 64 :=
  if nanShl a then qnan else if nanShl b then qnan
  else fdimTest a b (Adddf3.adddf3Impl a (b ^^^ 0x8000000000000000#64))

theorem agrees_self (x : Bits) : AgreesNaN x x := by
  unfold AgreesNaN; split <;> simp_all

theorem agrees_nan {x : Bits} (h : isNaN x = true) : AgreesNaN nanBits x := by
  unfold AgreesNaN; rw [ite_eq_left (by decide)]; exact h

theorem sle_sval (x y : BitVec 64) : x.sle y = decide (sval x ≤ sval y) := by
  rw [BitVec.sle_eq_decide, toInt_cond x, toInt_cond y]; rfl

theorem fdimTest_eq (a b s : BitVec 64) :
    fdimTest a b s = if tkey b < tkey a then s else 0#64 := by
  have := a.isLt
  have := b.isLt
  unfold fdimTest tkey
  simp only [slt_sval, sle_sval, sval, BitVec.toNat_ofNat, Nat.zero_mod]
  repeat' split
  all_goals first | rfl | (exfalso; simp_all <;> omega)

/-- Where the min/max order puts `b` below `a` but `b < a` does not hold, `a = +0` and
`b = -0`. -/
theorem zeros_of_ltMinMax {a b : Bits} (ha : isNaN a = false) (hb : isNaN b = false)
    (h : ltMinMax b a = true) (hl : lt b a = false) : a = 0#64 ∧ b = 0x8000000000000000#64 := by
  have hA := not_nan_bits ha
  have hB := not_nan_bits hb
  have hz : ∀ n, n ≤ 0x7ff0000000000000 →
      (n = 0 ∧ magScaled n = 0) ∨ (0 < n ∧ 0 < magScaled n) := fun n hn => by
    rcases Nat.eq_zero_or_pos n with h | h
    · exact Or.inl ⟨h, by rw [h, magScaled_zero]⟩
    · have := magScaled_lt h hn
      rw [magScaled_zero] at this
      exact Or.inr ⟨h, this⟩
  have hza := hz _ hA
  have hzb := hz _ hB
  have := a.isLt
  have := b.isLt
  unfold ltMinMax at h
  rw [hl, Bool.false_or] at h
  simp only [Bool.and_eq_true, Bool.not_eq_true'] at h
  obtain ⟨⟨he, hsb⟩, hsa⟩ := h
  unfold eq at he
  rw [scaled_decode b hB, scaled_decode a hA] at he
  simp only [sign, signed, decide_eq_true_eq, decide_eq_false_iff_not] at he hsb hsa
  rw [ite_eq_left hsb, ite_eq_right hsa] at he
  try simp only [decide_eq_true_eq] at he
  constructor <;> apply BitVec.eq_of_toNat_eq <;> simp only [BitVec.toNat_ofNat] <;> omega

/-- The transcription is the model's `fdim`, up to NaN payloads. -/
theorem fdimImpl_agrees (a b : Bits) : AgreesNaN (fdim a b) (fdimImpl a b) := by
  unfold fdim fdimImpl
  simp only [nanShl_isNaN]
  cases ha : isNaN a
  · cases hb : isNaN b
    · simp only [Bool.or_self, Bool.false_eq_true, ite_false]
      rw [fdimTest_eq]
      have hi := ltMinMax_iff b a (not_nan_bits hb) (not_nan_bits ha)
      by_cases hk : tkey b < tkey a
      · rw [ite_eq_left hk]
        cases hl : lt b a
        · obtain ⟨rfl, rfl⟩ := zeros_of_ltMinMax ha hb (hi.mpr hk) hl
          have h0 := Adddf3.adddf3Impl_agrees 0#64 (0x8000000000000000#64 ^^^ 0x8000000000000000#64)
          have hv : add 0#64 (0x8000000000000000#64 ^^^ 0x8000000000000000#64) = 0#64 := by decide
          rw [hv] at h0
          have hg : gt 0#64 0x8000000000000000#64 = false := by decide
          rw [hg]
          unfold AgreesNaN at h0 ⊢
          rw [ite_eq_right (by decide)] at h0
          rw [ite_eq_right (by decide), h0]
          decide
        · have hg : gt a b = true := hl
          simp only [hg, ite_true]
          exact Adddf3.adddf3Impl_agrees a (b ^^^ 0x8000000000000000#64)
      · rw [ite_eq_right hk]
        have hg : gt a b = false := by
          cases h' : gt a b
          · rfl
          · exfalso; apply hk; apply hi.mp
            unfold ltMinMax; simp only [show lt b a = true from h', Bool.true_or]
        rw [hg]
        exact agrees_self _
    · simp only [Bool.or_true, ite_true, Bool.false_eq_true, ite_false]
      exact agrees_nan (by decide)
  · simp only [Bool.true_or, ite_true]
    exact agrees_nan (by decide)

/-- Where an operand is NaN, the result is a quiet NaN (`f64::NAN`). -/
theorem fdimImpl_quiet (a b : Bits) (h : (isNaN a || isNaN b) = true) :
    isQuietNaN (fdimImpl a b) = true := by
  unfold fdimImpl
  simp only [nanShl_isNaN]
  cases ha : isNaN a <;> cases hb : isNaN b <;> simp_all <;> decide

end Builtins.Float
