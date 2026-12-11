import Builtins.Float.Adddf3.Finite

/-!
# `__adddf3`, layer 2: the transcription is IEEE addition (proved)

`adddf3Impl_agrees`: for all bit patterns `a`, `b`,
`AgreesNaN (Binary64.add a b) (adddf3Impl a b)`: the transcription of
`src/float/adddf3.rs` (`Builtins/Float/Adddf3/Impl.lean`) returns the model's correctly
rounded sum, bit for bit (including the sign of zero), and a NaN where the model's is
NaN.

* **Special operands** (`Divdf3.decode_cases` on both; `adddf3Impl_eq` restates the
  early returns on the magnitudes `|a|`, `|b|`, the entry test
  `a_abs.wrapping_sub(1) >= inf_rep - 1` being `|a| = 0 ∨ |a| ≥ inf_rep`): a NaN operand
  gives `|x| | QUIET_BIT` (a NaN); `inf + -inf` the quiet NaN (`a ^ b = SIGN_BIT` exactly
  when the other infinity has the other sign, `xor_signBit_abs`); an infinity or a zero
  operand pattern is `infBits`/`zeroBits` of its sign (`eq_infBits`, `eq_zeroBits`), so
  `0 + 0 = a & b` is `zeroBits (sa && sb)`; the other cases return an operand unchanged,
  as the model does.
* **Finite nonzero operands**: `addFinite_eq` (`Builtins/Float/Adddf3/Finite.lean`).
-/

namespace Builtins.Float.Adddf3

open Ieee754.Binary64

/-- The entry test of the special cases on the magnitude. -/
theorem special_test (x : BitVec 64) :
    infRep - 1#64 ≤ (x &&& absMask) - 1#64 ↔
      x.toNat % 2 ^ 63 = 0 ∨ 0x7ff0000000000000 ≤ x.toNat % 2 ^ 63 := by
  rw [BitVec.le_def, BitVec.toNat_sub, BitVec.toNat_sub, Divdf3.toNat_absMask]
  have : x.toNat % 2 ^ 63 < 2 ^ 63 := Nat.mod_lt _ (by decide)
  simp only [show infRep.toNat = 0x7ff0000000000000 from rfl, show (1#64).toNat = 1 from rfl,
    Nat.reducePow] at this ⊢
  omega

theorem absMask_eq_zero' (x : BitVec 64) : x &&& absMask = 0 ↔ x.toNat % 2 ^ 63 = 0 := by
  rw [← BitVec.toNat_inj, Divdf3.toNat_absMask]; rfl

/-- The early returns, tested on the magnitudes. -/
theorem adddf3Impl_eq (a b : BitVec 64) :
    adddf3Impl a b =
      if 0x7ff0000000000000 < a.toNat % 2 ^ 63 then (a &&& absMask) ||| quietBit
      else if 0x7ff0000000000000 < b.toNat % 2 ^ 63 then (b &&& absMask) ||| quietBit
      else if a.toNat % 2 ^ 63 = 0x7ff0000000000000 then
        (if a ^^^ b = signBit then qnanRep else a)
      else if b.toNat % 2 ^ 63 = 0x7ff0000000000000 then b
      else if a.toNat % 2 ^ 63 = 0 then (if b.toNat % 2 ^ 63 = 0 then a &&& b else b)
      else if b.toNat % 2 ^ 63 = 0 then a
      else addFinite a b := by
  unfold adddf3Impl
  simp only [special_test, Divdf3.absMask_lt, Divdf3.absMask_eq, absMask_eq_zero']
  split
  · rfl
  · rename_i h
    have h1 : ¬ 0x7ff0000000000000 < a.toNat % 2 ^ 63 := by omega
    have h2 : ¬ 0x7ff0000000000000 < b.toNat % 2 ^ 63 := by omega
    have h3 : ¬ a.toNat % 2 ^ 63 = 0x7ff0000000000000 := by omega
    have h4 : ¬ b.toNat % 2 ^ 63 = 0x7ff0000000000000 := by omega
    have h5 : ¬ a.toNat % 2 ^ 63 = 0 := by omega
    have h6 : ¬ b.toNat % 2 ^ 63 = 0 := by omega
    simp only [h1, h2, h3, h4, h5, h6, ↓reduceIte]

/-- A bit pattern is its sign bit plus its magnitude. -/
theorem eq_sign_abs (x : BitVec 64) :
    x = BitVec.ofNat 64 (Ieee754.Binary64.signBit (Ieee754.Binary64.sign x) +
      x.toNat % 2 ^ 63) := by
  apply BitVec.eq_of_toNat_eq
  have := x.isLt
  rw [BitVec.toNat_ofNat]
  unfold Ieee754.Binary64.signBit Ieee754.Binary64.sign
  simp only [Nat.reducePow] at *
  by_cases h : 9223372036854775808 ≤ x.toNat
  · simp only [h, decide_true, ↓reduceIte]; omega
  · simp only [h, decide_false, Bool.false_eq_true, ↓reduceIte]; omega

theorem eq_infBits {x : BitVec 64} (h : x.toNat % 2 ^ 63 = 0x7ff0000000000000) :
    x = infBits (Ieee754.Binary64.sign x) := by
  conv => lhs; rw [eq_sign_abs x]
  rw [h]; rfl

theorem eq_zeroBits {x : BitVec 64} (h : x.toNat % 2 ^ 63 = 0) :
    x = zeroBits (Ieee754.Binary64.sign x) := by
  conv => lhs; rw [eq_sign_abs x]
  rw [h, Nat.add_zero]; rfl

/-- `a ^ b = SIGN_BIT` forces equal magnitudes. -/
theorem xor_signBit_abs {a b : BitVec 64} (h : a ^^^ b = signBit) :
    b.toNat % 2 ^ 63 = a.toNat % 2 ^ 63 := by
  have hb : b = a ^^^ signBit := by
    rw [← h, ← BitVec.xor_assoc, BitVec.xor_self, BitVec.zero_xor]
  rw [hb, BitVec.toNat_xor, Nat.xor_mod_two_pow, show signBit.toNat % 2 ^ 63 = 0 from rfl,
    Nat.xor_zero]

theorem agrees_self (x : BitVec 64) : AgreesNaN x x := by
  unfold AgreesNaN; split <;> simp_all

theorem isNaN_infBits (s : Bool) : isNaN (infBits s) = false := by cases s <;> decide

theorem isNaN_abs_quiet {x : BitVec 64} (h : 0x7ff0000000000000 < x.toNat % 2 ^ 63) :
    isNaN ((x &&& absMask) ||| quietBit) = true := by
  apply Divdf3.isNaN_or_quiet
  rw [Divdf3.toNat_absMask, Nat.mod_mod]; exact h

/-- **Layer 2 of `__adddf3`.** The transcription is the model's addition: bit for bit,
and a NaN where the model gives a NaN. -/
theorem adddf3Impl_agrees (a b : BitVec 64) : AgreesNaN (add a b) (adddf3Impl a b) := by
  rcases Divdf3.decode_cases a with ⟨hda, hA⟩ | ⟨hda, hA⟩ | ⟨hda, hA⟩ | ⟨ma, ea, hda, hA1, hA2⟩ <;>
  rcases Divdf3.decode_cases b with ⟨hdb, hB⟩ | ⟨hdb, hB⟩ | ⟨hdb, hB⟩ | ⟨mb, eb, hdb, hB1, hB2⟩
  case inr.inr.inr.inr.inr.inr =>
    rw [adddf3Impl_eq]
    simp only [show ¬ 0x7ff0000000000000 < a.toNat % 2 ^ 63 by omega,
      show ¬ 0x7ff0000000000000 < b.toNat % 2 ^ 63 by omega,
      show ¬ a.toNat % 2 ^ 63 = 0x7ff0000000000000 by omega,
      show ¬ b.toNat % 2 ^ 63 = 0x7ff0000000000000 by omega,
      show ¬ a.toNat % 2 ^ 63 = 0 by omega, show ¬ b.toNat % 2 ^ 63 = 0 by omega, ↓reduceIte]
    rw [addFinite_eq hda hdb]
    exact agrees_self _
  all_goals
    rw [adddf3Impl_eq]
    simp (disch := omega) only [ite_eq_left, ite_eq_right]
    simp only [add, hda, hdb]
  all_goals first
    | (guard_target =ₛ AgreesNaN a a; exact agrees_self a)
    | (guard_target =ₛ AgreesNaN b b; exact agrees_self b)
    | (unfold AgreesNaN; rw [ite_eq_left (by decide)]
       first | exact isNaN_abs_quiet hA | exact isNaN_abs_quiet hB)
    | (rw [← eq_infBits hB]; exact agrees_self _)
    | (by_cases hx : a ^^^ b = signBit
       · have := xor_signBit_abs hx; omega
       · rw [ite_eq_right hx, ← eq_infBits hA]; exact agrees_self _)
    | (have ha := eq_infBits hA; have hb := eq_infBits hB
       generalize Ieee754.Binary64.sign a = sa at ha ⊢
       generalize Ieee754.Binary64.sign b = sb at hb ⊢
       subst ha hb; cases sa <;> cases sb <;> decide)
    | (have ha := eq_zeroBits hA; have hb := eq_zeroBits hB
       generalize Ieee754.Binary64.sign a = sa at ha ⊢
       generalize Ieee754.Binary64.sign b = sb at hb ⊢
       subst ha hb; cases sa <;> cases sb <;> decide)

end Builtins.Float.Adddf3
