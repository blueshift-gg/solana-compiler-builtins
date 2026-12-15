import Builtins.Float.Divsf3.Annot
import Builtins.Float.Divsf3.Norm

/-! # `__divsf3`, layer 1: the operand fields as `omega` reads them -/

namespace Builtins.Float.Divsf3

/-- The operand fields, as `omega` reads them: the exponent field in place is a multiple of
`2^23` up to `255 · 2^23`, the significand with its implicit bit is in `[2^23, 2^24)`. -/
theorem fields (x : BitVec 64) :
    (x &&& 0x7f800000#64).toNat % 2 ^ 23 = 0 ∧ (x &&& 0x7f800000#64).toNat ≤ 0x7f800000 ∧
    2 ^ 23 ≤ ((x &&& 0x7fffff#64) ||| 0x800000#64).toNat ∧
    ((x &&& 0x7fffff#64) ||| 0x800000#64).toNat < 2 ^ 24 := by
  have h1 := toNat_expMask x
  have h2 := toNat_sig x
  unfold sig at h2
  have : x.toNat % 2 ^ 31 / 2 ^ 23 < 2 ^ 8 :=
    (Nat.div_lt_iff_lt_mul (Nat.two_pow_pos _)).2 (Nat.mod_lt _ (Nat.two_pow_pos _))
  have := Nat.mod_lt x.toNat (Nat.two_pow_pos 23)
  refine ⟨?_, ?_, ?_, ?_⟩ <;> omega

end Builtins.Float.Divsf3
