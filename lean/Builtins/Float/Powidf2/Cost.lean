import Builtins.Float.Powidf2.Impl
import Builtins.Float.Muldf3.Cost
import Builtins.Float.Divdf3.Cost

/-!
# `__powidf2`: the exact cost of every input

`powidf2CostOf a b` is the number of CUs the harness build of `__powidf2` uses on the base
`a` and the exponent `b`: its own instructions, which depend only on the bits of `n = |b|`,
plus the exact cost of each call (`Muldf3.muldf3CostOf`, `Divdf3.divdf3CostOf`) on the
values the call gets, which the loops of the transcription compute (`powidf2Trail`,
`powidf2Loop`, `Builtins/Float/Powidf2/Impl.lean`). It follows the loops: the entry (12 for
`b = 0`; else 16 and 2 more for an even `n`, or 13 and 1 more for `b < 0`), 9 own CUs per
trailing zero bit (with its squaring), 4 to leave (`b ≥ 0`) or 9 and `1 / r` (`b < 0`),
and, when bits are left past the lowest set one, 3 (resp. 2) more and the main loop: 11
own CUs per round (with its squaring) and 5 more (with its product into `r`) when the
round's bit is set. These are the per-round constants of the bound of
`Builtins/Float/Powidf2/Spec.lean` with each call at its exact cost instead of its bound.
-/

namespace Builtins.Float.Powidf2

open Ieee754.Binary64 (oneBits)

/-- The main loop's cost (`powidf2Loop`) from the power `a`, the accumulator `r` and the bits
`n` left: per round 11 own CUs and the squaring, and 5 more and the product into `r` when bit 1
of `n` is set. -/
def powidf2LoopCostOf (a r n : BitVec 64) : Nat :=
  if n ≤ 1#64 then 0
  else
    let a' := mulI a a
    11 + Muldf3.muldf3CostOf a a + (if n &&& 2#64 = 0#64 then 0 else 5 + Muldf3.muldf3CostOf r a') +
      powidf2LoopCostOf a' (if n &&& 2#64 = 0#64 then r else mulI r a') (n >>> 1)
termination_by n.toNat
decreasing_by
  simp only [BitVec.not_le] at *
  rw [BitVec.toNat_ushiftRight]
  simp only [Nat.shiftRight_eq_div_pow, Nat.pow_one]
  rw [BitVec.lt_def] at *
  simp at *
  omega

/-- From the lowest set bit of `n` (`r = a`): 4 CUs to leave (`b ≥ 0`), or 9 and `1 / r`
(`b < 0`), and, when bits are left, 3 (resp. 2) and the main loop. -/
@[irreducible] def powidf2RestCostOf (neg : Bool) (a n : BitVec 64) : Nat :=
  (if neg then 9 + Divdf3.divdf3CostOf oneBits (powidf2Loop a a n) else 4) +
    (if n < 2#64 then 0 else (if neg then 2 else 3) + powidf2LoopCostOf a a n)

/-- The trailing-zero loop's cost (`powidf2Trail`, `n ≠ 0`): 9 own CUs and the squaring per
zero bit, then `powidf2RestCostOf`. -/
def powidf2TrailCostOf (neg : Bool) (a n : BitVec 64) : Nat :=
  if n = 0#64 then 0
  else if n &&& 1#64 = 0#64 then
    9 + Muldf3.muldf3CostOf a a + powidf2TrailCostOf neg (mulI a a) (n >>> 1)
  else powidf2RestCostOf neg a n
termination_by n.toNat
decreasing_by
  rw [BitVec.toNat_ushiftRight]
  simp only [Nat.shiftRight_eq_div_pow, Nat.pow_one]
  have : n.toNat ≠ 0 := fun h => by apply ‹¬n = 0#64›; exact BitVec.eq_of_toNat_eq (by simp [h])
  omega

/-- The CUs `__powidf2` uses on the base `a` and the exponent `b` (`powidf2_cu_exact`). -/
@[irreducible] def powidf2CostOf (a : BitVec 64) (b : BitVec 32) : Nat :=
  let n : BitVec 64 := BitVec.ofNat 64 b.toInt.natAbs
  if b.toInt < 0 then 13 + (if n &&& 1#64 = 0#64 then 1 else 0) + powidf2TrailCostOf true a n
  else if n = 0#64 then 12
  else 16 + (if n &&& 1#64 = 0#64 then 2 else 0) + powidf2TrailCostOf false a n

end Builtins.Float.Powidf2
