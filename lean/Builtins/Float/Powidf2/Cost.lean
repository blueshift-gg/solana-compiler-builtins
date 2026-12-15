import Builtins.Float.Powidf2.Impl
import Builtins.Float.Muldf3.Cost
import Builtins.Float.Divdf3.Cost

/-!
# `__powidf2`: the exact cost of every input

`powidf2CostOf a b` is the number of CUs the harness build of `__powidf2` uses on the base
`a` and the exponent `b`: its own instructions, which depend only on the bits of `n = |b|`,
plus the exact cost of each call (`Muldf3.muldf3CostOf`, `Divdf3.divdf3CostOf`) on the
values the call gets, which the loops of the transcription compute
(`Builtins/Float/Powidf2/Impl.lean`). It follows the loops (slots relative to the entry `e`,
`Builtins/Float/Powidf2/Annot.lean`):

* the entry: 12 CUs for `b = 0`; for `b > 0`, 15 to the parity test's target, and 1 more to
  the trailing-zero loop (`e + 17`) for an even `n` (an odd one goes to `e + 25`); for
  `b < 0`, 14 to `e + 49` or `e + 57`;
* a round of the trailing-zero loop (`powidf2TrailCostOf`): 8 own CUs and the squaring;
* the lowest set bit (`powidf2RestCostOf`): if no bit is left, 3 CUs to return `a`
  (`b > 0`) or 7 and `1 / a` (`b < 0`), else 2 to the main loop;
* a round of the main loop (`powidf2LoopCostOf`): 7 own CUs and the squaring for a zero bit;
  for a set bit 7 more and the product into `r`, then to the next round 1 more (`b > 0`,
  a `goto`) or none (`b < 0`), or to return `r`, 2 (`b > 0`) or 6 and `1 / r` (`b < 0`).

The loops' `32 < k` stops are never reached (`n < 2^32`); they cost `0`.
-/

namespace Builtins.Float.Powidf2

open Ieee754.Binary64 (oneBits)

/-- The main loop's cost (`powidf2Loop`). -/
def powidf2LoopCostOf (neg : Bool) (a r n : BitVec 64) (k : Nat) : Nat :=
  if 32 < k then 0
  else
    7 + Muldf3.muldf3CostOf a a +
      (if n &&& powidf2Mask k = 0#64 then powidf2LoopCostOf neg (mulI a a) r n (k + 1)
       else 7 + Muldf3.muldf3CostOf r (mulI a a) +
         (if n < powidf2Mask (k + 1) then
            (if neg then 6 + Divdf3.divdf3CostOf oneBits (mulI r (mulI a a)) else 2)
          else (if neg then 0 else 1) +
            powidf2LoopCostOf neg (mulI a a) (mulI r (mulI a a)) n (k + 1)))
termination_by 33 - k

/-- From the lowest set bit (`powidf2Rest`). -/
@[irreducible] def powidf2RestCostOf (neg : Bool) (a n : BitVec 64) (k : Nat) : Nat :=
  if n < powidf2Mask k then (if neg then 7 + Divdf3.divdf3CostOf oneBits a else 3)
  else 2 + powidf2LoopCostOf neg a a n k

/-- The trailing-zero loop's cost (`powidf2Trail`). -/
def powidf2TrailCostOf (neg : Bool) (a n : BitVec 64) (k : Nat) : Nat :=
  if 32 < k then 0
  else
    8 + Muldf3.muldf3CostOf a a +
      (if n &&& powidf2Mask k = 0#64 then powidf2TrailCostOf neg (mulI a a) n (k + 1)
       else powidf2RestCostOf neg (mulI a a) n (k + 1))
termination_by 33 - k

/-- The CUs `__powidf2` uses on the base `a` and the exponent `b` (`powidf2_cu_exact`). -/
@[irreducible] def powidf2CostOf (a : BitVec 64) (b : BitVec 32) : Nat :=
  let n : BitVec 64 := BitVec.ofNat 64 b.toInt.natAbs
  if b.toInt < 0 then
    14 + (if n &&& 1#64 = 0#64 then powidf2TrailCostOf true a n 1
      else powidf2RestCostOf true a n 1)
  else if n = 0#64 then 12
  else 15 + (if n &&& 1#64 = 0#64 then 1 + powidf2TrailCostOf false a n 1
    else powidf2RestCostOf false a n 1)

/-! ## One round at a time -/

theorem powidf2LoopCostOf_step {neg : Bool} {a r n : BitVec 64} {k : Nat} (hk : k ≤ 32) :
    powidf2LoopCostOf neg a r n k =
      7 + Muldf3.muldf3CostOf a a +
        (if n &&& powidf2Mask k = 0#64 then powidf2LoopCostOf neg (mulI a a) r n (k + 1)
         else 7 + Muldf3.muldf3CostOf r (mulI a a) +
           (if n < powidf2Mask (k + 1) then
              (if neg then 6 + Divdf3.divdf3CostOf oneBits (mulI r (mulI a a)) else 2)
            else (if neg then 0 else 1) +
              powidf2LoopCostOf neg (mulI a a) (mulI r (mulI a a)) n (k + 1))) := by
  rw [powidf2LoopCostOf]; simp only [show ¬ 32 < k by omega, ite_false]

theorem powidf2TrailCostOf_step {neg : Bool} {a n : BitVec 64} {k : Nat} (hk : k ≤ 32) :
    powidf2TrailCostOf neg a n k =
      8 + Muldf3.muldf3CostOf a a +
        (if n &&& powidf2Mask k = 0#64 then powidf2TrailCostOf neg (mulI a a) n (k + 1)
         else powidf2RestCostOf neg (mulI a a) n (k + 1)) := by
  rw [powidf2TrailCostOf]; simp only [show ¬ 32 < k by omega, ite_false]

end Builtins.Float.Powidf2
