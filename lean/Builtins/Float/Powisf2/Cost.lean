import Builtins.Float.Powisf2.Impl
import Builtins.Float.Mulsf3.Cost
import Builtins.Float.Divsf3.Cost

/-!
# `__powisf2`: the exact cost of every input

`powisf2CostOf a b` is the number of CUs the harness build of `__powisf2` uses on the base
`a` and the exponent `b`: its own instructions, which depend only on the bits of
`n = |b|`, plus the exact cost of each call (`Mulsf3.mulsf3CostOf`, `Divsf3.divsf3CostOf`)
on the values the call gets, which the loops of the transcription compute
(`Builtins/Float/Powisf2/Impl.lean`). It follows the loops (slots relative to the entry `e`,
`Builtins/Float/Powisf2/Annot.lean`):

* the entry: 12 CUs for `b = 0`, else 14 to the parity test's target, `e + 14` or `e + 21`
  (`b > 0`), `e + 45` or `e + 52` (`b < 0`);
* a round of the trailing-zero loop (`powisfTrailCostOf`): 7 own CUs and the squaring;
* the lowest set bit (`powisfRestCostOf`): if no bit is left, 10 CUs to return `a`
  (zero-extended, quieted, `b > 0`) or 8 and `1 / a` (`b < 0`), else 2 (`b > 0`) or 6
  (`b < 0`) to the main loop;
* a round of the main loop (`powisfLoopCostOf`): 7 own CUs and the squaring for a zero bit;
  for a set bit 4 more and the product into `r`, then 4 more to the next round, or to
  return `r`, 5 (`b > 0`) or 8 and `1 / r` (`b < 0`).

The loops' `32 < k` stops are never reached (`n < 2^32`); they cost `0`.
-/

namespace Builtins.Float.Powisf2

open Ieee754.Binary32 (oneBits)

/-- The main loop's cost (`powisfLoop`). -/
def powisfLoopCostOf (neg : Bool) (a r n : BitVec 64) (k : Nat) : Nat :=
  if 32 < k then 0
  else
    7 + Mulsf3.mulsf3CostOf a a +
      (if n &&& powisfMask k = 0#64 then powisfLoopCostOf neg (mulI a a) r n (k + 1)
       else 4 + Mulsf3.mulsf3CostOf r (mulI a a) +
         (if n < powisfMask (k + 1) then
            (if neg then 8 + Divsf3.divsf3CostOf oneReg (mulI r (mulI a a)) else 5)
          else 4 + powisfLoopCostOf neg (mulI a a) (mulI r (mulI a a)) n (k + 1)))
termination_by 33 - k

/-- From the lowest set bit (`powisfRest`). -/
@[irreducible] def powisfRestCostOf (neg : Bool) (a n : BitVec 64) (k : Nat) : Nat :=
  if n < powisfMask k then (if neg then 8 + Divsf3.divsf3CostOf oneReg a else 10)
  else (if neg then 6 else 2) + powisfLoopCostOf neg a a n k

/-- The trailing-zero loop's cost (`powisfTrail`). -/
def powisfTrailCostOf (neg : Bool) (a n : BitVec 64) (k : Nat) : Nat :=
  if 32 < k then 0
  else
    7 + Mulsf3.mulsf3CostOf a a +
      (if n &&& powisfMask k = 0#64 then powisfTrailCostOf neg (mulI a a) n (k + 1)
       else powisfRestCostOf neg (mulI a a) n (k + 1))
termination_by 33 - k

/-- The CUs `__powisf2` uses on the base `a` and the exponent `b` (`powisf2_cu_exact`). -/
@[irreducible] def powisf2CostOf (a : BitVec 64) (b : BitVec 32) : Nat :=
  let n : BitVec 64 := BitVec.ofNat 64 b.toInt.natAbs
  if b.toInt < 0 then
    14 + (if n &&& 1#64 = 0#64 then powisfTrailCostOf true a n 1 else powisfRestCostOf true a n 1)
  else if n = 0#64 then 12
  else 14 + (if n &&& 1#64 = 0#64 then powisfTrailCostOf false a n 1
    else powisfRestCostOf false a n 1)

/-! ## One round at a time -/

theorem powisfLoopCostOf_step {neg : Bool} {a r n : BitVec 64} {k : Nat} (hk : k ≤ 32) :
    powisfLoopCostOf neg a r n k =
      7 + Mulsf3.mulsf3CostOf a a +
        (if n &&& powisfMask k = 0#64 then powisfLoopCostOf neg (mulI a a) r n (k + 1)
         else 4 + Mulsf3.mulsf3CostOf r (mulI a a) +
           (if n < powisfMask (k + 1) then
              (if neg then 8 + Divsf3.divsf3CostOf oneReg (mulI r (mulI a a)) else 5)
            else 4 + powisfLoopCostOf neg (mulI a a) (mulI r (mulI a a)) n (k + 1))) := by
  rw [powisfLoopCostOf]; simp only [show ¬ 32 < k by omega, ite_false]

theorem powisfTrailCostOf_step {neg : Bool} {a n : BitVec 64} {k : Nat} (hk : k ≤ 32) :
    powisfTrailCostOf neg a n k =
      7 + Mulsf3.mulsf3CostOf a a +
        (if n &&& powisfMask k = 0#64 then powisfTrailCostOf neg (mulI a a) n (k + 1)
         else powisfRestCostOf neg (mulI a a) n (k + 1)) := by
  rw [powisfTrailCostOf]; simp only [show ¬ 32 < k by omega, ite_false]

end Builtins.Float.Powisf2
