import Sbpf.VcgenTac
import Sbpf.VcSplit
import Builtins.Float.Sqrt.Spec
import Builtins.Float.Sqrt.Impl
import Builtins.Float.Sqrt.Steps
import Builtins.Generated.Code.Sqrt
import Builtins.Contains

/-!
# `sqrt`, layer 1: the spec and the annotation

`sqrtImplSpec` says that from its entry `e` the bytecode (`Builtins.Generated.Code.sqrt`, run
from slot `e = 0` of `Code.sqrt.prog`) returns `sqrtImpl r1`
(`Builtins/Float/Sqrt/Impl.lean`) within 78 CUs, writing no memory. `sqrtAnnot` cuts
every path at

* `e + 39`, the join after the normalization (the normal operand's significand at
  `e + 35 .. e + 38`, a subnormal's binary search at `e + 9 .. e + 34`): invariant
  `sqrtTail r0 r2 = sqrtImpl (entry r1)`, variant 49, the longest path from there;
* `e + 56`, after the third Newton step: `sqrtFin r0 r1 r2 = sqrtImpl (entry r1)` and the
  Karatsuba divisor `r1 & ~1` is not zero; variant 32;
* `e + 106`, the slot after the function's last `goto`, with invariant `False`, so the
  dead fall-through stops there whatever follows the function.

The divisions by the Newton iterates are never by zero, on any `h`
(`Builtins/Float/Sqrt/Steps.lean`). The entry obligation's paths through the binary
search cost at most 29 CUs to `e + 39` (four of the five steps, the first among them); the
path through all five costs 31 and is infeasible: after the first step (`x < 2^22`,
`x ≠ 0`) and the second (`x << 32 < 2^38`), `x << 48 ≥ 2^48` fails the third test, which
`bv_omega` finds. So the bound is `29 + 49 = 78`.

Each obligation is a theorem of its own (`Sbpf.VcSplit`), so that no module keeps every
path's proof at once: the entry in `Builtins/Float/Sqrt/Entry.lean`, the cut points
`e + 39` and `e + 56` in `Builtins/Float/Sqrt/Tail.lean`, `e + 106` and the assembly in
`Builtins/Float/Sqrt/Layer1.lean`. `sqrt_close` (below) closes the goals `vc_run` leaves
in each.
-/

namespace Builtins.Float

open Sbpf

/-- The code of `sqrt` is a leaf: it stays in its slots and calls nothing. -/
theorem sqrt_leaf : Generated.Code.sqrt.LeafOk := by leaf_ok

/-- `sqrtSpec` with the post `r0 = sqrtImpl r1`. -/
def sqrtImplSpec : Spec :=
  { sqrtSpec with post := fun s s' => s'.regs 0 = sqrtImpl (s.regs 1) }

def sqrtAnnot (e : Nat) : Annot Generated.Code.sqrt.prog where
  cuts := [e + 39, e + 56, e + 106]
  inv j :=
    if j = e + 39 then some fun s0 s => sqrtTail (s.regs 0) (s.regs 2) = sqrtImpl (s0.regs 1)
    else if j = e + 56 then some fun s0 s =>
      sqrtFin (s.regs 0) (s.regs 1) (s.regs 2) = sqrtImpl (s0.regs 1) ∧
        ¬ (s.regs 1 &&& 0xfffffffffffffffe#64 = 0#64)
    else if j = e + 106 then some fun _ _ => False
    else none
  variant j :=
    if j = e + 39 then some fun _ _ => 49
    else if j = e + 56 then some fun _ _ => 32
    else if j = e + 106 then some fun _ _ => 0
    else none

/-- The goals of one obligation after `vc_run`: split, canonicalize, then the Newton
steps' divisors, the specials and the normalization, the infeasible path through all five
steps of the binary search, `e + 39` to `e + 56`, and `e + 56` to the exit. -/
macro "sqrt_close" : tactic => `(tactic| (
  all_goals vcgen_split
  all_goals vcgen_destruct
  all_goals vcgen_canon
  -- the divisors of the Newton steps are never zero (`Builtins/Float/Sqrt/Steps.lean`)
  all_goals try (rename_i hz; simp only [sqrt_y0_ne, sqrt_y1_ne, sqrt_y2_ne, sqrt_den_ne] at hz; done)
  all_goals try (simp_all [sqrtImpl, sqrtNorm, sqrtNormStep, ← BitVec.not_lt]; done)
  -- the infeasible path through all five normalization steps
  all_goals try (bv_omega; done)
  -- `e + 39` to `e + 56`: the Newton steps are `sqrtTail`'s
  all_goals try (rename_i htail _ _ _; rw [← htail]; rfl)
  -- `e + 56` to the exit
  all_goals try (rename_i hslt hfin _; rw [← hfin]; simp [sqrtFin, hslt]; done)))

end Builtins.Float
