import Sbpf.VcgenTac
import Sbpf.VcSplit
import Builtins.Float.Sqrtf.Spec
import Builtins.Float.Sqrtf.Impl
import Builtins.Float.Sqrt.Steps
import Builtins.Generated.Code.Sqrtf
import Builtins.Contains

/-!
# `sqrtf`, layer 1: the spec and the annotation

`sqrtfImplSpec` says that from its entry `e` the bytecode returns `sqrtfImpl r1`
(`Builtins/Float/Sqrtf/Impl.lean`) within 60 CUs, writing no memory. `sqrtfAnnot` cuts
every path at

* `e + 40`, the join after the normalization (a normal operand's significand at
  `e + 34 .. e + 39`, a subnormal's binary search at `e + 11 .. e + 33`): invariant
  `sqrtfTail r1 r0 = sqrtfImpl (entry r1)`, variant 31, the longest path from there (the
  one without the correction, which runs `r3 = 0`);
* `e + 85`, the slot after the function's last `goto`, with invariant `False`, so the
  dead fall-through stops there whatever follows the function.

The divisions by the Newton iterates are never by zero (`Builtins/Float/Sqrt/Steps.lean`,
shared with `sqrt`). The binary search costs at most 29 CUs to `e + 40` on a feasible path
(three of the four steps); the path through all four costs 31 and is infeasible (after
the steps by 16 and 8, `m << 53 ≥ 2^53` fails the test of the step by 4), which `bv_omega`
finds. So the bound is `29 + 31 = 60`.

Each obligation is a theorem of its own (`Sbpf.VcSplit`), so that no module keeps every
path's proof at once: the entry in `Builtins/Float/Sqrtf/Entry.lean`, the cut point
`e + 40` in `Builtins/Float/Sqrtf/Join.lean`, `e + 85` and the assembly in
`Builtins/Float/Sqrtf/Layer1.lean`. `sqrtf_close` (below) closes the goals `vc_run`
leaves in each.
-/

namespace Builtins.Float

open Sbpf

/-- The code of `sqrtf` is a leaf: it stays in its slots and calls nothing. -/
theorem sqrtf_leaf : Generated.Code.sqrtf.LeafOk := by leaf_ok

/-- `sqrtfSpec` with the post `r0 = sqrtfImpl r1`. -/
def sqrtfImplSpec : Spec :=
  { sqrtfSpec with post := fun s s' => s'.regs 0 = sqrtfImpl (s.regs 1) }

def sqrtfAnnot (e : Nat) : Annot Generated.Code.sqrtf.prog where
  cuts := [e + 40, e + 85]
  inv j :=
    if j = e + 40 then some fun s0 s => sqrtfTail (s.regs 1) (s.regs 0) = sqrtfImpl (s0.regs 1)
    else if j = e + 85 then some fun _ _ => False
    else none
  variant j :=
    if j = e + 40 then some fun _ _ => 31
    else if j = e + 85 then some fun _ _ => 0
    else none

/-- The goals of one obligation after `vc_run`: split, canonicalize, then the Newton
steps' divisors, the specials and the normalization, the infeasible path through all four
steps of the binary search, `e + 40` to the exit, and the NaN operands. -/
macro "sqrtf_close" : tactic => `(tactic| (
  all_goals vcgen_split
  all_goals vcgen_destruct
  all_goals vcgen_canon
  all_goals try (rename_i hz; simp only [sqrt_y0_ne, sqrt_y1_ne, sqrt_y2_ne] at hz; done)
  all_goals try (simp_all [sqrtfImpl, sqrtfNorm, sqrtNormStep, ← BitVec.not_lt]; done)
  all_goals try (bv_omega; done)
  -- `e + 40` to the exit, with and without the correction
  all_goals try (rename_i htail _ _ _ hc; rw [← htail]; simp [sqrtfTail, sqrtNewtonBV, hc]; done)
  all_goals try
    (rename_i htail _ _ _ hc; rw [← htail]; simp [sqrtfTail, sqrtNewtonBV, BitVec.not_lt.mpr hc])
  -- the NaN operands: quieted, or (`E & 0xff ≠ 0xff`: negative) the quiet NaN
  all_goals (simp only [sqrtfImpl, sqrtf_mask8]; simp_all [← BitVec.not_lt])))

end Builtins.Float
