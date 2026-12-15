import Sbpf.VcgenTac
import Sbpf.VcSplit
import Builtins.Float.Cbrtf.Spec
import Builtins.Float.Cbrtf.Impl
import Builtins.Float.Cbrtf.Steps
import Builtins.Float.Cbrtf.Norm
import Builtins.Generated.Code.Cbrtf
import Builtins.Contains

/-!
# `cbrtf`, layer 1: the spec and the annotation

`cbrtfImplSpec` says that from its entry `e` the bytecode returns `cbrtfImpl r1`
(`Builtins/Float/Cbrtf/Impl.lean`) within 75 CUs, writing no memory. `cbrtfAnnot` cuts
every path at

* `e + 42`, the join after the normalization (a normal operand's at `e + 29 .. e + 41`, a
  subnormal's binary search at `e + 11 .. e + 28`): invariant
  `2^39 ≤ r2 < 2^42 ∧ cbrtfTail r2 r0 r1 = cbrtfImpl (entry r1)`, variant 48, the
  straight-line tail to the exit;
* `e + 97`, the slot after the function's last `goto`, with invariant `False`, so the
  dead fall-through stops there whatever follows the function.

The range of `w = r2` in the invariant is what rules out a division by zero in the tail
(`cbrtf_divs_ne`, `Builtins/Float/Cbrtf/Steps.lean`): a normal operand's `w` by
`cbrtf_normal_range'` (`Builtins/Float/Cbrtf/Norm.lean`), a subnormal one's by `omega` on
each path of the binary search. Every path is feasible, and the costliest, through all
three steps of the search, takes 27 CUs to `e + 42`. So the bound is `27 + 48 = 75`.

Each obligation is a theorem of its own (`Sbpf.VcSplit`), so that no module keeps every
path's proof at once: the entry in `Builtins/Float/Cbrtf/Entry.lean`, the cut point
`e + 42` in `Builtins/Float/Cbrtf/Join.lean`, `e + 97` and the assembly in
`Builtins/Float/Cbrtf/Layer1.lean`. `cbrtf_close` (below) closes the goals `vc_run`
leaves in either.
-/

namespace Builtins.Float

open Sbpf

/-- The code of `cbrtf` is a leaf: it stays in its slots and calls nothing. -/
theorem cbrtf_leaf : Generated.Code.cbrtf.LeafOk := by leaf_ok

/-- `cbrtfSpec` with the post `r0 = cbrtfImpl r1`. -/
def cbrtfImplSpec : Spec :=
  { cbrtfSpec with post := fun s s' => s'.regs 0 = cbrtfImpl (s.regs 1) }

def cbrtfAnnot (e : Nat) : Annot Generated.Code.cbrtf.prog where
  cuts := [e + 42, e + 97]
  inv j :=
    if j = e + 42 then some fun s0 s => 549755813888 ≤ (s.regs 2).toNat ∧
      (s.regs 2).toNat < 4398046511104 ∧
      cbrtfTail (s.regs 2) (s.regs 0) (s.regs 1) = cbrtfImpl (s0.regs 1)
    else if j = e + 97 then some fun _ _ => False
    else none
  variant j :=
    if j = e + 42 then some fun _ _ => 48
    else if j = e + 97 then some fun _ _ => 0
    else none

/-- A divisor of the tail (the `udiv`s at `e + 48`, `e + 58`, `e + 65`, `e + 73`) is zero: refuted
by the range of `w` in the invariant at `e + 42`. -/
macro "cbrtf_div" : tactic => `(tactic| (
  guard_target = False
  rename_i hz h1 h2 _
  have hd := cbrtf_divs_ne _ h1 h2
  simp only [cbrtfStep, cbrtfY0, cbrtfNewton] at hd
  try simp at hd
  first | (with_reducible exact absurd hz hd.1) | (with_reducible exact absurd hz hd.2.1) | (with_reducible exact absurd hz hd.2.2.1) | (with_reducible exact absurd hz hd.2.2.2)))

/-- The goals of one obligation after `vc_run`: split, canonicalize, then the tail's
divisors, the tail from `e + 42`, a normal operand's range and join, a subnormal operand's
range, and the join after a subnormal operand and the special operands. -/
macro "cbrtf_close" : tactic => `(tactic| (
  all_goals vcgen_split
  all_goals vcgen_destruct
  all_goals vcgen_canon
  -- the tail's divisors
  all_goals try cbrtf_div
  -- `e + 42` to the exit
  all_goals try (rename_i _ _ htail; rw [← htail]; simp [cbrtfTail, cbrtfNewton, cbrtfStep, cbrtfY0]; done)
  -- a normal operand: `w` in range, and the join
  all_goals try (rename_i hc; with_reducible exact (cbrtf_normal_range' _ hc).1)
  all_goals try (rename_i hc; with_reducible exact (cbrtf_normal_range' _ hc).2)
  all_goals try (rename_i hc; rw [cbrtfImpl, ite_eq_left hc, cbrtfW, cbrtfQ, cbrtfShift]; done)
  -- a subnormal operand: `w` in range
  all_goals try (simp only [BitVec.lt_def, BitVec.le_def, BitVec.toNat_eq, BitVec.toNat_shiftLeft, BitVec.toNat_and,
    BitVec.toNat_ofNat, cbrtf_mask, Nat.shiftLeft_eq, Nat.reducePow, Nat.reduceMod] at *; omega)
  -- the join after a subnormal operand, and the special operands
  all_goals try (simp_all [cbrtfImpl, cbrtfNorm, ← BitVec.not_lt]; done)))

end Builtins.Float
