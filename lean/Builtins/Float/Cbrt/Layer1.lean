import Sbpf.VcgenTac
import Sbpf.VcSplit
import Builtins.Float.Cbrt.Spec
import Builtins.Float.Cbrt.Impl
import Builtins.Float.Cbrt.Tail
import Builtins.Float.Cbrt.Norm
import Builtins.Generated.Code.Cbrt
import Builtins.Contains

/-!
# `cbrt`, layer 1: the bytecode computes `cbrtImpl`

`cbrt_impl_local`: from its entry `e`, the bytecode (its code alone, from slot 0) returns
`cbrtImpl r1` (`Builtins/Float/Cbrt/Impl.lean`) within 142 CUs, writing no memory. `vcgen` runs every
path, cut at

* `e + 32`, the join after the normalization (a normal operand's at `e + 19 .. e + 31`, a
  subnormal's binary search at `e + 14 .. e + 18` and `e + 148 .. e + 170`): invariant
  `2^52 ≤ r2 < 2^55 ∧ cbrtTail r2 r1 r0 = cbrtImpl (entry r1)`, variant 108, the
  straight-line tail to the exit;
* `e + 79`, after the step at full width (`r3 = z`, `r2 = w·2^20`, `r1` the sign and
  exponent field): `A ≠ 0 ∧ P ≠ 0 ∧ cbrtTail1 r2 r3 r1 = cbrtImpl (entry r1)`, variant 64;
* `e + 98`, after `P` (`r2 = R`, `r3 = P`, `r4 = A`, `r5 = A²`): `P ≠ 0 ∧ cbrtTail2 … =
  cbrtImpl (entry r1)`, variant 45;
* `e + 171`, the slot after the function's last `goto`, with invariant `False`, so the
  dead fall-through stops there whatever follows the function.

The cuts keep each segment's terms small. The range of `w` in the first invariant is what
rules out a division by zero in the first segment (`cbrt64_divs_ne`,
`Builtins/Float/Cbrt/Steps.lean`) and gives the next invariant's `A ≠ 0 ∧ P ≠ 0`
(`cbrt64_AP_ne`, `Builtins/Float/Cbrt/Tail.lean`), which rule out the later ones: a normal
operand's `w` by `cbrt64_normal_range'` (`Builtins/Float/Cbrt/Norm.lean`), a subnormal one's
by `omega` on each path of the binary search. The paths `omega` refutes are the infeasible
ones of the search; of the others the costliest, through its last four steps, takes 34 CUs
to `e + 32`. So the bound is `34 + 108 = 142`.
`cbrt_impl_at` moves it to any program that holds the code.
-/

namespace Builtins.Float

open Sbpf

/-- The code of `cbrt` is a leaf: it stays in its slots and calls nothing. -/
theorem cbrt_leaf : Generated.Code.cbrt.LeafOk := by leaf_ok

/-- `cbrtSpec` with the post `r0 = cbrtImpl r1`. -/
def cbrtImplSpec : Spec :=
  { cbrtSpec with post := fun s s' => s'.regs 0 = cbrtImpl (s.regs 1) }

def cbrtAnnot (e : Nat) : Annot Generated.Code.cbrt.prog where
  cuts := [e + 32, e + 79, e + 98, e + 171]
  inv j :=
    if j = e + 32 then some fun s0 s => 4503599627370496 ≤ (s.regs 2).toNat ∧
      (s.regs 2).toNat < 36028797018963968 ∧
      cbrtTail (s.regs 2) (s.regs 1) (s.regs 0) = cbrtImpl (s0.regs 1)
    else if j = e + 79 then some fun s0 s => cbrtA1 (s.regs 2) (s.regs 3) ≠ 0#64 ∧
      cbrtP1 (s.regs 2) (s.regs 3) ≠ 0#64 ∧
      cbrtTail1 (s.regs 2) (s.regs 3) (s.regs 1) = cbrtImpl (s0.regs 1)
    else if j = e + 98 then some fun s0 s => s.regs 3 ≠ 0#64 ∧
      cbrtTail2 (s.regs 1) (s.regs 2) (s.regs 3) (s.regs 4) (s.regs 5) = cbrtImpl (s0.regs 1)
    else if j = e + 171 then some fun _ _ => False
    else none
  variant j :=
    if j = e + 32 then some fun _ _ => 108
    else if j = e + 79 then some fun _ _ => 64
    else if j = e + 98 then some fun _ _ => 45
    else if j = e + 171 then some fun _ _ => 0
    else none

/-- A Newton divisor of the first segment is zero: refuted by the range of `w`. -/
macro "cbrt_div64" : tactic => `(tactic| (
  guard_target = False
  rename_i hz h1 h2 _
  have hd := cbrt64_divs_ne _ h1 h2
  simp only [cbrtStep64, cbrtDiv3, cbrtNewton] at hd
  try simp at hd
  first | (with_reducible exact absurd hz hd.1) | (with_reducible exact absurd hz hd.2.1) | (with_reducible exact absurd hz hd.2.2.1) | (with_reducible exact absurd hz hd.2.2.2)))

/-- `A` or `P` at the end of the first segment is zero: refuted by the range of `w`. -/
macro "cbrt_ap64" : tactic => `(tactic| (
  guard_target = False
  rename_i hz h1 h2 _
  have hd := cbrt64_AP_ne _ h1 h2
  simp only [cbrtZ, cbrtStep64, cbrtDiv3, cbrtNewton] at hd
  try simp at hd
  first | (with_reducible exact absurd hz hd.1) | (with_reducible exact absurd hz hd.2)))

-- One obligation per theorem (`Sbpf.VcSplit`), one at a time, to bound the memory.
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 4000000

/-- The entry to the join `e + 32`: the normal operand, the subnormal binary search, the
special operands. -/
theorem cbrt_vc_entry :
    EntryVC Generated.Code.cbrt.prog 0 cbrtImplSpec (cbrtAnnot 0) := by
  vc_run [cbrtImplSpec, cbrtSpec, cbrtAnnot]
  all_goals vcgen_split
  all_goals vcgen_destruct
  all_goals vcgen_canon
  -- a subnormal operand: `w` in range
  all_goals try (simp only [BitVec.lt_def, BitVec.le_def, BitVec.toNat_eq, BitVec.toNat_shiftLeft,
    BitVec.toNat_and, BitVec.toNat_ofNat, BitVec.toNat_ushiftRight, BitVec.toNat_add, cbrt64_mask52,
    Nat.shiftLeft_eq, Nat.reducePow, Nat.reduceMod] at *; omega)
  -- the join after a subnormal operand, and the special operands
  all_goals try (guard_target = _ = cbrtImpl _
                 simp_all [cbrtImpl, cbrtNorm, cbrtNorm5, ← BitVec.not_lt]; done)
  -- a normal operand: `w` in range, and the join
  all_goals (rename_i hc
             first
               | exact (cbrt64_normal_range' _ hc).1
               | exact (cbrt64_normal_range' _ hc).2
               | rw [cbrtImpl, ite_eq_left hc, cbrtW, cbrtQ, cbrtShift])

/-- The join `e + 32` to `e + 79`: the Newton steps and the step at full width. -/
theorem cbrt_vc_32 : CutVC Generated.Code.cbrt.prog 0 cbrtImplSpec (cbrtAnnot 0)
    (0 + 32) := by
  vc_run [cbrtImplSpec, cbrtSpec, cbrtAnnot]
  all_goals vcgen_split
  all_goals vcgen_destruct
  all_goals vcgen_canon
  all_goals try cbrt_div64
  all_goals try cbrt_ap64
  all_goals (rename_i _ _ ht
             rw [← ht]; simp [cbrtTail, cbrtZ, cbrtNewton, cbrtStep64, cbrtDiv3])

/-- `e + 79` to `e + 98`: `A`, `R` and `P`. -/
theorem cbrt_vc_79 : CutVC Generated.Code.cbrt.prog 0 cbrtImplSpec (cbrtAnnot 0)
    (0 + 79) := by
  vc_run [cbrtImplSpec, cbrtSpec, cbrtAnnot]
  all_goals vcgen_split
  all_goals vcgen_destruct
  all_goals vcgen_canon
  all_goals try (guard_target = False; rename_i hz hA hP ht
                 exact absurd hz (by simpa only [cbrtA1] using hA))
  all_goals try (guard_target = False; rename_i hz hA hP ht
                 exact absurd hz (by simpa only [cbrtP1, cbrtA1] using hP))
  all_goals (rename_i _ _ ht; rw [← ht]; simp only [cbrtTail1, cbrtA1])

/-- `e + 98` to the exit: `B`, the final test and the packing. -/
theorem cbrt_vc_98 : CutVC Generated.Code.cbrt.prog 0 cbrtImplSpec (cbrtAnnot 0)
    (0 + 98) := by
  vc_run [cbrtImplSpec, cbrtSpec, cbrtAnnot]
  all_goals vcgen_split
  all_goals vcgen_destruct
  all_goals vcgen_canon
  all_goals try (guard_target = False; rename_i hz hP ht; exact absurd hz hP)
  all_goals (rename_i _ ht; rw [← ht]; simp only [cbrtTail2])

/-- The cut point after the function, past its last `goto` (`e + 171`): its invariant is
`False`, so that the symbolic run of the `goto`'s dead fall-through stops there instead of
executing the next function. -/
theorem cbrt_vc_171 : CutVC Generated.Code.cbrt.prog 0 cbrtImplSpec (cbrtAnnot 0)
    (0 + 171) := by
  intro s0 _ _ s hinv
  simp [Annot.invAt, cbrtAnnot] at hinv

/-- Layer 1: the bytecode computes `cbrtImpl r1` within 142 CUs. -/
theorem cbrt_impl_local : Satisfies Generated.Code.cbrt.prog 0 cbrtImplSpec :=
  vcgen_sound_split (by simp only [Sbpf.CutsAnnotated, cbrtAnnot]; decide) @cbrt_vc_entry
    ⟨@cbrt_vc_32, @cbrt_vc_79, @cbrt_vc_98, @cbrt_vc_171⟩

/-- Layer 1, wherever a program holds the code. -/
theorem cbrt_impl_at (p : Program) (e : Nat) (h : Contains p e Generated.Code.cbrt) :
    Satisfies p e cbrtImplSpec :=
  cbrt_impl_local.at_leaf cbrt_leaf h (by pc_free)

end Builtins.Float
