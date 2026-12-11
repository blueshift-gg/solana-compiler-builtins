import Sbpf.VcgenTac
import Sbpf.VcSplit
import Builtins.Generated.Code.Mulsf3
import Builtins.Contains
import Builtins.Float.Mulsf3.Spec
import Builtins.Float.Mulsf3.Impl
import Builtins.Float.Muldf3.Simp
import Builtins.Float.Mulsf3.Bits

/-!
# `__mulsf3`, layer 1: the spec and the annotation

`mulsf3ImplSpec`: the bytecode of `__mulsf3` returns `mulsf3Impl r1 r2`
(`Builtins/Float/Mulsf3/Impl.lean`) within 89 CUs, writing no memory. `mulsf3_impl`
(`Builtins/Float/Mulsf3/Layer1.lean`) proves it with `vcgen_sound_split`, one theorem per
obligation (`Builtins/Float/Mulsf3/{Entry,Norm}.lean`). The cut points:

* `e + 40`, the special operands' block (`±0`, subnormal, `±∞`, NaN), which both exponent
  tests jump to: invariant `mulsfSpecial r1 r2 = mulsf3Impl (entry r1) (entry r2)` and one
  of the tests (`mulsfE1`) above 253, variant 79 (the entry reaches it in at most 10 CUs);
* `e + 99`, before the binary search that normalizes a subnormal operand's fraction `m`
  (`r4`): invariant `mulsfFrom99 r4 r2 r1 r5 r3 = mulsf3Impl (entry r1) (entry r2)` and
  `0 < r4 < 2^23`, variant 47;
* `e + 117`, the join after it: invariant
  `mulsfFrom117 r4 r5 r1 r3 = mulsf3Impl (entry r1) (entry r2)`, variant 31, the longest
  path from there (a subnormal result whose shifted-out bits are zero);
* `e + 161`, the slot after the function's last `goto`, with invariant `False`, so the dead
  fall-through stops there whatever follows the function.

The bound: the longest path from the entry to `e + 99` costs 42 CUs (the second operand
subnormal: both exponent tests, 10 CUs to `e + 40`, then every special-value test); the
search costs at most 16 on a feasible path (the steps by 16, 4, 2 and 1). The path through all five steps costs 18 and
is infeasible: after the step by 16, `0 < m ≤ 0xff` gives `m << 16 > 0xffff`, so the step
by 8 is skipped. So the bound is `42 + 16 + 31 = 89`. That `m` is nonzero (and below
`2^23`) is the invariant at `e + 99`: from the entry, `m` is the fraction of `a` when `a`'s
exponent field is zero (and `a` is not `±0`), else of `b`, which is then subnormal (`a` is
normal, so the exponent test that failed is `b`'s, the disjunct of `e + 40`'s invariant,
and `b` is neither `±0`, `±∞` nor NaN); `mulsf_toNat_*` (`Builtins/Float/Mulsf3/Bits.lean`)
turn the masks into `Nat` arithmetic for `omega`.

The obligations execute their paths with `mulsf_exec`, the `simp` of `vc_run` with
`__muldf3`'s simprocs (`Builtins/Float/Muldf3/Simp.lean`): a `goto` without its
fall-through, and shifts by a register kept as `Muldf3.shl`/`Muldf3.shr`.
-/

namespace Builtins.Float

open Sbpf

/-- `mulsf3Spec` with the post `r0 = mulsf3Impl r1 r2`. -/
def mulsf3ImplSpec : Spec :=
  { mulsf3Spec with post := fun s s' => s'.regs 0 = mulsf3Impl (s.regs 1) (s.regs 2) }

/-- The biased exponent minus one of the `f32` in the low half of `x`, as the bytecode
computes it (`e + 0 .. e + 3`, `e + 5 .. e + 8`), and as `simp` normalizes it
(`Sbpf.and_mask8`). -/
def mulsfE1 (x : BitVec 64) : BitVec 64 :=
  ((x >>> 23).setWidth 8).setWidth 64 + 0xffffffffffffffff#64

def mulsf3Annot (e : Nat) : Annot Generated.Code.mulsf3.prog where
  cuts := [e + 40, e + 99, e + 117, e + 161]
  inv j :=
    if j = e + 40 then some fun s0 s =>
      mulsfSpecial (s.regs 1) (s.regs 2) = mulsf3Impl (s0.regs 1) (s0.regs 2) ∧
        (0xfd#64 < mulsfE1 (s.regs 1) ∨ 0xfd#64 < mulsfE1 (s.regs 2))
    else if j = e + 99 then some fun s0 s =>
      mulsfFrom99 (s.regs 4) (s.regs 2) (s.regs 1) (s.regs 5) (s.regs 3) =
          mulsf3Impl (s0.regs 1) (s0.regs 2) ∧
        s.regs 4 ≠ 0#64 ∧ s.regs 4 < 0x800000#64
    else if j = e + 117 then some fun s0 s =>
      mulsfFrom117 (s.regs 4) (s.regs 5) (s.regs 1) (s.regs 3) =
        mulsf3Impl (s0.regs 1) (s0.regs 2)
    else if j = e + 161 then some fun _ _ => False
    else none
  variant j :=
    if j = e + 40 then some fun _ _ => 79
    else if j = e + 99 then some fun _ _ => 47
    else if j = e + 117 then some fun _ _ => 31
    else if j = e + 161 then some fun _ _ => 0
    else none

syntax (name := mulsfExec) "mulsf_exec" (" [" Lean.Parser.Tactic.simpArg,* "]")? : tactic

macro_rules
  | `(tactic| mulsf_exec $[[$args,*]]?) => do
    let args := args.map (·.getElems) |>.getD #[]
    `(tactic| (
      set_option linter.unusedSimpArgs false in
      set_option maxRecDepth 100000 in
      simp (config := { maxSteps := 4000000 }) [
        Sbpf.reduceFinValLit, Sbpf.reduceInt32ToUInt32, Sbpf.reduceClosedGetD, Sbpf.wpStep_succ, Sbpf.wpBody, Sbpf.wpSys,
        Sbpf.syscallOfHash, Sbpf.Syscall.cost, Sbpf.sysPre, Sbpf.sysPost, Sbpf.memOpCost,
        Sbpf.memOpBaseCost, Sbpf.cpiBytesPerUnit, Sbpf.syscallBaseCost, Sbpf.SysWrites,
        Sbpf.nonoverlapping, Sbpf.wpNext, Sbpf.wpCall, Sbpf.wpInsn,
        Sbpf.reduceDecode, Sbpf.Annot.invAt, Sbpf.Annot.varAt,
        Sbpf.cutState, Sbpf.contState, Sbpf.retState, Sbpf.enterState, Sbpf.callFrame,
        Sbpf.State.setReg_regsOf, Sbpf.regsOf_0, Sbpf.regsOf_1, Sbpf.regsOf_2, Sbpf.regsOf_3, Sbpf.regsOf_4, Sbpf.regsOf_5, Sbpf.regsOf_6, Sbpf.regsOf_7, Sbpf.regsOf_8, Sbpf.regsOf_9, Sbpf.regsOf_10,
        Sbpf.State.reg_0, Sbpf.State.reg_1, Sbpf.State.reg_2, Sbpf.State.reg_3, Sbpf.State.reg_4, Sbpf.State.reg_5, Sbpf.State.reg_6, Sbpf.State.reg_7, Sbpf.State.reg_8, Sbpf.State.reg_9, Sbpf.State.reg_10, Sbpf.State.reg_11, Sbpf.State.reg_12, Sbpf.State.reg_13, Sbpf.State.reg_14, Sbpf.State.reg_15,
        Sbpf.Footprint, Sbpf.opcCls, Sbpf.memWidth, Sbpf.alu64, Sbpf.alu32, Sbpf.operand,
        Sbpf.cond, Sbpf.Insn.immSx, Sbpf.Insn.offSx, Sbpf.Insn.imm64, Sbpf.endian,
        BitVec.ule_iff_le, BitVec.ult_iff_lt, Sbpf.ule_eq_false_iff, Sbpf.ult_eq_false_iff,
        Sbpf.maxCallDepth, Sbpf.stackFrameSize, Sbpf.stackScratch, Sbpf.stackEnd,
        Sbpf.mmStackStart, Sbpf.accOk_v3Regions, Sbpf.readLE_writeLE_self8,
        Sbpf.readLE_writeLE_self4, Sbpf.readLE_writeLE_self2, Sbpf.readLE_writeLE_self1,
        Sbpf.readLE_writeLE_offsets, Sbpf.readLE_writeLE_offsets_left,
        Sbpf.readLE_writeLE_offsets_right, Sbpf.readLE_fillMem_self, Sbpf.readLE_const, Sbpf.and_mask32, Sbpf.and_mask16, Sbpf.and_mask8, List.range_succ, -BitVec.toNat_add, -BitVec.toNat_sub,
        -BitVec.toNat_mul, ↓Muldf3.muldf3ReduceJa, ↓Muldf3.muldf3FoldShift, ↓Muldf3.muldf3FoldShiftR,
        Muldf3.muldf3UnfoldShiftLit, Muldf3.muldf3UnfoldShiftLitR, mulsf3ImplSpec, mulsf3Spec, $args,*]))

open Lean Elab Tactic Meta in
/-- Every hypothesis `h : x = y` between `BitVec` terms becomes `(x = y) = True`, so that
`simp [*]` decides the transcription's `if x = y` with it instead of rewriting `x` to `y`
(which loops when `y` contains `x`, as the sticky test `p = (p >> s) << s` does). -/
elab "mulsf_eqtrue" : tactic => do
  liftMetaTactic fun g => do
    let mut g := g
    for d in (← g.getDecl).lctx do
      if d.isImplementationDetail then continue
      let t ← instantiateMVars d.type
      let some (ty, _, _) := t.eq? | continue
      unless ty.isAppOf ``BitVec do continue
      let pf ← mkAppM ``eq_true #[mkFVar d.fvarId]
      g ← g.assert d.userName (← inferType pf) pf
      let (_, g') ← g.intro1P
      g ← g'.clear d.fvarId
    return [g]

/-- The invariant hypothesis `h` of a cut point's obligation, unfolded, with the cut
state's registers read off. -/
macro "mulsf_inv" h:ident : tactic => `(tactic|
  simp only [Sbpf.Annot.invAt, mulsf3Annot, Nat.add_left_cancel_iff, Nat.reduceEqDiff, ite_true,
    ite_false, Option.elim, Sbpf.cutState, Sbpf.reduceFinValLit, reduceIte] at $h:ident)

/-- After `mulsf_exec`: split the paths, then close each goal: a contradiction between
branch conditions or a range fact (the masks and shifts as `Nat` arithmetic, `omega`), or
the post (or the next invariant) as an equation between the bytecode's result and the
transcription, by `simp` with the branch conditions (`defs` unfold the transcription). -/
syntax (name := mulsfFinish) "mulsf_finish" " [" Lean.Parser.Tactic.simpArg,* "]" : tactic

macro_rules
  | `(tactic| mulsf_finish [$defs,*]) => do
    let args := defs.getElems
    `(tactic| (
  all_goals vcgen_split
  all_goals vcgen_destruct
  all_goals vcgen_canon
  all_goals try (simp only [mulsfE1, BitVec.lt_def, BitVec.le_def, ne_eq, BitVec.toNat_eq,
    mulsf_toNat_exp, mulsf_toNat_abs, mulsf_toNat_frac, mulsf_toNat_field, Sbpf.toNat_add',
    BitVec.toNat_shiftLeft, Nat.shiftLeft_eq, BitVec.toNat_ofNat] at *; omega)
  all_goals (try simp only [← BitVec.not_lt] at *)
  all_goals mulsf_eqtrue
  all_goals (simp [$args,*, *]; done)))

/-- The code of `__mulsf3` is a leaf: it stays in its slots and calls nothing. -/
theorem mulsf3_leaf : Generated.Code.mulsf3.LeafOk := by leaf_ok

end Builtins.Float
