import Sbpf.VcgenTac
import Sbpf.VcSplit
import Builtins.Float.Powisf2.Local
import Builtins.Float.Powisf2.Impl
import Builtins.Float.Powisf2.Spec
import Builtins.Float.Powisf2.Bits

/-!
# `__powisf2`, layer 1: the loop invariants

The bytecode of `__powisf2` (entry `e`; `e = 0` in its local program `powisf2Q`, with
`__mulsf3`'s code at slot 84 and `__divsf3`'s at slot 245) and the invariants of its four loop heads, which
`Builtins/Float/Powisf2/ExactAnnot.lean` completes with the CU clauses into the annotation of
`powisf2_cu_exact` (`Builtins/Float/Powisf2/Exact.lean`): the function returns
`powisf2Impl a b` (`Builtins/Float/Powisf2/Impl.lean`) for `a = r1` and `b` the low half of
`r2`, in `r0`, in exactly `powisf2CostOf a b` CUs.

**Bytecode** (slots relative to `e`; 84 slots; `n = |b|`, `m = 2^k` the mask of the next bit;
the base `a` lives in `r0`, the register a `call` returns in):

* `e .. e + 6`: `b < 0` (the sign of the low half, `r2 <<= 32; s>>= 32`) jumps to the
  negative copy at `e + 38`.
* `e + 7 .. e + 13`: `r6 = 1.0`; `n = 0` returns it (`e + 82`); else `r7 = n`, `r8 = 2`, and
  an odd `n` jumps to `e + 21`.
* `e + 14 .. e + 20`: the trailing-zero loop, head `e + 14` (`r0 = a`, `r7 = n`, `r8 = m`):
  `a = a * a` (`call` at `e + 16`), test `n & m`, `m <<= 1`, again while the bit is clear.
* `e + 21 .. e + 22`: `m > n` returns `a`, zero-extended and quieted (`e + 74 .. e + 83`);
  else `r6 = r = a`.
* `e + 23 .. e + 37`: the main loop, head `e + 23` (`r0 = a`, `r6 = r`, `r7 = n`, `r8 = m`):
  `a = a * a` (`e + 25`), test `n & m`, `m <<= 1`; a set bit `r = r * a` (`e + 33`, `a` kept
  in `r9` across the call), then `m > n` returns `r` (`e + 82`).
* `e + 38 .. e + 73`: the same for `b < 0` (`n = |b|` from `-r2`, never `0`), with `m` in `r7`
  and `n` in `r8`: trailing loop head `e + 45` (`call` at `e + 47`), main loop head `e + 55`
  (`call`s at `e + 57`, `e + 65`), and `1 / r` (`call` at `e + 69`).
* `e + 74 .. e + 83`: the quieting, the zero-extension, `r0 = r6`, `exit`.

**Invariants**: at each loop head, the rest of the function computes `powisf2Impl a b` from
the live registers (`powisfTrail`, `powisfLoop`, and `divI oneReg` around them for `b < 0`),
with `n = powisf2Abs r2` in its register, the mask `2^k` (`k = powisfLog m`) in its, and the
facts that keep the loops' `32 < k` stops away: `n ≠ 0` with its bits below `k` clear at a
trailing-loop head, `2^k ≤ n` at a main-loop head.
-/

namespace Builtins.Float.Powisf2

open Sbpf Ieee754.Binary32

/-- The entry slot of `__powisf2`: its code from slot 0 of its local program (`powisf2Q`,
`Builtins/Float/Powisf2/Local.lean`). -/
scoped notation "e₀" => (0 : Nat)

/-- The result of the entry state `s0`. -/
abbrev res (s0 : State) : BitVec 64 := powisf2Impl (s0.regs 1) ((s0.regs 2).setWidth 32)

/-- `n = |b|` of the entry state `s0`. -/
abbrev nOf (s0 : State) : BitVec 64 := powisf2Abs (s0.regs 2)

/-- Trailing-zero loop head, `b > 0`: `r0 = a`, `r7 = n`, `r8 = 2^k`. -/
def I14 (s0 s : State) : Prop :=
  s.regs 7 = nOf s0 ∧ s.regs 8 = powisfMask (powisfLog (s.regs 8)) ∧
  res s0 = powisfTrail true (s.regs 0) (nOf s0) (powisfLog (s.regs 8)) ∧
  nOf s0 ≠ 0#64 ∧ (nOf s0).toNat % 2 ^ powisfLog (s.regs 8) = 0

/-- Main loop head, `b > 0`: `r0 = a`, `r6 = r`, `r7 = n`, `r8 = 2^k`. -/
def I23 (s0 s : State) : Prop :=
  s.regs 7 = nOf s0 ∧ s.regs 8 = powisfMask (powisfLog (s.regs 8)) ∧
  res s0 = powisfLoop (s.regs 0) (s.regs 6) (nOf s0) (powisfLog (s.regs 8)) ∧
  2 ^ powisfLog (s.regs 8) ≤ (nOf s0).toNat

/-- Trailing-zero loop head, `b < 0`: `r0 = a`, `r7 = 2^k`, `r8 = n`. -/
def I45 (s0 s : State) : Prop :=
  s.regs 8 = nOf s0 ∧ s.regs 7 = powisfMask (powisfLog (s.regs 7)) ∧
  res s0 = divI oneReg (powisfTrail false (s.regs 0) (nOf s0) (powisfLog (s.regs 7))) ∧
  nOf s0 ≠ 0#64 ∧ (nOf s0).toNat % 2 ^ powisfLog (s.regs 7) = 0

/-- Main loop head, `b < 0`: `r0 = a`, `r6 = r`, `r7 = 2^k`, `r8 = n`. -/
def I55 (s0 s : State) : Prop :=
  s.regs 8 = nOf s0 ∧ s.regs 7 = powisfMask (powisfLog (s.regs 7)) ∧
  res s0 = divI oneReg (powisfLoop (s.regs 0) (s.regs 6) (nOf s0) (powisfLog (s.regs 7))) ∧
  2 ^ powisfLog (s.regs 7) ≤ (nOf s0).toNat

/-! ### Symbolic execution

`psf_exec [lemmas]` is the path-executing `simp` of `vc_run` (`Sbpf/VcSplit.lean`) without
its `intros`, on the goal only, so that the obligations name the entry state, the case
hypotheses and the invariant's pieces themselves and pass lemmas about them to the `simp`. -/

syntax (name := psfExec) "psf_exec" (" [" Lean.Parser.Tactic.simpArg,* "]")? : tactic

macro_rules
  | `(tactic| psf_exec $[[$args,*]]?) => do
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
        Sbpf.mmStackStart, Sbpf.accOk_v3Regions, List.range_succ, -BitVec.toNat_add, -BitVec.toNat_sub,
        -BitVec.toNat_mul, Sbpf.toNat_add', Sbpf.toNat_sub', Sbpf.toNat_mul',
        Builtins.Float.powisf2Spec, I14, I23, I45, I55, $args,*]))

end Builtins.Float.Powisf2
