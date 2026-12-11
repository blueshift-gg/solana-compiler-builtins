import Sbpf.VcgenTac
import Sbpf.VcSplit
import Builtins.Float.Powidf2.Local
import Builtins.Float.Powidf2.Impl
import Builtins.Float.Powidf2.Spec
import Builtins.Float.Powidf2.Bits

/-!
# `__powidf2`, layer 1: the loop invariants

The bytecode of `__powidf2` (`Builtins.Generated.Code.powidf2`, from slot `e = 0` of its local
program `powidf2Q`, `Powidf2/Local.lean`) and the invariants of its four loop heads, which
`Builtins/Float/Powidf2/ExactAnnot.lean` completes with the CU clauses into the annotation of
`powidf2_cu_exact` (`Builtins/Float/Powidf2/Exact.lean`): the function returns
`powidf2Impl a b` (`Builtins/Float/Powidf2/Impl.lean`) for `a = r1` and `b` the low half of
`r2`, in `r0`, in exactly `powidf2CostOf a b` CUs.

**Bytecode** (slots relative to `e`; 93 slots; `n = |b|`):

* `e .. e + 6`: `b < 0` (the sign of the low half, `r2 <<= 32; s>>= 32`) jumps to the
  negative copy at `e + 49`.
* `e + 7 .. e + 16`: `r7 = 1.0`; `n = 0` returns it (`e + 91`); else `r8 = n`, and an odd
  `n` jumps to `e + 28` with `r7 = a`.
* `e + 17 .. e + 27`: the trailing-zero loop, head `e + 19` (`r7 = a`, `r6 = r8 = n`):
  `a = a * a` (`call` at `e + 21`), `n >>= 1`, until bit 0 of `n` is set.
* `e + 28 .. e + 31`: `n < 2` returns `r = a` (`e + 91`); else `r6 = a`, `r7 = r = a`.
* `e + 32 .. e + 48`: the main loop, head `e + 36` (`r6 = a`, `r7 = r`, `r8 = n ≥ 2`):
  `a = a * a` (`e + 39`), `r = r * a` if bit 1 of `n` is set (`e + 46`), `n >>= 1` and
  again while the old `n > 3`; then `e + 91`.
* `e + 49 .. e + 90`: the same for `b < 0` (`n = |b|` from `-r2`, never `0`), with the
  registers of `a` and `r` swapped: trailing loop head `e + 56` (`r6 = a`, `r7 = r8 = n`,
  `call` at `e + 58`), main loop head `e + 78` (`r7 = a`, `r6 = r`, `r8 = n`, `call`s at
  `e + 81`, `e + 88`), and `1 / r` (`call` at `e + 75`).
* `e + 91`: `r0 = r7; exit`.

**Invariants**: at each loop head, the rest of the function computes `powidf2Impl a b` from
the live registers (`powidf2Trail`, `powidf2Loop`, and `Divdf3.divdf3Impl oneBits` around
them for `b < 0`).
-/

namespace Builtins.Float.Powidf2

open Sbpf Ieee754.Binary64

/-- The entry slot: the local program's first slot (`powidf2Q`). -/
scoped notation "e₀" => (0 : Nat)

/-- The result of the entry state `s0`. -/
abbrev res (s0 : State) : BitVec 64 := powidf2Impl (s0.regs 1) ((s0.regs 2).setWidth 32)

/-- Trailing-zero loop head, `b ≥ 0`: `r7 = a`, `r6 = r8 = n`, even and nonzero. -/
def I19 (s0 s : State) : Prop :=
  res s0 = powidf2Trail (s.regs 7) (s.regs 8) ∧ s.regs 6 = s.regs 8 ∧
    s.regs 8 ≠ 0#64 ∧ s.regs 8 &&& 1#64 = 0#64

/-- Main loop head, `b ≥ 0`: `r6 = a`, `r7 = r`, `r8 = n ≥ 2`. -/
def I36 (s0 s : State) : Prop :=
  res s0 = powidf2Loop (s.regs 6) (s.regs 7) (s.regs 8) ∧ 2#64 ≤ s.regs 8

/-- Trailing-zero loop head, `b < 0`: `r6 = a`, `r7 = r8 = n`, even and nonzero. -/
def I56 (s0 s : State) : Prop :=
  res s0 = Divdf3.divdf3Impl oneBits (powidf2Trail (s.regs 6) (s.regs 8)) ∧
    s.regs 7 = s.regs 8 ∧ s.regs 8 ≠ 0#64 ∧ s.regs 8 &&& 1#64 = 0#64

/-- Main loop head, `b < 0`: `r7 = a`, `r6 = r`, `r8 = n ≥ 2`. -/
def I78 (s0 s : State) : Prop :=
  res s0 = Divdf3.divdf3Impl oneBits (powidf2Loop (s.regs 7) (s.regs 6) (s.regs 8)) ∧
    2#64 ≤ s.regs 8

/-! ### Symbolic execution

`pw_exec [lemmas]` is the path-executing `simp` of `vc_run` (`Sbpf/VcSplit.lean`) without
its `intros`, so that the obligations name the entry state and the case hypotheses
themselves and pass lemmas about them (the exponent register's sign, `n`, its parity) to the
`simp`, which then rewrites the bytecode's terms as it meets them. -/

syntax (name := pwExec) "pw_exec" (" [" Lean.Parser.Tactic.simpArg,* "]")? : tactic

macro_rules
  | `(tactic| pw_exec $[[$args,*]]?) => do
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
        Builtins.Float.powidf2Spec, I19, I36, I56, I78, $args,*]))

end Builtins.Float.Powidf2
