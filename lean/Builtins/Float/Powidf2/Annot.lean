import Sbpf.VcgenTac
import Sbpf.VcSplit
import Builtins.Float.Powidf2.Local
import Builtins.Float.Powidf2.Impl
import Builtins.Float.Powidf2.Spec
import Builtins.Float.Powidf2.Bits

/-!
# `__powidf2`, layer 1: the loop invariants

The bytecode of `__powidf2` (`Builtins.Generated.Code.powidf2`, from slot `e = 0` of its local
program `powidf2Q`, `Powidf2/Local.lean`, with `__muldf3`'s code at slot 80 and `__divdf3`'s at
slot 358) and the invariants of its four loop heads, which
`Builtins/Float/Powidf2/ExactAnnot.lean` completes with the CU clauses into the annotation of
`powidf2_cu_exact` (`Builtins/Float/Powidf2/Exact.lean`): the function returns
`powidf2Impl a b` (`Builtins/Float/Powidf2/Impl.lean`) for `a = r1` and `b` the low half of
`r2`, in `r0`, in exactly `powidf2CostOf a b` CUs.

**Bytecode** (slots relative to `e`; 80 slots; `n = |b|`, `m = 2^k` the mask of the next bit):

* `e .. e + 6`: `r6 = a`; `b < 0` (the sign of the low half, `r2 <<= 32; s>>= 32`) jumps to
  the negative copy at `e + 42`.
* `e + 7 .. e + 16`: `r7 = 1.0`; `n = 0` returns it (`e + 78`); else `r8 = n`, `r9 = 2`,
  `r7 = a`, and an odd `n` jumps to `e + 25`.
* `e + 17 .. e + 24`: the trailing-zero loop, head `e + 17` (`r7 = a`, `r8 = n`, `r9 = m`):
  `a = a * a` (`call` at `e + 19`), test `m & n`, `m <<= 1`, again while the bit is clear.
* `e + 25 .. e + 26`: `m > n` returns `a` (`e + 78`); else `r0 = a`, `r7 = r = a`.
* `e + 27 .. e + 41`: the main loop, head `e + 27` (`r0 = a`, `r7 = r`, `r8 = n`, `r9 = m`;
  the power stays in the register a `call` returns in): `a = a * a` (`e + 29`), test `m & n`,
  `m <<= 1`; a set bit `r = r * a` (`e + 37`, `a` kept in `r6` across the call), then `m > n`
  returns `r` (`e + 78`), else `goto` the head.
* `e + 42 .. e + 77`: the same for `b < 0` (`n = |b|` from `-r2`, never `0`), with `m` in `r7`:
  trailing loop head `e + 49` (`r6 = a`, `r7 = m`, `r8 = n`, `call` at `e + 51`), `m > n` at
  `e + 57`, main loop head `e + 59` (`r0 = a`, `r6 = r`, `call`s at `e + 61`, `e + 69`, `a`
  kept in `r9`), whose last test `n ≥ m` goes back to the head, and `1 / r` (`call` at
  `e + 76`).
* `e + 78`: `r0 = r7; exit`.

**Invariants**: at each loop head, the rest of the function computes `powidf2Impl a b` from
the live registers (`powidf2Trail`, `powidf2Loop`, and `Divdf3.divdf3Impl oneBits` around
them for `b < 0`), with `n = powidf2Abs r2` in its register, the mask `2^k`
(`k = powidf2Log m`) in its, and the facts that keep the loops' `32 < k` stops away: `n ≠ 0`
with its bits below `k` clear at a trailing-loop head, `2^k ≤ n` at a main-loop head.
-/

namespace Builtins.Float.Powidf2

open Sbpf Ieee754.Binary64

/-- The entry slot: the local program's first slot (`powidf2Q`). -/
scoped notation "e₀" => (0 : Nat)

/-- The result of the entry state `s0`. -/
abbrev res (s0 : State) : BitVec 64 := powidf2Impl (s0.regs 1) ((s0.regs 2).setWidth 32)

/-- `n = |b|` of the entry state `s0`. -/
abbrev nOf (s0 : State) : BitVec 64 := powidf2Abs (s0.regs 2)

/-- Trailing-zero loop head, `b > 0`: `r7 = a`, `r8 = n`, `r9 = 2^k`. -/
def I17 (s0 s : State) : Prop :=
  s.regs 8 = nOf s0 ∧ s.regs 9 = powidf2Mask (powidf2Log (s.regs 9)) ∧
  res s0 = powidf2Trail (s.regs 7) (nOf s0) (powidf2Log (s.regs 9)) ∧
  nOf s0 ≠ 0#64 ∧ (nOf s0).toNat % 2 ^ powidf2Log (s.regs 9) = 0

/-- Main loop head, `b > 0`: `r0 = a`, `r7 = r`, `r8 = n`, `r9 = 2^k`. -/
def I27 (s0 s : State) : Prop :=
  s.regs 8 = nOf s0 ∧ s.regs 9 = powidf2Mask (powidf2Log (s.regs 9)) ∧
  res s0 = powidf2Loop (s.regs 0) (s.regs 7) (nOf s0) (powidf2Log (s.regs 9)) ∧
  2 ^ powidf2Log (s.regs 9) ≤ (nOf s0).toNat

/-- Trailing-zero loop head, `b < 0`: `r6 = a`, `r7 = 2^k`, `r8 = n`. -/
def I49 (s0 s : State) : Prop :=
  s.regs 8 = nOf s0 ∧ s.regs 7 = powidf2Mask (powidf2Log (s.regs 7)) ∧
  res s0 = Divdf3.divdf3Impl oneBits (powidf2Trail (s.regs 6) (nOf s0) (powidf2Log (s.regs 7))) ∧
  nOf s0 ≠ 0#64 ∧ (nOf s0).toNat % 2 ^ powidf2Log (s.regs 7) = 0

/-- Main loop head, `b < 0`: `r0 = a`, `r6 = r`, `r7 = 2^k`, `r8 = n`. -/
def I59 (s0 s : State) : Prop :=
  s.regs 8 = nOf s0 ∧ s.regs 7 = powidf2Mask (powidf2Log (s.regs 7)) ∧
  res s0 = Divdf3.divdf3Impl oneBits
    (powidf2Loop (s.regs 0) (s.regs 6) (nOf s0) (powidf2Log (s.regs 7))) ∧
  2 ^ powidf2Log (s.regs 7) ≤ (nOf s0).toNat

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
        Builtins.Float.powidf2Spec, I17, I27, I49, I59, $args,*]))

end Builtins.Float.Powidf2
