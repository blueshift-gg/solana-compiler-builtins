import Sbpf.VcgenTac
import Sbpf.VcSplit
import Builtins.Float.Muldf3.Impl

/-!
# Simprocs for the symbolic execution of `__muldf3` (`mul_exec`)

With the entry's case split (`EntryVCIf`, `EntryVC.of_cases`) and the symbolic-execution
`simp` (`muldf3_exec`), here rather than in the annotation module so that other builtins'
proofs (`fma`, `fmaf`, `__powisf2`) use them without importing `__muldf3`'s code.

## `goto` without its fall-through

`wpInsn` of an unconditional `goto` (`ja`, opcode `0x05`) is `(true = true → k target) ∧
(true = false → k (pc + 1))`. `simp` simplifies both conjuncts before it drops the second,
so it executes the fall-through continuation symbolically too, and in code with many
`goto`s (`__muldf3`'s classification and rounding blocks) that work multiplies along each
path (about 35 times the real paths from `e + 95`).

`muldf3ReduceJa` is a pre-simproc (`↓muldf3ReduceJa` in the `simp` set) that rewrites
`wpInsn W s i k` for a closed `ja` instruction `i` to `k { s with pc := target }`
(`wpInsn_ja`) before `simp` looks inside, so the fall-through is never visited.

## Shifts by a register

`alu64` gives a shift by a register as `d <<< (x.toNat % 64)`. `simp` rewrites `x.toNat`
(sums, shifts) into forms that depend on the order it meets the terms in, so the bytecode's
amount and the transcription's would not end up the same term. `muldf3FoldShift`/`R` (pre)
fold every such shift into `shl d x`/`shr d x` (`Builtins/Float/Muldf3/Impl.lean`, the
transcription's own names for them), and `muldf3UnfoldShiftLit`/`R` (post) turn the ones
whose amount became a literal back into `d <<< k`/`d >>> k`.
-/

namespace Builtins.Float.Muldf3

open Lean Meta Sbpf

/-- `wpInsn` of an unconditional jump is its continuation at the target. -/
theorem wpInsn_ja {W : BitVec 64 → Prop} {s : Sbpf.State} {i : Insn} {k : Sbpf.State → Prop}
    (h : i.opc = 0x05) :
    wpInsn W s i k = k { s with pc := ((s.pc : Int) + 1 + i.off.toInt).toNat } := by
  unfold wpInsn
  rw [h]
  exact propext ⟨fun h => h.1 rfl, fun hk => ⟨fun _ => hk, fun hf => Bool.noConfusion hf⟩⟩

unsafe def evalOpcUnsafe (e : Expr) : MetaM UInt8 := evalExpr UInt8 (mkConst ``UInt8) e

@[implemented_by evalOpcUnsafe]
opaque evalOpc (e : Expr) : MetaM UInt8

/-- `wpInsn W s i k` for a closed `ja` instruction `i`: `k` at the jump target
(`wpInsn_ja`, its hypothesis by `decide`). A pre-simproc: use it as `↓muldf3ReduceJa`. -/
simproc_decl muldf3ReduceJa (wpInsn _ _ _ _) := fun e => do
  let_expr wpInsn W s i k ← e | return .continue
  if i.hasFVar || i.hasMVar then return .continue
  let opcE := mkApp (mkConst ``Insn.opc) i
  let opc ← evalOpc opcE
  unless opc = 0x05 do return .continue
  let eqT ← mkEq opcE (toExpr (0x05 : UInt8))
  let dec ← synthInstance (mkApp (mkConst ``Decidable) eqT)
  let h := mkApp3 (mkConst ``of_decide_eq_true) eqT dec
    (mkApp2 (mkConst ``Eq.refl [1]) (mkConst ``Bool) (mkConst ``Bool.true))
  let pf := mkAppN (mkConst ``wpInsn_ja) #[W, s, i, k, h]
  let some (_, _, rhs) := (← inferType pf).eq? | return .continue
  return .visit { expr := rhs, proof? := some pf }

/-- `d <<< (x.toNat % 64)` (a shift as `alu64` gives it): `shl d x` (definitionally), so
that `simp` does
not rewrite the amount through `toNat` (its normal forms there depend on the order it
meets the terms in, and the transcription's would not match). A pre-simproc:
`↓muldf3FoldShift`. Shifts by a constant come back through `muldf3UnfoldShiftLit`
once `simp` has evaluated the immediate. -/
simproc_decl muldf3FoldShift ((_ : BitVec 64) <<< (_ : Nat)) := fun e => do
  let fold (d amt : Expr) (f : Name) : SimpM Simp.Step := do
    let_expr HMod.hMod _ _ _ _ a m ← amt | return .continue
    let some 64 ← Nat.fromExpr? m | return .continue
    let_expr BitVec.toNat _ x ← a | return .continue
    return .visit { expr := mkApp2 (mkConst f) d x }
  match_expr e with
  | HShiftLeft.hShiftLeft _ _ _ _ d amt => fold d amt ``shl
  | _ => return .continue

/-- `muldf3FoldShift` for `>>>`. -/
simproc_decl muldf3FoldShiftR ((_ : BitVec 64) >>> (_ : Nat)) := fun e => do
  match_expr e with
  | HShiftRight.hShiftRight _ _ _ _ d amt =>
    let_expr HMod.hMod _ _ _ _ a m ← amt | return .continue
    let some 64 ← Nat.fromExpr? m | return .continue
    let_expr BitVec.toNat _ x ← a | return .continue
    return .visit { expr := mkApp2 (mkConst ``shr) d x }
  | _ => return .continue

/-- `shl d c`/`shr d c` for a literal `c`: back to `d <<< k`/`d >>> k` with `k = c % 64`
(definitionally). A post-simproc, the other half of `muldf3FoldShift`: so a shift by a
constant (an immediate, after `simp` evaluates it) stays a plain shift. -/
simproc_decl muldf3UnfoldShiftLit (shl _ _) := fun e => do
  let_expr shl d c ← e | return .continue
  let some ⟨64, v⟩ ← getBitVecValue? c | return .continue
  return .visit { expr := ← mkAppM ``HShiftLeft.hShiftLeft #[d, mkNatLit (v.toNat % 64)] }

/-- `muldf3UnfoldShiftLit` for `shr`. -/
simproc_decl muldf3UnfoldShiftLitR (shr _ _) := fun e => do
  let_expr shr d c ← e | return .continue
  let some ⟨64, v⟩ ← getBitVecValue? c | return .continue
  return .visit { expr := ← mkAppM ``HShiftRight.hShiftRight #[d, mkNatLit (v.toNat % 64)] }

/-! ### The entry's case split -/

/-- `EntryVC` for the entries `s0` with `Q s0` (the entry's analogue of `CutVCIf`). -/
def EntryVCIf (p : Sbpf.Program) (entry : Nat) (sp : Sbpf.Spec) (a : Sbpf.Annot p) (Q : Sbpf.State → Prop) : Prop :=
  ∀ s0 : Sbpf.State, sp.pre s0 → s0.pc = entry → Q s0 →
    wpStep p sp a s0 (sp.cuBound s0) a.fuel { s0 with pc := entry } 0

/-- The entry obligation, from its two cases. -/
theorem EntryVC.of_cases {p : Sbpf.Program} {entry : Nat} {sp : Sbpf.Spec} {a : Sbpf.Annot p}
    (Q : Sbpf.State → Prop) (h : EntryVCIf p entry sp a Q)
    (h' : EntryVCIf p entry sp a fun s0 => ¬ Q s0) : EntryVC p entry sp a :=
  fun s0 hpre hpc => (Classical.em (Q s0)).elim (h s0 hpre hpc) (h' s0 hpre hpc)

/-! ### The `simp` of `vc_run`, on the goal only

`muldf3_exec [lemmas]` is the symbolic-execution `simp` of `vc_run` (`Sbpf/VcSplit.lean`) with
the simprocs above, run on the goal only. `__muldf3`'s `mul_exec`
(`Builtins/Float/Muldf3/Annot.lean`) adds its transcription's equation `muldf3ImplSpec`;
`fma` and `fmaf` use it as is. -/

syntax (name := muldf3Exec) "muldf3_exec" (" [" Lean.Parser.Tactic.simpArg,* "]")? : tactic

macro_rules
  | `(tactic| muldf3_exec $[[$args,*]]?) => do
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
        -BitVec.toNat_mul, ↓Builtins.Float.Muldf3.muldf3ReduceJa, ↓Builtins.Float.Muldf3.muldf3FoldShift, ↓Builtins.Float.Muldf3.muldf3FoldShiftR, Builtins.Float.Muldf3.muldf3UnfoldShiftLit,
        Builtins.Float.Muldf3.muldf3UnfoldShiftLitR, $args,*]))

end Builtins.Float.Muldf3
