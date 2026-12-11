import Builtins.Float.Divsf3.Fields
import Builtins.Float.Divsf3.Cost
import Builtins.Udivmod128

/-!
# `__divsf3`: the exact cost, the spec and the annotation

`divsf3ExactSpec`: the bytecode of `__divsf3` returns `divsf3Impl a b` and uses exactly
`divsf3CostOf a b` CUs (`Builtins/Float/Divsf3/Cost.lean`). The annotation has `ann`'s eight
cut points (`Builtins/Float/Divsf3/Annot.lean`): each invariant is `ann`'s and the CU clause
`s.cu + cost = s0.cu + rest`, `rest` the cost function of the same stage on the live
registers (`divsfTail18Cost`, `divsfRestACost`, …; `4` at `e + 45`); `e + 136` keeps the
invariant `False`. The variant of every cut point is the CUs left minus the CUs the return
will leave (`DsRem`), the cost behind `Udivmod128.cuv`, as for `__mulsf3`
(`Builtins/Float/Mulsf3/ExactAnnot.lean`).
-/

namespace Builtins.Float.Divsf3

open Sbpf

/-- `divsf3ImplSpec` with the exact cost. -/
def divsf3ExactSpec : Spec where
  pre s := divsf3CostOf (s.regs 1) (s.regs 2) ≤ s.cu
  post s s' := s'.regs 0 = divsf3Impl (s.regs 1) (s.regs 2) ∧
    s'.cu + divsf3CostOf (s.regs 1) (s.regs 2) = s.cu
  writes _ _ := False
  cuBound s := divsf3CostOf (s.regs 1) (s.regs 2)

/-- The CU clause: `rest` CUs still needed. -/
def DsCuEq (s0 s : State) (rest : Nat) : Prop :=
  s.cu + divsf3CostOf (s0.regs 1) (s0.regs 2) = s0.cu + rest

def DsI18 (s0 s : State) : Prop :=
  I18 s0 s ∧ DsCuEq s0 s (divsfTail18Cost (s.regs 1) (s.regs 2) (s.regs 4) (s.regs 5))
def DsI29 (s0 s : State) : Prop :=
  I29 s0 s ∧ DsCuEq s0 s (divsfColdCost (s.regs 1) (s.regs 2) (s.regs 4) (s.regs 5))
def DsI45 (s0 s : State) : Prop := I45 s0 s ∧ DsCuEq s0 s 4
def DsI81 (s0 s : State) : Prop :=
  I81 s0 s ∧ DsCuEq s0 s
    (divsfRestACost (s.regs 1) (s.regs 4) (s.regs 2) (s.regs 5) (s.regs 7) (s.regs 6))
def DsI101 (s0 s : State) : Prop :=
  I101 s0 s ∧ DsCuEq s0 s (divsfA101Cost (s.regs 4) (s.regs 1) (s.regs 2) (s.regs 5) (s.regs 6))
def DsI110 (s0 s : State) : Prop :=
  I110 s0 s ∧ DsCuEq s0 s
    (divsfRestBCost (s.regs 1) (s.regs 4) (s.regs 2) (s.regs 5) (s.regs 6))
def DsI122 (s0 s : State) : Prop :=
  I122 s0 s ∧ DsCuEq s0 s (divsfB122Cost (s.regs 1) (s.regs 4) (s.regs 5) (s.regs 2))

/-- The variant of every cut point: the CUs left minus the CUs the return will leave. -/
def DsRem (s0 s : State) : Nat :=
  s.cu - (s0.cu - Builtins.Udivmod128.cuv (divsf3CostOf (s0.regs 1) (s0.regs 2)))

/-- `ann`'s cut points with the invariants `DsI…` and the variant `DsRem`. -/
def annX (e : Nat) : Annot Builtins.Generated.Code.divsf3.prog where
  cuts := [e + 18, e + 29, e + 45, e + 81, e + 101, e + 110, e + 122, e + 136]
  inv j :=
    if j = e + 18 then some DsI18
    else if j = e + 29 then some DsI29
    else if j = e + 45 then some DsI45
    else if j = e + 81 then some DsI81
    else if j = e + 101 then some DsI101
    else if j = e + 110 then some DsI110
    else if j = e + 122 then some DsI122
    else if j = e + 136 then some fun _ _ => False
    else none
  variant _ := some DsRem

/-- The CU clause as an equation for `s.cu` (the entry's `pre` gives `cost ≤ s0.cu`). -/
theorem divsf3_cu_of {s0 s : State} {r : Nat} (hpre : divsf3CostOf (s0.regs 1) (s0.regs 2) ≤ s0.cu)
    (h : DsCuEq s0 s r) : s.cu = s0.cu - divsf3CostOf (s0.regs 1) (s0.regs 2) + r := by
  unfold DsCuEq at h; omega

end Builtins.Float.Divsf3

namespace Builtins.Float.Divsf3

open Lean Meta Elab Tactic

/-- The cost functions of `__divsf3`. -/
def divsfCostHeads : Array Name :=
  #[``divsf3CostOf, ``divsfTail18Cost, ``divsfTail17Cost, ``divsfSpecACost, ``divsfSpecBCost,
    ``divsfB1Cost, ``divsfB2Cost, ``divsfB122Cost, ``divsfRestBCost, ``divsfNorm4Cost,
    ``divsfA101Cost, ``divsfRestACost, ``divsfColdCost]

/-- Clear every hypothesis about CUs (mentioning `State.cu` or a cost function), so that a
closer of a result goal does not pick them up: the kernel would unfold the cost functions to
check a proof that mentions them. -/
elab "divsf_clear_cu" : tactic => withMainContext do
  let heads := divsfCostHeads.push ``Sbpf.State.cu
  let mut g ← getMainGoal
  for d in (← getLCtx).decls.toList.reverse do
    match d with
    | some d =>
      if d.isImplementationDetail then continue
      let t ← instantiateMVars d.type
      if (t.find? fun x => heads.any (x.isConstOf ·)).isSome then
        try g ← g.clear d.fvarId catch _ => pure ()
    | none => pure ()
  replaceMainGoal [g]

/-- `omega` on a CU goal, the cost functions' values generalized to variables first and the
hypotheses that are not about naturals cleared (as `mulsf_cu_omega`). -/
elab "divsf_cu_omega" : tactic => do
  withMainContext do
    let mut g ← getMainGoal
    for d in (← getLCtx).decls.toList.reverse do
      match d with
      | some d =>
        if d.isImplementationDetail then continue
        let t ← instantiateMVars d.type
        let isNat : Bool :=
          match t.eq? with
          | some (ty, _, _) => ty.isConstOf ``Nat
          | none =>
            (t.isAppOfArity ``LE.le 4 || t.isAppOfArity ``LT.lt 4) && (t.getArg! 0).isConstOf ``Nat
        unless isNat do
          try g ← g.clear d.fvarId catch _ => pure ()
      | none => pure ()
    replaceMainGoal [g]
  withMainContext do
    let mut fs : Array FVarId := #[]
    for d in (← getLCtx) do
      if d.isImplementationDetail then continue
      if ← isProp d.type then fs := fs.push d.fvarId
    let (_, g) ← (← getMainGoal).revert fs
    replaceMainGoal [g]
  let mut n := 0
  repeat
    let g ← getMainGoal
    let t ← instantiateMVars (← g.getType)
    let some e := t.find? (fun x => divsfCostHeads.any (x.getAppFn.isConstOf ·) && !x.hasLooseBVars)
      | break
    let (_, g') ← withReducible <| g.generalize #[{ expr := e, xName? := Name.mkSimple s!"c{n}" }]
    replaceMainGoal [g']
    n := n + 1
  evalTactic (← `(tactic| (intros; omega)))

end Builtins.Float.Divsf3

namespace Builtins.Float.Divsf3

/-- The path-executing `simp` of `vcgen_exec` (`Builtins/Udivmod128.lean`) without its
`intro`s, so that an obligation names the invariant's pieces (the CU clause among them)
before the execution. -/
syntax (name := divsfExec) "divsf_exec" (" [" Lean.Parser.Tactic.simpArg,* "]")? : tactic

macro_rules
  | `(tactic| divsf_exec $[[$args,*]]?) => do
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
          -BitVec.toNat_mul, Sbpf.toNat_add', Sbpf.toNat_sub', Sbpf.toNat_mul', $args,*] at *))

/-- `divsf_exec` on the goal only (the entry's obligations: its hypotheses, the case's test
among them, stay as they are). -/
syntax (name := divsfExecGoal) "divsf_exec_goal" (" [" Lean.Parser.Tactic.simpArg,* "]")? : tactic

macro_rules
  | `(tactic| divsf_exec_goal $[[$args,*]]?) => do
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
          -BitVec.toNat_mul, Sbpf.toNat_add', Sbpf.toNat_sub', Sbpf.toNat_mul', $args,*]))

/-- A CU goal (mentioning `State.cu` or a cost function): unfold the stage's cost in the CU
clause `hcu` (`costs`: its `_def` lemmas, and the transcription's search steps for its
arguments), split on its tests, and close each case by `divsf_cu_omega`, or as infeasible
(`simp_all` or `bv_omega` on the path's tests, the CU facts cleared). -/
syntax (name := divsfxCu) "divsfx_cu" " [" Lean.Parser.Tactic.simpArg,* "]" : tactic

open Lean Meta Elab Tactic in
/-- Fail unless the goal mentions `State.cu` or a cost function. -/
elab "divsf_guard_cu" : tactic => withMainContext do
  let t ← instantiateMVars (← getMainTarget)
  let heads := divsfCostHeads.push ``Sbpf.State.cu
  unless (t.find? fun x => heads.any (x.isConstOf ·)).isSome do
    throwError "divsf_guard_cu: not a CU goal"

open Lean Meta Elab Tactic in
/-- Every hypothesis `h : x = y` between `BitVec` terms becomes `(x = y) = True`, so that
`simp [*]` decides an `if x = y` with it instead of rewriting `x` to `y` (as `mulsf_eqtrue`). -/
elab "divsf_eqtrue" : tactic => do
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

open Lean Meta Elab Tactic in
/-- Rewrite with every hypothesis `x = c` (`c` a closed `BitVec` term, `x` not), everywhere: the
bytecode compares with registers that hold constants (`r0 = 2^23` at `e + 110`), the cost
functions with the constants. -/
elab "divsf_subst_lits" : tactic => do
  let mut names : Array Name := #[]
  let mut i := 0
  let g ← getMainGoal
  let mut g := g
  for d in (← g.getDecl).lctx do
    if d.isImplementationDetail then continue
    let t ← instantiateMVars d.type
    let some (ty, lhs, rhs) := t.eq? | continue
    unless ty.isAppOf ``BitVec do continue
    if rhs.hasFVar || rhs.hasMVar || !lhs.hasFVar then continue
    let n := Name.mkSimple s!"hlit{i}"
    i := i + 1
    g ← g.rename d.fvarId n
    names := names.push n
  replaceMainGoal [g]
  for n in names do
    evalTactic (← `(tactic| try simp only [$(mkIdent n):ident] at *))

set_option hygiene false in
macro_rules
  | `(tactic| divsfx_cu [$costs,*]) => do
    let cargs := costs.getElems
    `(tactic| (
      divsf_guard_cu
      (try simp only [$cargs,*] at hcu)
      (try simp only [← BitVec.shiftLeft_add, Nat.reduceAdd] at hcu ⊢)
      (try simp only [← BitVec.not_lt] at *)
      divsf_subst_lits
      divsf_eqtrue
      (try simp only [*, ite_true, ite_false, ite_not, eq_self_iff_true, Bool.false_eq_true,
         Bool.true_eq_false, not_false_eq_true, not_true_eq_false, ne_eq, ↓reduceIte] at hcu)
      first
        | divsf_cu_omega
        | (repeat' split at hcu
           all_goals first
             | divsf_cu_omega
             | (exfalso; divsf_clear_cu; bv_omega))))

end Builtins.Float.Divsf3

namespace Builtins.Float.Divsf3

/-- Unfold the invariant hypothesis `h` (`I` its definition) of a cut point's obligation. -/
macro "divsfx_inv" h:ident I:ident : tactic => `(tactic|
  simp only [Sbpf.Annot.invAt, annX, Nat.add_left_cancel_iff, Nat.reduceEqDiff, ite_true,
    ite_false, Option.elim, $I:ident, Sbpf.cutState, Sbpf.reduceFinValLit, reduceIte] at $h:ident)

end Builtins.Float.Divsf3
