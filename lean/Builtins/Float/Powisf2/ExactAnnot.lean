import Builtins.Float.Powisf2.Annot
import Builtins.Float.Mulsf3.Exact
import Builtins.Float.Divsf3.Exact
import Builtins.Float.Muldf3.Simp

/-!
# `__powisf2`: the exact cost, the spec and the annotation

`powisf2ExactSpec`: the bytecode of `__powisf2` returns `powisf2Impl a b` and uses exactly
`powisf2CostOf a b` CUs (`Builtins/Float/Powisf2/Cost.lean`). The annotation has the four
loop heads and their invariants (`Builtins/Float/Powisf2/Annot.lean`), each with the CU clause
`s.cu + cost = s0.cu + rest`, `rest` the cost of the rest of the loops on the live registers
(`powisfTrailCostOf`, `powisfLoopCostOf`). The calls are summarized by the exact specs of
`__mulsf3` and `__divsf3` (`Mulsf3.mulsf3_cu_exact_at`, `Divsf3.divsf3_cu_exact_at`, at their slots in the local
program `powisf2Q`), so each call costs its callee's exact cost on its operands. The variant is the CUs left minus the CUs the
return will leave (`PsRem`), as for `__powidf2`.
-/

namespace Builtins.Float.Powisf2

open Sbpf Ieee754.Binary32

/-- `cost` of the entry state `s0`. -/
abbrev pcost (s0 : State) : Nat := powisf2CostOf (s0.regs 1) ((s0.regs 2).setWidth 32)

/-- `powisf2Spec` with the result `powisf2Impl` and the exact cost: the entry needs
`powisf2CostOf a b` CUs, and the return leaves exactly that many fewer. -/
def powisf2ExactSpec : Spec where
  pre s := powisf2Spec.pre s ∧ pcost s ≤ s.cu
  post s s' := s'.regs 0 = powisf2Impl (s.regs 1) ((s.regs 2).setWidth 32) ∧ s'.cu + pcost s = s.cu
  writes _ _ := False
  cuBound s := pcost s

/-- The CU clause: `rest` CUs still needed. -/
def PsCuEq (s0 s : State) (rest : Nat) : Prop := s.cu + pcost s0 = s0.cu + rest

def XI14 (s0 s : State) : Prop :=
  I14 s0 s ∧ PsCuEq s0 s (powisfTrailCostOf false (s.regs 0) (nOf s0) (powisfLog (s.regs 8)))
def XI23 (s0 s : State) : Prop :=
  I23 s0 s ∧
    PsCuEq s0 s (powisfLoopCostOf false (s.regs 0) (s.regs 6) (nOf s0) (powisfLog (s.regs 8)))
def XI45 (s0 s : State) : Prop :=
  I45 s0 s ∧ PsCuEq s0 s (powisfTrailCostOf true (s.regs 0) (nOf s0) (powisfLog (s.regs 7)))
def XI55 (s0 s : State) : Prop :=
  I55 s0 s ∧
    PsCuEq s0 s (powisfLoopCostOf true (s.regs 0) (s.regs 6) (nOf s0) (powisfLog (s.regs 7)))

/-- The variant of every loop head: the CUs left minus the CUs the return will leave (the
cost behind `cuv`, which nothing unfolds). -/
def PsRem (s0 s : State) : Nat := s.cu - (s0.cu - Builtins.Udivmod128.cuv (pcost s0))

/-- `__mulsf3`'s exact spec as a call summary: its code at slot 84 of the local program
(`Generated.Code.powisf2.len`, a literal so that the call's target matches it). -/
def mulCall : CallSpec powisf2Q :=
  ⟨84, Mulsf3.mulsf3ExactSpec, Mulsf3.mulsf3_cu_exact_at _ _ powisf2Q_mulsf3⟩

/-- `__divsf3`'s exact spec as a call summary: its code at slot 245 of the local program
(`Generated.Code.powisf2.len + Generated.Code.mulsf3.len`). -/
def divCall : CallSpec powisf2Q :=
  ⟨245, Divsf3.divsf3ExactSpec, Divsf3.divsf3_cu_exact_at _ _ powisf2Q_divsf3⟩

/-- The loop heads with the invariants `XI…`, the variant `PsRem`, and the exact specs of the
callees. -/
def annX (e : Nat) : Annot powisf2Q where
  cuts := [e + 14, e + 23, e + 45, e + 55]
  inv := fun j =>
    if j = e + 14 then some XI14 else if j = e + 23 then some XI23
    else if j = e + 45 then some XI45 else if j = e + 55 then some XI55 else none
  variant := fun _ => some PsRem
  calls := fun j =>
    if j = e + 16 ∨ j = e + 25 ∨ j = e + 33 ∨ j = e + 47 ∨ j = e + 57 ∨ j = e + 65 then
      some mulCall
    else if j = e + 69 then some divCall
    else none

/-- The entry obligation, from its two cases (`Muldf3.EntryVC.of_cases`). -/
theorem psfEntryVC_of_cases {p : Program} {entry : Nat} {sp : Spec} {a : Annot p}
    (Q : State → Prop) (h : Muldf3.EntryVCIf p entry sp a Q)
    (h' : Muldf3.EntryVCIf p entry sp a fun s0 => ¬ Q s0) : EntryVC p entry sp a :=
  Muldf3.EntryVC.of_cases Q h h'

/-- The exponent is negative (the entry's case split). -/
def negB (s0 : State) : Prop := ((s0.regs 2).setWidth 32).toInt < 0

/-- The CU clause as an equation for `s.cu`. -/
theorem psf_cu_of {s0 s : State} {r : Nat} (hpre : pcost s0 ≤ s0.cu) (h : PsCuEq s0 s r) :
    s.cu = s0.cu - pcost s0 + r := by
  unfold PsCuEq at h; omega

end Builtins.Float.Powisf2

namespace Builtins.Float.Powisf2

open Lean Meta Elab Tactic in
/-- Clear every hypothesis that is not an equation or inequality between naturals (and that
nothing depends on), so that `omega` on a CU goal reads the CU facts alone. -/
elab "psf_clear_non_nat" : tactic => withMainContext do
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

open Lean Meta Elab Tactic in
/-- `omega` on a CU goal, with the cost functions' values generalized to variables first (the
kernel, which checks `omega`'s certificate by evaluation, would otherwise unfold the cost
functions on their symbolic arguments), and the other facts cleared. -/
elab "psf_omega" : tactic => do
  evalTactic (← `(tactic| psf_clear_non_nat))
  evalTactic (← `(tactic| try simp only [pcost] at *))
  withMainContext do
    let mut fs : Array FVarId := #[]
    for d in (← getLCtx) do
      if d.isImplementationDetail then continue
      if ← isProp d.type then fs := fs.push d.fvarId
    let (_, g) ← (← getMainGoal).revert fs
    replaceMainGoal [g]
  let heads := #[``Builtins.Float.Mulsf3.mulsf3CostOf, ``Builtins.Float.Divsf3.divsf3CostOf,
    ``powisfLoopCostOf, ``powisfTrailCostOf, ``powisfRestCostOf, ``powisf2CostOf]
  let mut n := 0
  repeat
    let g ← getMainGoal
    let t ← instantiateMVars (← g.getType)
    let some e := t.find? (fun x => heads.any (x.getAppFn.isConstOf ·) && !x.hasLooseBVars)
      | break
    let (_, g') ← withReducible <| g.generalize #[{ expr := e, xName? := Name.mkSimple s!"v{n}" }]
    replaceMainGoal [g']
    n := n + 1
  evalTactic (← `(tactic| (intros; omega)))

/-- `1.0` as the bytecode loads it. -/
theorem psf_oneReg : (oneReg : BitVec 64) = 1065353216#64 := rfl

end Builtins.Float.Powisf2
