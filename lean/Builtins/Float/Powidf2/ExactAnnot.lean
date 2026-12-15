import Builtins.Float.Powidf2.Annot
import Builtins.Float.Powidf2.CostBits
import Builtins.Float.Muldf3.Exact
import Builtins.Float.Divdf3.Exact

/-!
# `__powidf2`: the exact cost, the spec and the annotation

`powidf2ExactSpec`: the bytecode of `__powidf2` returns `powidf2Impl a b` and uses exactly
`powidf2CostOf a b` CUs (`Builtins/Float/Powidf2/Cost.lean`). The annotation has the four
loop heads and their invariants (`Builtins/Float/Powidf2/Annot.lean`), each with the CU clause `s.cu + cost = s0.cu + rest`, `rest` the cost of the rest of the loops on the live
registers (`powidf2TrailCostOf`, `powidf2LoopCostOf`, which count the `1 / r` of `b < 0`). The calls
are summarized by the exact specs of `__muldf3` and `__divdf3` where the local program holds
them (`Muldf3.muldf3_cu_exact_at`, `Divdf3.divdf3_cu_exact_at`), so each call costs its callee's exact cost on its operands. The
variant is the CUs left minus the CUs the return will leave (`PRem`), as for `__muldf3`.
-/

namespace Builtins.Float.Powidf2

open Sbpf Ieee754.Binary64

/-- `cost` of the entry state `s0`. -/
abbrev pcost (s0 : State) : Nat := powidf2CostOf (s0.regs 1) ((s0.regs 2).setWidth 32)

/-- `powidf2ImplSpec` with the exact cost: the entry needs `powidf2CostOf a b` CUs, and the
return leaves exactly that many fewer. -/
def powidf2ExactSpec : Spec where
  pre s := powidf2Spec.pre s ∧ pcost s ≤ s.cu
  post s s' := s'.regs 0 = powidf2Impl (s.regs 1) ((s.regs 2).setWidth 32) ∧ s'.cu + pcost s = s.cu
  writes _ _ := False
  cuBound s := pcost s

/-- The CU clause: `rest` CUs still needed. -/
def PCuEq (s0 s : State) (rest : Nat) : Prop := s.cu + pcost s0 = s0.cu + rest

def XI17 (s0 s : State) : Prop :=
  I17 s0 s ∧ PCuEq s0 s (powidf2TrailCostOf false (s.regs 7) (nOf s0) (powidf2Log (s.regs 9)))
def XI27 (s0 s : State) : Prop :=
  I27 s0 s ∧
    PCuEq s0 s (powidf2LoopCostOf false (s.regs 0) (s.regs 7) (nOf s0) (powidf2Log (s.regs 9)))
def XI49 (s0 s : State) : Prop :=
  I49 s0 s ∧ PCuEq s0 s (powidf2TrailCostOf true (s.regs 6) (nOf s0) (powidf2Log (s.regs 7)))
def XI59 (s0 s : State) : Prop :=
  I59 s0 s ∧
    PCuEq s0 s (powidf2LoopCostOf true (s.regs 0) (s.regs 6) (nOf s0) (powidf2Log (s.regs 7)))

/-- The variant of every loop head: the CUs left minus the CUs the return will leave (the
cost behind `cuv`, which nothing unfolds, so that the symbolic execution does not evaluate
it). -/
def PRem (s0 s : State) : Nat := s.cu - (s0.cu - Builtins.Udivmod128.cuv (pcost s0))

/-- `__muldf3`'s exact spec as a call summary: its code at slot 80 of the local program
(`Generated.Code.powidf2.len`, a literal so that the call's target matches it). -/
def mulCall : CallSpec powidf2Q :=
  ⟨80, Muldf3.muldf3ExactSpec, Muldf3.muldf3_cu_exact_at _ _ powidf2Q_muldf3⟩

/-- `__divdf3`'s exact spec as a call summary: its code at slot 358 of the local program
(`Generated.Code.powidf2.len + Generated.Code.muldf3.len`). -/
def divCall : CallSpec powidf2Q :=
  ⟨358, Divdf3.divdf3ExactSpec, Divdf3.divdf3_cu_exact_at _ _ powidf2Q_divdf3⟩

/-- The loop heads with the invariants `XI…`, the variant `PRem`, and the exact specs of the
callees. -/
def annX (e : Nat) : Annot powidf2Q where
  cuts := [e + 17, e + 27, e + 49, e + 59]
  inv := fun j =>
    if j = e + 17 then some XI17 else if j = e + 27 then some XI27
    else if j = e + 49 then some XI49 else if j = e + 59 then some XI59 else none
  variant := fun _ => some PRem
  calls := fun j =>
    if j = e + 19 ∨ j = e + 29 ∨ j = e + 37 ∨ j = e + 51 ∨ j = e + 61 ∨ j = e + 69 then
      some mulCall
    else if j = e + 76 then some divCall
    else none

/-- The exponent is negative (the entry's case split). -/
def negB (s0 : State) : Prop := ((s0.regs 2).setWidth 32).toInt < 0

/-- The CU clause as an equation for `s.cu`. -/
theorem pcu_of {s0 s : State} {r : Nat} (hpre : pcost s0 ≤ s0.cu) (h : PCuEq s0 s r) :
    s.cu = s0.cu - pcost s0 + r := by
  unfold PCuEq at h; omega

end Builtins.Float.Powidf2

namespace Builtins.Float.Powidf2

open Lean Meta Elab Tactic in
/-- Clear every hypothesis that is not an equation or inequality between naturals (and that
nothing depends on), so that `omega` on a CU goal reads the CU facts alone, not the path's
large `BitVec` facts. -/
elab "clear_non_nat" : tactic => withMainContext do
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

end Builtins.Float.Powidf2

namespace Builtins.Float.Powidf2

open Lean Meta Elab Tactic in
/-- `omega` on a CU goal, with the cost functions' values (`muldf3CostOf …`,
`powidf2LoopCostOf …`, …) generalized to variables first, so that `omega`'s certificate is
about variables: the kernel, which checks it by evaluation and ignores `@[irreducible]`,
would otherwise unfold the cost functions on their symbolic arguments. The other facts are
cleared (`clear_non_nat`). -/
elab "pw_omega" : tactic => do
  evalTactic (← `(tactic| clear_non_nat))
  evalTactic (← `(tactic| try simp only [pcost] at *))
  -- revert the remaining propositions, so that generalizing the goal covers them
  withMainContext do
    let mut fs : Array FVarId := #[]
    for d in (← getLCtx) do
      if d.isImplementationDetail then continue
      if ← isProp d.type then fs := fs.push d.fvarId
    let (_, g) ← (← getMainGoal).revert fs
    replaceMainGoal [g]
  let heads := #[``Builtins.Float.Muldf3.muldf3CostOf, ``Builtins.Float.Divdf3.divdf3CostOf,
    ``Builtins.Float.Powidf2.powidf2LoopCostOf, ``Builtins.Float.Powidf2.powidf2TrailCostOf,
    ``Builtins.Float.Powidf2.powidf2RestCostOf, ``Builtins.Float.Powidf2.powidf2CostOf]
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

end Builtins.Float.Powidf2

namespace Builtins.Float.Powidf2

/-- `1.0` as the bytecode loads it (a `BitVec 64` literal). -/
theorem powidf2_oneBits : (Ieee754.Binary64.oneBits : BitVec 64) = 4607182418800017408#64 := rfl

end Builtins.Float.Powidf2
