import Builtins.Float.Divdf3.Round
import Builtins.Float.Divdf3.Cost

/-!
# `__divdf3`: the exact cost, the spec and the annotation

`divdf3ExactSpec`: the bytecode of `__divdf3` returns `divdf3Impl a b` and uses exactly
`divdf3CostOf a b` CUs (`Builtins/Float/Divdf3/Cost.lean`). The annotation is
`divdf3_impl`'s (`Builtins/Float/Divdf3/Annot.lean`: the same cut points and invariants),
each invariant with one more clause, the CU equation `s.cu + cost = s0.cu + rest`, and
the variants the exact CUs still needed (`XR50` … `XR231`, the later stages' costs).
-/

open Sbpf Builtins.Udivmod128
set_option linter.unusedSimpArgs false

namespace Builtins.Float.Divdf3

/-- `divdf3ImplSpec` with the exact cost: the entry needs `divdf3CostOf a b` CUs, and
the return leaves exactly that many fewer. -/
def divdf3ExactSpec : Spec where
  pre s := divdf3CostOf (s.regs 1) (s.regs 2) ≤ s.cu
  post s s' := s'.regs 0 = divdf3Impl (s.regs 1) (s.regs 2) ∧
    s'.cu + divdf3CostOf (s.regs 1) (s.regs 2) = s.cu
  writes _ _ := False
  cuBound s := divdf3CostOf (s.regs 1) (s.regs 2)

/-- The rounding and packing from `e + 203`, on the entry `s0`. -/
abbrev xRP (s0 : State) : Nat :=
  divdf3RoundPackCost (expo (s0.regs 1) (s0.regs 2)) (quotient (nOf s0) (dOf s0))
    (remainder (nOf s0) (dOf s0))

/-! The CUs still needed at each cut point (irreducible: `dsolve`'s `decide` must not
unfold them; `xr_unfold` does). -/

@[irreducible] def XR50 (s0 _ : State) : Nat :=
  divdf3NormACost (s0.regs 1) + divdf3NormBCost (s0.regs 2) + divdf3DivCost (s0.regs 1) (s0.regs 2) + xRP s0
@[irreducible] def XR105 (s0 _ : State) : Nat :=
  7 + divdf3NormBCost (s0.regs 2) + divdf3DivCost (s0.regs 1) (s0.regs 2) + xRP s0
@[irreducible] def XR113 (s0 _ : State) : Nat :=
  divdf3NormBCost (s0.regs 2) + divdf3DivCost (s0.regs 1) (s0.regs 2) + xRP s0
@[irreducible] def XR160 (s0 _ : State) : Nat :=
  7 + divdf3DivCost (s0.regs 1) (s0.regs 2) + xRP s0
@[irreducible] def XR168 (s0 _ : State) : Nat := divdf3DivCost (s0.regs 1) (s0.regs 2) + xRP s0
@[irreducible] def XR203 (s0 _ : State) : Nat := xRP s0
@[irreducible] def XR212 (s0 _ : State) : Nat :=
  divdf3RoundCost (expo (s0.regs 1) (s0.regs 2)) (quotient (nOf s0) (dOf s0))
    (remainder (nOf s0) (dOf s0)) + divdf3PackCost (expo (s0.regs 1) (s0.regs 2))
@[irreducible] def XR231 (s0 _ : State) : Nat := divdf3PackCost (expo (s0.regs 1) (s0.regs 2))

/-- The CU clause: `rest` CUs still needed, so far `cost - rest` used. -/
def CuEq (s0 s : State) (rest : Nat) : Prop :=
  s.cu + divdf3CostOf (s0.regs 1) (s0.regs 2) = s0.cu + rest

def X50 (s0 s : State) : Prop := I50 s0 s ∧ CuEq s0 s (XR50 s0 s)
def X105 (s0 s : State) : Prop := I105 s0 s ∧ CuEq s0 s (XR105 s0 s)
def X113 (s0 s : State) : Prop := I113 s0 s ∧ CuEq s0 s (XR113 s0 s)
def X160 (s0 s : State) : Prop := I160 s0 s ∧ CuEq s0 s (XR160 s0 s)
def X168 (s0 s : State) : Prop := I168 s0 s ∧ CuEq s0 s (XR168 s0 s)
def X203 (s0 s : State) : Prop := I203 s0 s ∧ CuEq s0 s (XR203 s0 s)
def X212 (s0 s : State) : Prop := I212 s0 s ∧ CuEq s0 s (XR212 s0 s)
def X231 (s0 s : State) : Prop := I231 s0 s ∧ CuEq s0 s (XR231 s0 s)

/-- The cut points of `ann`, `e + 250` (after the last `goto`, invariant `False`) included. -/
def annX (e : Nat) : Annot Builtins.Generated.Code.divdf3.prog where
  cuts := [e + 50, e + 105, e + 113, e + 160, e + 168, e + 203, e + 212, e + 231, e + 250]
  inv := fun j =>
    if j = e + 50 then some X50 else if j = e + 105 then some X105
    else if j = e + 113 then some X113 else if j = e + 160 then some X160
    else if j = e + 168 then some X168 else if j = e + 203 then some X203
    else if j = e + 212 then some X212 else if j = e + 231 then some X231
    else if j = e + 250 then some fun _ _ => False
    else none
  variant := fun j =>
    if j = e + 50 then some XR50 else if j = e + 105 then some XR105
    else if j = e + 113 then some XR113 else if j = e + 160 then some XR160
    else if j = e + 168 then some XR168 else if j = e + 203 then some XR203
    else if j = e + 212 then some XR212 else if j = e + 231 then some XR231
    else if j = e + 250 then some fun _ _ => 0
    else none

end Builtins.Float.Divdf3

namespace Builtins.Float.Divdf3

open Lean Meta Elab Tactic in
/-- Revert every hypothesis that mentions one of `consts`. -/
def revertMentioning (consts : Array Name) : TacticM Unit := withMainContext do
  let mut fs : Array FVarId := #[]
  for d in (← getLCtx) do
    if d.isImplementationDetail then continue
    let t ← instantiateMVars d.type
    if consts.any (fun c => (t.find? (·.isConstOf c)).isSome) then fs := fs.push d.fvarId
  let (_, g) ← (← getMainGoal).revert fs
  replaceMainGoal [g]

set_option hygiene false in
/-- Close a branch of `casesGoalIfs` whose case `hc` a hypothesis contradicts (up to `≤`/`<`
flipped), by reducible unification only. -/
macro "hc_close" : tactic => `(tactic| with_reducible first
  | exact absurd hc (by first | assumption | exact BitVec.not_lt.mpr ‹_› | exact BitVec.not_le.mpr ‹_›)
  | exact absurd (by first | assumption | exact BitVec.not_lt.mp ‹_› | exact BitVec.not_le.mp ‹_›) hc
  | exact absurd hc (by simp only [Bool.not_eq_true]; assumption))

set_option hygiene false in
/-- `hc_close` for a closed case (no free variables): `decide` it. -/
macro "hc_decide" : tactic => `(tactic| first
  | exact absurd hc (by decide)
  | exact absurd (by decide) hc)

open Lean Meta Elab Tactic in
/-- Split on the conditions of the `if`s in the goal, one at a time (`by_cases`, the case
`hc` kept in the context), rewriting the goal with the case, and closing the branch at once
when a hypothesis is the case's negation (up to `≤`/`<` flipped). -/
partial def casesGoalIfs (inner : Bool) : TacticM Unit := withMainContext do
  let g ← getMainGoal
  let t ← instantiateMVars (← g.getType)
  let some e := t.find? (fun x => x.isAppOfArity ``ite 5 && !(x.getArg! 1).hasLooseBVars &&
      (!inner || ((x.getArg! 1).find? (·.isAppOfArity ``ite 5)).isNone))
    | return
  let (gT, gF) ← g.byCases (e.getArg! 1) `hc
  let mut out : List MVarId := []
  for g' in [gT.mvarId, gF.mvarId] do
    setGoals [g']
    try
      if (e.getArg! 1).hasFVar then
        Term.withoutErrToSorry (evalTactic (← `(tactic| hc_close)))
      else
        Term.withoutErrToSorry (evalTactic (← `(tactic| hc_decide)))
      continue
    catch _ => pure ()
    evalTactic (← `(tactic| simp only [$(mkIdent `hc):ident, ite_true, ite_false, ↓reduceIte,
        not_false_eq_true, not_true_eq_false, reduceCtorEq]))
    for g'' in (← getGoals) do
      setGoals [g'']
      casesGoalIfs inner
      out := out ++ (← getGoals)
  setGoals out

open Lean Elab Tactic in
/-- Fail on a CU goal (one that mentions `divdf3CostOf` or a variant `XR…`): `dsolve`'s
closers (`acc_tac`'s assumption search in particular) are slow on them, and `xcu` closes
them. -/
elab "not_cost" : tactic => do
  let ty ← instantiateMVars (← (← getMainGoal).getType)
  let names := [``divdf3CostOf, ``XR50, ``XR105, ``XR113, ``XR160, ``XR168, ``XR203, ``XR212,
    ``XR231]
  if (ty.find? (fun e => names.any e.isConstOf)).isSome then throwError "not_cost: a CU goal"

/-- `dv_run` for `annX`: execute the paths, split them, substitute the invariants' register
values, with `dsolve` kept off the CU goals (`not_cost`). -/
syntax "dx_run" (" [" Lean.Parser.Tactic.simpArg,* "]")? : tactic

macro_rules
  | `(tactic| dx_run $[[$args,*]]?) => `(tactic| (
      vc_goal [divdf3ExactSpec, annX]
      vcgen_exec $[[$args,*]]?
      all_goals vsplit
      all_goals vcgen_destruct
      all_goals vcgen_canon
      all_goals try (not_cost; dsolve)
      all_goals regs_subst_rev
      all_goals try (not_cost; dsolve)))

/-- Revert the CU facts (`divdf3CostOf`: the entry's `pre`, the cut's CU clause), then split
the `if`s of the goal. -/
elab "cases_cost_ifs" : tactic => do
  revertMentioning #[``divdf3CostOf]
  casesGoalIfs false

/-- `cases_cost_ifs`, splitting the innermost conditions first (an `if` whose condition is
itself an `if`, as `specialCase … = none`). -/
elab "cases_cost_ifs_inner" : tactic => do
  revertMentioning #[``divdf3CostOf]
  casesGoalIfs true

/-- Close a CU goal of `annX`'s obligations (the CU clause of the next invariant, the
post's CU equation, or a variant inequality): unfold the variants to sums of the stages'
costs (and `lemmas`: the stage the path ran, in the path tests' form), evaluate the
stages' `if`s against the path's tests, and `omega` (the entry's `divdf3CostOf ≤ s0.cu` and
the cut's CU clause among the facts). -/
syntax "xcu" (" [" Lean.Parser.Tactic.simpArg,* "]")? : tactic

macro_rules
  | `(tactic| xcu $[[$args,*]]?) => do
    let args := args.map (·.getElems) |>.getD #[]
    `(tactic| (
      simp only [XR50, XR105, XR113, XR160, XR168, XR203, XR212, XR231, divdf3NormACost,
        divdf3NormBCost, expField, sigMask, $args,*] at *
      cases_cost_ifs
      all_goals (intros; omega)))

end Builtins.Float.Divdf3

namespace Builtins.Float.Divdf3

/-- `xcu` with `simp_all` as the last closer, for an obligation whose path tests are still
on the registers (before `regs_subst_rev`). -/
macro "xcu_sa" : tactic => `(tactic| (
  simp only [XR50, XR105, XR113, XR160, XR168, XR203, XR212, XR231, divdf3NormACost,
    divdf3NormBCost, expField, sigMask] at *
  cases_cost_ifs
  all_goals (intros; first | omega | (simp_all; done))))

end Builtins.Float.Divdf3

namespace Builtins.Float.Divdf3

/-- The cost as the special cases' (20 when there is none) plus the rest (`XR50`) when
there is none: the form the entry obligation evaluates. -/
theorem divdf3CostOf_eq (s0 s : State) :
    divdf3CostOf (s0.regs 1) (s0.regs 2) = divdf3SpecialCost (s0.regs 1) (s0.regs 2) +
      (if specialCase (s0.regs 1) (s0.regs 2) = none then XR50 s0 s else 0) := by
  unfold divdf3CostOf XR50
  split
  · simp_all
  · simp only [*, xRP, nOf, dOf, ite_true]; omega

end Builtins.Float.Divdf3

namespace Builtins.Float.Divdf3

open Lean Elab Tactic in
/-- Revert the CU facts (`divdf3CostOf`), so that a `simp only [*]` rewrites the goal with
the path's tests alone. -/
elab "revert_cost_facts" : tactic => revertMentioning #[``divdf3CostOf]

end Builtins.Float.Divdf3
