import Builtins.Float.Mulsf3.Annot
import Builtins.Float.Mulsf3.Cost
import Builtins.Udivmod128

/-!
# `__mulsf3`: the exact cost, the spec and the annotation

`mulsf3ExactSpec`: the bytecode of `__mulsf3` returns `mulsf3Impl a b` and uses exactly
`mulsf3CostOf a b` CUs (`Builtins/Float/Mulsf3/Cost.lean`). The annotation has
`mulsf3_impl`'s cut points (`Builtins/Float/Mulsf3/Annot.lean`): each invariant is
`mulsf3Annot`'s and the CU clause `s.cu + cost = s0.cu + rest`, `rest` the cost function
of the same stage on the live registers (`mulsfSpecialCost`, `mulsfFrom99Cost`,
`mulsfFrom117Cost`); `e + 161` keeps the invariant `False`. The variant of every cut point
is the CUs left minus the CUs the return will leave (`MsRem`), the cost behind
`Udivmod128.cuv`, so that the symbolic execution carries no cost function (as for
`__muldf3`, `Builtins/Float/Muldf3/ExactAnnot.lean`).
-/

namespace Builtins.Float.Mulsf3

open Sbpf

/-- `mulsf3ImplSpec` with the exact cost: the entry needs `mulsf3CostOf a b` CUs, and the
return leaves exactly that many fewer. -/
def mulsf3ExactSpec : Spec where
  pre s := mulsf3CostOf (s.regs 1) (s.regs 2) ≤ s.cu
  post s s' := s'.regs 0 = mulsf3Impl (s.regs 1) (s.regs 2) ∧
    s'.cu + mulsf3CostOf (s.regs 1) (s.regs 2) = s.cu
  writes _ _ := False
  cuBound s := mulsf3CostOf (s.regs 1) (s.regs 2)

/-- The CU clause: `rest` CUs still needed. -/
def MsCuEq (s0 s : State) (rest : Nat) : Prop :=
  s.cu + mulsf3CostOf (s0.regs 1) (s0.regs 2) = s0.cu + rest

def MsI40 (s0 s : State) : Prop :=
  (mulsfSpecial (s.regs 1) (s.regs 2) = mulsf3Impl (s0.regs 1) (s0.regs 2) ∧
    (0xfd#64 < mulsfE1 (s.regs 1) ∨ 0xfd#64 < mulsfE1 (s.regs 2))) ∧
  MsCuEq s0 s (mulsfSpecialCost (s.regs 1) (s.regs 2))

def MsI99 (s0 s : State) : Prop :=
  (mulsfFrom99 (s.regs 4) (s.regs 2) (s.regs 1) (s.regs 5) (s.regs 3) =
      mulsf3Impl (s0.regs 1) (s0.regs 2) ∧
    s.regs 4 ≠ 0#64 ∧ s.regs 4 < 0x800000#64) ∧
  MsCuEq s0 s (mulsfFrom99Cost (s.regs 4) (s.regs 2) (s.regs 1) (s.regs 5))

def MsI117 (s0 s : State) : Prop :=
  mulsfFrom117 (s.regs 4) (s.regs 5) (s.regs 1) (s.regs 3) = mulsf3Impl (s0.regs 1) (s0.regs 2) ∧
  MsCuEq s0 s (mulsfFrom117Cost (s.regs 4) (s.regs 5) (s.regs 1))

/-- The variant of every cut point: the CUs left minus the CUs the return will leave. -/
def MsRem (s0 s : State) : Nat :=
  s.cu - (s0.cu - Builtins.Udivmod128.cuv (mulsf3CostOf (s0.regs 1) (s0.regs 2)))

/-- `mulsf3Annot`'s cut points, with the invariants `MsI…` and the variant `MsRem`. -/
def mulsf3AnnX (e : Nat) : Annot Builtins.Generated.Code.mulsf3.prog where
  cuts := [e + 40, e + 99, e + 117, e + 161]
  inv := fun j =>
    if j = e + 40 then some MsI40 else if j = e + 99 then some MsI99
    else if j = e + 117 then some MsI117 else if j = e + 161 then some fun _ _ => False
    else none
  variant := fun _ => some MsRem

/-- The CU clause as an equation for `s.cu` (the entry's `pre` gives `cost ≤ s0.cu`). -/
theorem mulsf3_cu_of {s0 s : State} {r : Nat} (hpre : mulsf3CostOf (s0.regs 1) (s0.regs 2) ≤ s0.cu)
    (h : MsCuEq s0 s r) : s.cu = s0.cu - mulsf3CostOf (s0.regs 1) (s0.regs 2) + r := by
  unfold MsCuEq at h; omega

/-- The invariant hypothesis `h` (`I` its definition) of a cut point's obligation,
unfolded, with the cut state's registers read off. -/
macro "mulsfx_inv" h:ident I:ident : tactic => `(tactic|
  simp only [Sbpf.Annot.invAt, mulsf3AnnX, Nat.add_left_cancel_iff, Nat.reduceEqDiff, ite_true,
    ite_false, Option.elim, $I:ident, Sbpf.cutState, Sbpf.reduceFinValLit, reduceIte] at $h:ident)

open Lean Meta Elab Tactic in
/-- `omega` on a CU goal, with the cost functions' values generalized to variables first
(the kernel, which checks `omega`'s certificate by evaluation and ignores
`@[irreducible]`, would otherwise unfold them on their symbolic arguments), and every
hypothesis that is not about naturals cleared. -/
elab "mulsf_cu_omega" : tactic => do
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
  let heads := #[``mulsf3CostOf, ``mulsfSpecialCost, ``mulsfFrom99Cost, ``mulsfFrom117Cost,
    ``mulsfNormCost, ``mulsfNorm8Cost, ``mulsfNorm4Cost, ``mulsfNorm2Cost, ``mulsfNorm1Cost,
    ``mulsfHotFinCost, ``mulsfHotHTCost, ``mulsfSubHTCost, ``mulsfStickyCost]
  let mut n := 0
  repeat
    let g ← getMainGoal
    let t ← instantiateMVars (← g.getType)
    let some e := t.find? (fun x => heads.any (x.getAppFn.isConstOf ·) && !x.hasLooseBVars)
      | break
    let (_, g') ← withReducible <| g.generalize #[{ expr := e, xName? := Name.mkSimple s!"c{n}" }]
    replaceMainGoal [g']
    n := n + 1
  evalTactic (← `(tactic| (intros; omega)))

open Lean Meta Elab Tactic in
/-- Clear every hypothesis about CUs (mentioning `State.cu` or a cost function of
`__mulsf3`), so that a closer of a result goal (`simp [*]`, `omega`) does not pick them
up: the kernel would unfold the cost functions to check a proof that mentions them. -/
elab "mulsf_clear_cu" : tactic => withMainContext do
  let heads := #[``Sbpf.State.cu, ``mulsf3CostOf, ``mulsfSpecialCost, ``mulsfFrom99Cost,
    ``mulsfFrom117Cost, ``mulsfNormCost, ``mulsfNorm8Cost, ``mulsfNorm4Cost, ``mulsfNorm2Cost,
    ``mulsfNorm1Cost, ``mulsfHotFinCost, ``mulsfHotHTCost, ``mulsfSubHTCost, ``mulsfStickyCost]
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

end Builtins.Float.Mulsf3

namespace Builtins.Float.Mulsf3

/-- The CU goals of a cut point's obligation: unfold the stage's cost (`costs`, with the
transcription's `defs` for the arguments of the next stage's cost) along the path's tests,
then `mulsf_cu_omega`. -/
syntax (name := mulsfxCu) "mulsfx_cu" " [" Lean.Parser.Tactic.simpArg,* "]" : tactic

set_option hygiene false in
macro_rules
  | `(tactic| mulsfx_cu [$costs,*]) => do
    let cargs := costs.getElems
    `(tactic| (
  all_goals vcgen_split
  all_goals vcgen_destruct
  all_goals vcgen_canon
  all_goals try (mulsf_clear_cu
                 simp only [mulsfE1, BitVec.lt_def, BitVec.le_def, ne_eq, BitVec.toNat_eq,
                   mulsf_toNat_exp, mulsf_toNat_abs, mulsf_toNat_frac, mulsf_toNat_field,
                   Sbpf.toNat_add', BitVec.toNat_shiftLeft, Nat.shiftLeft_eq,
                   BitVec.toNat_ofNat] at *
                 omega)
  all_goals (try simp only [← BitVec.not_lt] at *)
  all_goals mulsf_eqtrue
  all_goals first
    | (with_reducible assumption)
    | (mulsf_clear_cu; simp [$cargs,*, *]; done)
    | ((try simp only [hcu])
       simp only [$cargs,*]
       (try simp only [*, ite_true, ite_false, ite_not, eq_self_iff_true, Bool.false_eq_true,
         Bool.true_eq_false, not_false_eq_true, not_true_eq_false, ↓reduceIte])
       mulsf_cu_omega)
    | (simp [$cargs,*, *] <;> mulsf_cu_omega)))

end Builtins.Float.Mulsf3
