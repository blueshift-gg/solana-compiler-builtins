import Builtins.Float.Addsf3.Impl
import Sbpf.VcgenTac
import Sbpf.VcSplit
import Builtins.Udivmod128
import Builtins.Generated.Code.Addsf3
import Builtins.Contains

/-!
# `__addsf3`: the annotation for `addsf_impl`

`addsf_impl` (`Builtins/Float/Addsf3/Layer1.lean`) proves that the shipped bytecode of
`__addsf3` (`Builtins.Generated.Code.addsf3`, from slot `e = 0` of its local program, 87 CUs on its longest path, which
an input takes: `Addsf3/Worst.lean`) computes the transcription `addsfImpl`
(`Builtins/Float/Addsf3/Impl.lean`). This file has the annotation `addsf_ann` (cut
points, invariants, variants) and the tactic that closes the obligations. Slots are
relative to `e`.

**Cut points** at the joins after each stage, so that each obligation has few paths:
`e + 14` (the operands ordered: `x` in `r0`, `y` in `r3`), `e + 26` (no special case),
`e + 37` (both significands and `y`'s exponent: `addsfD`), `e + 60` (the rounding path,
`addsfHot`), `e + 104` (the cancellation path, `addsfCold`), `e + 116` and `e + 131`
(within its normalization). Each invariant `Ij` says that the result `addsfImpl a b` is
the transcription's next stage applied to the live registers, and gives the registers the
code ahead reads. `e + 165` is the slot after the last instruction (a `goto`): its
invariant is `False`, so that the symbolic run of that `goto`'s dead fall-through stops
there instead of running into the next function.

**Variants**: the longest path from each cut point to the `exit` (constants, from
`make proof-aid ARGS="cfg addsf3 --cuts …"`): 87 from the entry, 73, 66, 52, 21, 33, 23
and 11. The bound is the longest syntactic path, and an input takes it, so it is tight.
-/

open Sbpf
set_option linter.unusedSimpArgs false

namespace Builtins.Float.Addsf3

/-- At `e + 14`: `x` in `r0`, `y` in `r3`, the operands zero-extended in `r1`, `r2`. -/
def addsf_I14 (s0 s : State) : Prop :=
  addsfImpl (s0.regs 1) (s0.regs 2) = addsfXY (s.regs 0) (s.regs 3) ∧
  s.regs 0 ^^^ s.regs 3 = s.regs 2 ^^^ s.regs 1

/-- At `e + 26`: no special case; `x ^ y` in `r2`, `|x|` in `r4`, `|y|` in `r5`. -/
def addsf_I26 (s0 s : State) : Prop :=
  addsfImpl (s0.regs 1) (s0.regs 2) = addsfMain (s.regs 0) (s.regs 3) ∧
  s.regs 2 = s.regs 0 ^^^ s.regs 3 ∧ s.regs 4 = s.regs 0 &&& 0x7fffffff#64 ∧
  s.regs 5 = s.regs 3 &&& 0x7fffffff#64

/-- At `e + 37`: `x` in `r0`, its sign in `r1`, `x ^ y` in `r2`, `y`'s significand in `r3`,
`|x|` in `r4`, `y`'s exponent in `r5`. -/
def addsf_I37 (s0 s : State) : Prop :=
  addsfImpl (s0.regs 1) (s0.regs 2) =
    addsfD (s.regs 0) (s.regs 1) (decide (s.regs 2 < 0x80000000#64)) (s.regs 4) (s.regs 5)
      (s.regs 3)

/-- At `e + 60`: the rounding path; the sign in `r1`, `e` in `r2`, `z` in `r3`, `2^61` in
`r4`. -/
def addsf_I60 (s0 s : State) : Prop :=
  addsfImpl (s0.regs 1) (s0.regs 2) = addsfHot (s.regs 1) (s.regs 2) (s.regs 3) ∧
  s.regs 4 = 0x2000000000000000#64

/-- At `e + 104`: the cancellation path. -/
def addsf_I104 (s0 s : State) : Prop :=
  addsfImpl (s0.regs 1) (s0.regs 2) = addsfCold (s.regs 1) (s.regs 2) (s.regs 3)

/-- At `e + 116`: the normalization's step by 3. -/
def addsf_I116 (s0 s : State) : Prop :=
  addsfImpl (s0.regs 1) (s0.regs 2) = addsfC3 (s.regs 1) (s.regs 2) (s.regs 3)

/-- At `e + 131`: normalized, the exit. -/
def addsf_I131 (s0 s : State) : Prop :=
  addsfImpl (s0.regs 1) (s0.regs 2) = addsfExit (s.regs 1) (s.regs 2) (s.regs 3)

/-- The annotation. -/
def addsf_ann (e : Nat) : Annot Builtins.Generated.Code.addsf3.prog where
  cuts := [e + 14, e + 26, e + 37, e + 60, e + 104, e + 116, e + 131, e + 165]
  inv := fun j =>
    if j = e + 14 then some addsf_I14 else if j = e + 26 then some addsf_I26
    else if j = e + 37 then some addsf_I37 else if j = e + 60 then some addsf_I60
    else if j = e + 104 then some addsf_I104 else if j = e + 116 then some addsf_I116
    else if j = e + 131 then some addsf_I131 else if j = e + 165 then some (fun _ _ => False)
    else none
  variant := fun j =>
    if j = e + 14 then some (fun _ _ => 73) else if j = e + 26 then some (fun _ _ => 66)
    else if j = e + 37 then some (fun _ _ => 52) else if j = e + 60 then some (fun _ _ => 21)
    else if j = e + 104 then some (fun _ _ => 33) else if j = e + 116 then some (fun _ _ => 23)
    else if j = e + 131 then some (fun _ _ => 11) else if j = e + 165 then some (fun _ _ => 0)
    else none

/-! ## Closing the obligations -/

/-- A shift amount masked with `& 63`. -/
theorem addsf_and63 (x : BitVec 64) : (x &&& 63#64).toNat % 64 = x.toNat % 64 := by
  have : (x &&& 63#64).toNat = x.toNat % 64 := by
    rw [BitVec.toNat_and]; exact Nat.and_two_pow_sub_one_eq_mod _ 6
  rw [this]; omega

/-- The bytecode's `2^61 > z` as the transcription's test. -/
theorem addsf_lt_2p61 (x : BitVec 64) :
    x < 0x2000000000000000#64 ↔ ¬ 0x1fffffffffffffff#64 < x := by
  constructor <;> intro h <;> bv_omega

open Lean Elab Tactic Meta in
/-- Clear every hypothesis that mentions `addsfImpl`. -/
scoped elab "addsf_clear_impl" : tactic => withMainContext do
  let mut g ← getMainGoal
  for d in (← getLCtx) do
    if d.isImplementationDetail then continue
    if (← instantiateMVars d.type).find? (·.isConstOf ``addsfImpl) |>.isSome then
      g ← g.clear d.fvarId
  replaceMainGoal [g]

/-- On a goal `addsfImpl a b = X` (or `X = addsfImpl a b`) with a hypothesis
`addsfImpl a b = Y` (an invariant's first clause): the goal `Y = X`, without the
hypotheses about `addsfImpl`. -/
scoped macro "addsf_use_inv" : tactic => `(tactic| (
  first
    | with_reducible refine Eq.trans ‹addsfImpl _ _ = _› ?_
    | with_reducible refine Eq.symm (Eq.trans ‹addsfImpl _ _ = _› ?_)
  addsf_clear_impl))

/-- `vc_run` with this file's annotation and invariants, keeping shift amounts in the form
`n.toNat % 64` (the `toNat` lemmas that would push them into `Nat` arithmetic left out).
`vc_run` passes the lemmas to a `simp only` before its `simp`; each left-out lemma is added
before it is erased so that the `simp only` (which does not have it) does not warn: the
pair is a no-op there, and an erasure in the `simp`. -/
scoped syntax "addsf_run" : tactic

macro_rules
  | `(tactic| addsf_run) => `(tactic| vc_run [addsfImplSpec, addsf_ann, addsf_I14, addsf_I26,
      addsf_I37, addsf_I60, addsf_I104, addsf_I116, addsf_I131,
      Sbpf.toNat_add', Sbpf.toNat_sub', Sbpf.toNat_mul', BitVec.toNat_shiftLeft,
      BitVec.toNat_ushiftRight, BitVec.toNat_and, BitVec.toNat_neg,
      -Sbpf.toNat_add', -Sbpf.toNat_sub', -Sbpf.toNat_mul', -BitVec.toNat_shiftLeft,
      -BitVec.toNat_ushiftRight, -BitVec.toNat_and, -BitVec.toNat_neg])

/-- After `addsf_run`: split the paths; a goal about the result (`addsfImpl a b` against the
next invariant's stage, or against `r0` at an `exit`) goes through `addsf_use_inv`, unfolds
the stages `defs`, and decides their `if`s by the path conditions; what is left is closed
by `bv_omega` (the bytecode's forms of the same values, or a contradictory path). The other
clauses of an invariant: `simp_all` or `bv_omega`. -/
scoped syntax "addsf_close" (" [" Lean.Parser.Tactic.simpArg,* "]")? : tactic

macro_rules
  | `(tactic| addsf_close $[[$args,*]]?) => do
    let args := args.map (·.getElems) |>.getD #[]
    `(tactic| (
      all_goals vcgen_split
      all_goals vcgen_destruct
      all_goals vcgen_canon
      all_goals regs_subst
      all_goals (repeat' apply And.intro)
      all_goals first
        | done
        | ((try addsf_use_inv)
           (try simp only [$args,*])
           (try simp only [← BitVec.not_lt, addsf_lt_2p61, Classical.not_not] at *)
           (try simp (config := { decide := true }) only [*, ↓reduceIte, ← BitVec.shiftLeft_add,
             Nat.reduceAdd, addsf_and63, decide_true, decide_false, Bool.false_eq_true,
             ite_true, ite_false, true_and, and_true, not_false_eq_true])
           first
             | done
             | (with_reducible rfl)
             | (exact BitVec.xor_comm _ _)
             | (exfalso; bv_omega)
             | bv_omega
             | (intros; first | (exfalso; bv_omega) | bv_omega)
             | (simp_all; done))))

/-- The entry slot: the code alone, from slot 0 (`Code.addsf3.prog`). -/
scoped notation "e₀" => (0 : Nat)

/-- The code of `__addsf3` is a leaf: it stays in its slots and calls nothing. -/
theorem addsf3_leaf : Builtins.Generated.Code.addsf3.LeafOk := by leaf_ok

end Builtins.Float.Addsf3
