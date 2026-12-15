import Builtins.Udivmod128
import Builtins.Generated.Code.Divdf3
import Builtins.Contains
import Builtins.Float.Divdf3.Impl

/-!
# `__divdf3`, layer 1: the spec and the annotation

`divdf3ImplSpec`: the shipped bytecode of `__divdf3` returns `divdf3Impl a b`
(`Builtins/Float/Divdf3/Impl.lean`) for the bit patterns `a = r1`, `b = r2`. It is
proved by `vcgen_sound_split` with eight cut points (`divdf3_impl` in
`Builtins/Float/Divdf3/Layer1.lean`; each obligation is a theorem of its own, in
`Builtins/Float/Divdf3/{Entry,Round}.lean`).

Every slot is relative to the entry `e` (`e₀` below), and the invariants are named by
that offset (`I50`), so a build that moves the function but leaves its bytes alone needs
no change here.

**Paths.** The body is loop-free with 4,472 paths. The cut points sit at the joins
after each stage, and each invariant says that the live registers hold the
transcription's values at that point, as functions of the entry registers
(`Keep`: the sign in `r3`, and `specialCase a b = none`, at every cut point):

* `e + 50`: after the special cases (the entry obligation covers the nine early
  returns).
* `e + 105`, `e + 160`: `a` (resp. `b`) is subnormal, and `r6` (`r0`) holds the
  `clz64` of its significand bits (from the `0` test or the SWAR count). Cutting here
  keeps the `clz64` expression out of the shift that follows, which `simp` would
  otherwise read in `Nat` bit by bit.
* `e + 113`, `e + 168`: after normalizing `a` (`normExp a`, `normSig a` in `r1`, `r4`),
  resp. `b` (`r5`, `r2`).
* `e + 203`: after the long division and its correction: `r6 = expo`, `r4 = q1`,
  `r5 = q2`, `r7 = remainder0`, `r8` the carry, `r2` what the correction subtracts.
  Sixteen symbolic paths (the bytecode tests `numerator < denominator` twice and
  `remainder >= denominator` twice; half are contradictory). The two `udiv`s divide by
  `(D >> 21) + 1`, never `0`, so the division-by-zero abort is unreachable (there is no
  other abort: LLVM removed the overflow checks).
* `e + 212`: past the `shift >= 64` return, `r1 = rawShift e`; cutting here keeps the
  shift amount a register, so both shift amounts of the rounding have one form
  (`amt_shift`, `amt_halfway`).
* `e + 231`: after rounding: `r0 = roundedSig …`.
* `e + 250`: the slot after the final `goto` (`e + 249`), with invariant `False`, so that
  the symbolic run of that `goto`'s dead fall-through stops there, whatever function the
  linker places next.

**CU bound** (197, `divdf3Spec`'s, the worst feasible path). Each variant bounds the
CUs still needed from its cut point, and depends on the entry state: on whether `a`
(`SubA`) and `b` (`SubB`) are subnormal. The costs between the cuts: entry to `e + 50`
20; normalizing `a` 9 (normal) or 50 + 7 (subnormal, via `e + 105`); normalizing `b` 2
or 43 + 7 (via `e + 160`); the long division at most 34; `e + 203` to `e + 212` 2
(`exponent > 0`) or 9 (else); the rounding at most 25 (22 without an exact tie); the
packing at most 13 (12 for a normal result). So:

* both subnormal: `20 + 57 + 50 + 34 + 2 + 22 + 12 = 197`. A subnormal result and an
  exact tie are infeasible here (`slt_expo_of_sub`, `slt_sext_expo_of_sub`,
  `no_tie_of_sub` in `Builtins/Float/Divdf3/Tight.lean`); `sub_contra`
  (`Builtins/Float/Divdf3/Round.lean`) refutes those paths.
* otherwise at least one normalization costs 48 less: at most `208 - 48 = 160`.

| cut | `SubA ∧ SubB` | otherwise |
|---|---|---|
| `e + 50` | 177 | 140 |
| `e + 105` (`SubA`) | 127 (`SubB`) | 90 |
| `e + 113` | 120 | 83 (`SubA`, `¬SubB`), 131 (`¬SubA`) |
| `e + 160` (`SubB`) | 77 (`SubA`) | 88 |
| `e + 168` | 70 | 81 |
| `e + 203` | 36 | 47 |
| `e + 212` | 34 | 38 |
| `e + 231` | 12 | 13 |

The `otherwise` column is the old longest remaining path (`e + 168` on), or a bound
using the cheap normalization of the normal operand. `v_close`/`v_split` split each
variant inequality on `SubA`, `SubB` and evaluate it.
-/

open Sbpf Builtins.Udivmod128
set_option linter.unusedSimpArgs false

namespace Builtins.Float.Divdf3

/-- Layer 1 of `__divdf3`: `r0` is the transcription `divdf3Impl` of the entry `r1`,
`r2`; no writes; at most 197 CUs (the bound of `divdf3Spec`). -/
def divdf3ImplSpec : Spec where
  pre _ := True
  post s s' := s'.regs 0 = divdf3Impl (s.regs 1) (s.regs 2)
  writes _ _ := False
  cuBound _ := 197

/-! ### Unfolding the stages on a path -/

theorem normExp_of_sub {x : BitVec 64} (h : expField x = 0#64) :
    normExp x = 12#64 - clz64 (x &&& sigMask) := by
  unfold normExp normalized; split <;> simp_all [normalizeF64]

theorem normSig_of_sub {x : BitVec 64} (h : expField x = 0#64) :
    normSig x = shl (x &&& sigMask) (zext32 (clz64 (x &&& sigMask) + 0xfffffff5#64)) := by
  unfold normSig normalized; split <;> simp_all [normalizeF64]

theorem normExp_of_norm {x : BitVec 64} (h : ¬ expField x = 0#64) : normExp x = expField x := by
  unfold normExp normalized; split <;> simp_all [normalizeF64]

theorem normSig_of_norm {x : BitVec 64} (h : ¬ expField x = 0#64) : normSig x = x &&& sigMask := by
  unfold normSig normalized; split <;> simp_all [normalizeF64]

theorem numer_of_lt {a b : BitVec 64} (h : withImplicit (normSig a) < withImplicit (normSig b)) :
    numer a b = withImplicit (normSig a) <<< 1 := by
  simp [numer, numerShift, shl, h]

theorem numer_of_le {a b : BitVec 64} (h : withImplicit (normSig b) ≤ withImplicit (normSig a)) :
    numer a b = withImplicit (normSig a) := by
  simp [numer, numerShift, shl, BitVec.not_lt.mpr h]

theorem expo_of_lt {a b : BitVec 64} (h : withImplicit (normSig a) < withImplicit (normSig b)) :
    expo a b = 0x3fe#64 + (normExp a - normExp b) := by
  simp [expo, h]

theorem expo_of_le {a b : BitVec 64} (h : withImplicit (normSig b) ≤ withImplicit (normSig a)) :
    expo a b = 0x3ff#64 + (normExp a - normExp b) := by
  simp [expo, BitVec.not_lt.mpr h]

theorem rawShift_of_pos {e : BitVec 64} (h : (0#64).slt e = true) : rawShift e = 2#64 := by
  simp [rawShift, h]

theorem rawShift_of_nonpos {e : BitVec 64} (h : (0#64).slt e = false) : rawShift e = 3#64 - e := by
  simp [rawShift, h]

theorem sub_eq_zero_iff' (x y : BitVec 64) : x - y = 0#64 ↔ x = y := by
  constructor <;> intro h <;> bv_omega

theorem divdf3Impl_of_none {a b : BitVec 64} (h : specialCase a b = none) :
    divdf3Impl a b = roundPack (sign a b) (expo a b) (quotient (numer a b) (denom b))
      (remainder (numer a b) (denom b)) := by
  simp [divdf3Impl, h]

/-- The `shift` amount of the rounding, as `simp` leaves the bytecode's
`x << 32 >> 32` used as a shift (`x = rawShift e`). -/
theorem amt_shift (x : BitVec 64) :
    (x.toNat <<< 32 % 18446744073709551616) >>> 32 % 64 = (zext32 x).toNat % 64 := by
  simp [zext32]

/-- `halfway`'s shift amount, as `simp` leaves the bytecode's `(x - 1) << 32 >> 32`. -/
theorem amt_halfway (x : BitVec 64) :
    (((x.toNat + 18446744073709551615) % 18446744073709551616) <<< 32 % 18446744073709551616) >>>
        32 % 64 = (zext32 (x + 0xffffffffffffffff#64)).toNat % 64 := by
  simp only [zext32, BitVec.toNat_ushiftRight, BitVec.toNat_shiftLeft, Sbpf.toNat_add',
    BitVec.toNat_ofNat]

theorem eq_ite_pos {α : Type} {c : Prop} [Decidable c] {x a b : α} (hc : c) (h : x = a) :
    x = if c then a else b := by
  simp only [hc, ite_true, h]

theorem eq_ite_neg {α : Type} {c : Prop} [Decidable c] {x a b : α} (hc : ¬ c) (h : x = b) :
    x = if c then a else b := by
  simp only [hc, ite_false, h]

/-! ### The invariants (`s0` the entry state, `a = s0.regs 1`, `b = s0.regs 2`) -/

/-- What every cut point keeps: the sign in `r3`, and no special case. -/
def Keep (s0 s : State) : Prop :=
  s.regs 3 = sign (s0.regs 1) (s0.regs 2) ∧ specialCase (s0.regs 1) (s0.regs 2) = none

def I50 (s0 s : State) : Prop :=
  s.regs 1 = s0.regs 1 ∧ s.regs 2 = s0.regs 2 ∧ Keep s0 s

/-- `a` is subnormal: `r4` its significand bits, `r6 = clz64` of them. -/
def I105 (s0 s : State) : Prop :=
  s.regs 0 = sigMask ∧ s.regs 4 = s0.regs 1 &&& sigMask ∧ s.regs 6 = clz64 (s0.regs 1 &&& sigMask) ∧
  expField (s0.regs 1) = 0#64 ∧ s.regs 2 = s0.regs 2 ∧ s.regs 5 = expField (s0.regs 2) ∧ Keep s0 s

def I113 (s0 s : State) : Prop :=
  s.regs 0 = sigMask ∧ s.regs 1 = normExp (s0.regs 1) ∧ s.regs 4 = normSig (s0.regs 1) ∧
  s.regs 2 = s0.regs 2 ∧ s.regs 5 = expField (s0.regs 2) ∧ Keep s0 s

/-- `b` is subnormal: `r2` its significand bits, `r0 = clz64` of them. -/
def I160 (s0 s : State) : Prop :=
  s.regs 1 = normExp (s0.regs 1) ∧ s.regs 4 = normSig (s0.regs 1) ∧
  s.regs 2 = s0.regs 2 &&& sigMask ∧ s.regs 0 = clz64 (s0.regs 2 &&& sigMask) ∧
  expField (s0.regs 2) = 0#64 ∧ Keep s0 s

def I168 (s0 s : State) : Prop :=
  s.regs 1 = normExp (s0.regs 1) ∧ s.regs 4 = normSig (s0.regs 1) ∧
  s.regs 5 = normExp (s0.regs 2) ∧ s.regs 2 = normSig (s0.regs 2) ∧ Keep s0 s

/-- `N` and `D` of the long division. -/
def nOf (s0 : State) : BitVec 64 := numer (s0.regs 1) (s0.regs 2)
def dOf (s0 : State) : BitVec 64 := denom (s0.regs 2)

def I203 (s0 s : State) : Prop :=
  s.regs 6 = expo (s0.regs 1) (s0.regs 2) ∧ s.regs 4 = q1 (nOf s0) (dOf s0) ∧
  s.regs 5 = q2 (nOf s0) (dOf s0) ∧ s.regs 7 = remainder0 (nOf s0) (dOf s0) ∧
  s.regs 8 = remainderCarry (nOf s0) (dOf s0) ∧
  s.regs 2 = (if dOf s0 ≤ remainder0 (nOf s0) (dOf s0) then dOf s0 else 0#64) ∧ Keep s0 s

/-- Past the `shift >= 64` return: `r1 = rawShift e` (`2`, or `3 - e` before its `u32`
conversion). -/
def I212 (s0 s : State) : Prop :=
  s.regs 1 = rawShift (expo (s0.regs 1) (s0.regs 2)) ∧ s.regs 6 = expo (s0.regs 1) (s0.regs 2) ∧
  s.regs 4 = q1 (nOf s0) (dOf s0) ∧ s.regs 5 = q2 (nOf s0) (dOf s0) ∧
  s.regs 7 = remainder0 (nOf s0) (dOf s0) ∧ s.regs 8 = remainderCarry (nOf s0) (dOf s0) ∧
  s.regs 2 = (if dOf s0 ≤ remainder0 (nOf s0) (dOf s0) then dOf s0 else 0#64) ∧
  ¬ 63#64 < zext32 (rawShift (expo (s0.regs 1) (s0.regs 2))) ∧ Keep s0 s

def I231 (s0 s : State) : Prop :=
  s.regs 0 = roundedSig (expo (s0.regs 1) (s0.regs 2)) (quotient (nOf s0) (dOf s0))
    (remainder (nOf s0) (dOf s0)) ∧
  s.regs 6 = expo (s0.regs 1) (s0.regs 2) ∧
  ¬ 63#64 < zext32 (rawShift (expo (s0.regs 1) (s0.regs 2))) ∧ Keep s0 s

/-! ### The variants (`s0` the entry state)

`SubA s0`, `SubB s0`: `a`, resp. `b`, is subnormal (its exponent field is `0`). Each
variant bounds the CUs still needed from its cut point, by the cases of `SubA`/`SubB`.
-/

/-- `a` is subnormal. -/
abbrev SubA (s0 : State) : Prop := expField (s0.regs 1) = 0#64
/-- `b` is subnormal. -/
abbrev SubB (s0 : State) : Prop := expField (s0.regs 2) = 0#64

/-- The CUs still needed at `e + 50` (after the special cases). Irreducible, so that `dsolve`'s
`decide` does not unfold it. -/
@[irreducible] def V50 (s0 _ : State) : Nat := if SubA s0 ∧ SubB s0 then 177 else 140
/-- The CUs still needed at `e + 105` (`a` subnormal, after its `clz64`). Irreducible, so that `dsolve`'s
`decide` does not unfold it. -/
@[irreducible] def V105 (s0 _ : State) : Nat := if SubB s0 then 127 else 90
/-- The CUs still needed at `e + 113` (after normalizing `a`). Irreducible, so that `dsolve`'s
`decide` does not unfold it. -/
@[irreducible] def V113 (s0 _ : State) : Nat := if SubA s0 then (if SubB s0 then 120 else 83) else 131
/-- The CUs still needed at `e + 160` (`b` subnormal, after its `clz64`). Irreducible, so that `dsolve`'s
`decide` does not unfold it. -/
@[irreducible] def V160 (s0 _ : State) : Nat := if SubA s0 then 77 else 88
/-- The CUs still needed at `e + 168` (after normalizing `b`). Irreducible, so that `dsolve`'s
`decide` does not unfold it. -/
@[irreducible] def V168 (s0 _ : State) : Nat := if SubA s0 ∧ SubB s0 then 70 else 81
/-- The CUs still needed at `e + 203` (after the long division). Irreducible, so that `dsolve`'s
`decide` does not unfold it. -/
@[irreducible] def V203 (s0 _ : State) : Nat := if SubA s0 ∧ SubB s0 then 36 else 47
/-- The CUs still needed at `e + 212` (past the `shift >= 64` return). Irreducible, so that `dsolve`'s
`decide` does not unfold it. -/
@[irreducible] def V212 (s0 _ : State) : Nat := if SubA s0 ∧ SubB s0 then 34 else 38
/-- The CUs still needed at `e + 231` (after rounding). Irreducible, so that `dsolve`'s
`decide` does not unfold it. -/
@[irreducible] def V231 (s0 _ : State) : Nat := if SubA s0 ∧ SubB s0 then 12 else 13

/-! ### The annotation -/

def ann (e : Nat) : Annot Builtins.Generated.Code.divdf3.prog where
  cuts := [e + 50, e + 105, e + 113, e + 160, e + 168, e + 203, e + 212, e + 231, e + 250]
  inv := fun j =>
    if j = e + 50 then some I50 else if j = e + 105 then some I105
    else if j = e + 113 then some I113 else if j = e + 160 then some I160
    else if j = e + 168 then some I168 else if j = e + 203 then some I203
    else if j = e + 212 then some I212 else if j = e + 231 then some I231
    else if j = e + 250 then some fun _ _ => False
    else none
  variant := fun j =>
    if j = e + 50 then some V50 else if j = e + 105 then some V105
    else if j = e + 113 then some V113 else if j = e + 160 then some V160
    else if j = e + 168 then some V168 else if j = e + 203 then some V203
    else if j = e + 212 then some V212 else if j = e + 231 then some V231
    else if j = e + 250 then some fun _ _ => 0
    else none

/-! ### Tactics for the obligations -/

open Lean Meta Elab Tactic in
/-- `regs_subst` (`Builtins/Udivmod128.lean`), but rewriting with the latest hypotheses
first: the invariant's clauses `s.regs k = stage …` come after the path conditions in
the context, so a path condition `s.regs k = 0` is rewritten into a fact about the
stage (`expField b = 0`) instead of being used to rewrite the invariant away. -/
elab "regs_subst_rev" : tactic => withMainContext do
  let mut names : Array Name := #[]
  let mut i := 0
  for d in (← getLCtx) do
    if d.isImplementationDetail then continue
    let t ← instantiateMVars d.type
    let some (_, l, r) := t.eq? | continue
    let stateOf (e : Expr) : Option Expr :=
      if e.isAppOfArity ``Sbpf.State.regs 2 then some e.appFn!.appArg! else none
    let pathCond := match stateOf l, stateOf r with
      | some a, some b => a == b
      | _, _ => false
    let mut isEntry := false
    if let some (.fvar id) := stateOf l then
      isEntry := (← id.getDecl).userName == `s0
    if (stateOf l).isSome && !pathCond && !isEntry then
      let n := Name.mkSimple s!"hR{i}"
      i := i + 1
      let g ← getMainGoal
      let g' ← g.rename d.fvarId n
      replaceMainGoal [g']
      names := names.push n
  for n in names.reverse do
    evalTactic (← `(tactic| try simp only [$(mkIdent n):ident] at *))

/-- Execute the paths of an obligation (`lemmas` unfold the invariants), split them,
and substitute the invariants' register values. -/
syntax "dv_run" (" [" Lean.Parser.Tactic.simpArg,* "]")? : tactic
/-- `dv_run` for the entry obligation. -/
syntax "dv_run_entry" (" [" Lean.Parser.Tactic.simpArg,* "]")? : tactic

macro_rules
  | `(tactic| dv_run $[[$args,*]]?) => `(tactic| (
      vc_goal [divdf3ImplSpec, ann]
      vcgen_exec $[[$args,*]]?
      all_goals vsplit
      all_goals vcgen_destruct
      all_goals vcgen_canon
      all_goals try dsolve
      all_goals regs_subst_rev
      all_goals try dsolve))
  | `(tactic| dv_run_entry $[[$args,*]]?) => `(tactic| (
      vc_goal [divdf3ImplSpec, ann]
      vcgen_exec_entry $[[$args,*]]?
      all_goals vsplit
      all_goals vcgen_destruct
      all_goals vcgen_canon
      all_goals try dsolve))

set_option hygiene false in
/-- Close a variant inequality (`cost + Vj ≤ Vi`): split on `SubA`, `SubB` (in the
bytecode's form, `x >>> 52 &&& 0x7ff = 0`), then `omega`, or a contradiction with the
path's own test of the exponent field. -/
macro "v_close" : tactic => `(tactic| (
  simp only [V50, V105, V113, V160, V168, V203, V212, V231, SubA, SubB, expField]
  by_cases hA : s0.regs 1 >>> 52 &&& 0x7ff#64 = 0#64 <;>
  by_cases hB : s0.regs 2 >>> 52 &&& 0x7ff#64 = 0#64 <;>
  (try simp only [hA, hB, and_self, and_true, true_and, and_false, false_and, ite_true,
    ite_false, Nat.reduceAdd, Nat.reduceLeDiff]) <;>
  first
    | omega
    | (exfalso; (try simp only [expField] at *); first | contradiction | simp_all)))

set_option hygiene false in
/-- `v_close` without the closers: split on `SubA`, `SubB` and evaluate the variants.
A path whose cost the variant pays is closed; one it does not pay is left as `False`,
with `hA`, `hB` (both operands subnormal) in context. -/
macro "v_split" : tactic => `(tactic| (
  simp only [V50, V105, V113, V160, V168, V203, V212, V231, SubA, SubB, expField]
  by_cases hA : s0.regs 1 >>> 52 &&& 0x7ff#64 = 0#64 <;>
  by_cases hB : s0.regs 2 >>> 52 &&& 0x7ff#64 = 0#64 <;>
  (try simp only [hA, hB, and_self, and_true, true_and, and_false, false_and, ite_true,
    ite_false, Nat.reduceAdd, Nat.reduceLeDiff])))

/-- Close the clauses of a normalization stage for the operand `x` (`s0.regs 1` or
`s0.regs 2`): the normal case (`normExp_of_norm`), the `clz64` of `0` (`64`), the SWAR
`clz64` (by unfolding it), and the `expField x = 0` path fact. -/
syntax "norm_close" term : tactic

/-- Close the clauses after a subnormal `x`'s `clz64` cut: `normExp_of_sub`/`normSig_of_sub`,
then the zero-extended shift amount `clz - 11`, read in `Nat` by `omega`. -/
syntax "sub_close" term : tactic

macro_rules
  | `(tactic| norm_close $x) => `(tactic| (
      all_goals try simp only [normExp_of_norm (x := $x) (by assumption),
        normSig_of_norm (x := $x) (by assumption)]
      all_goals try rfl
      all_goals try (rw [show $x &&& sigMask = 0#64 from by assumption]; rfl)
      all_goals try (simp only [clz64, popcount64, smear, sigMask]; done)
      all_goals try (simp only [expField]; assumption)))
  | `(tactic| sub_close $x) => `(tactic| (
      all_goals (
        have hx : expField $x = 0#64 := by assumption
        simp only [normExp_of_sub hx, normSig_of_sub hx]
        try simp only [shl, zext32, BitVec.toNat_shiftLeft, BitVec.toNat_ushiftRight,
          Sbpf.toNat_add', BitVec.toNat_ofNat]
        try (refine congrArg (HShiftLeft.hShiftLeft _) ?_
             generalize (clz64 _).toNat = c at *
             simp only [Nat.shiftLeft_eq, Nat.shiftRight_eq_div_pow]
             omega))))

/-- The entry slot (`e` above): the code alone, from slot 0 (`Code.divdf3.prog`). -/
scoped notation "e₀" => (0 : Nat)

/-- The code of `__divdf3` is a leaf: it stays in its slots and calls nothing. -/
theorem divdf3_leaf : Builtins.Generated.Code.divdf3.LeafOk := by leaf_ok

end Builtins.Float.Divdf3
