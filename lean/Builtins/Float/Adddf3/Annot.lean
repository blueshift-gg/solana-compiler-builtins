import Builtins.Float.Adddf3.Cost
import Builtins.Udivmod128
import Builtins.Generated.Code.Adddf3
import Builtins.Contains

/-!
# `__adddf3`: the annotation for `adddf3_impl`

`adddf3_impl` (`Builtins/Float/Adddf3/Layer1.lean`) proves that the shipped bytecode of
`__adddf3` (`Builtins.Generated.Code.adddf3`, from slot `e = 0` of its local program, 250 CUs on its longest syntactic
path, 236 on its most expensive feasible one, 17,728 paths from the entry to an `exit`) computes the transcription `adddf3Impl`
(`Builtins/Float/Adddf3/Impl.lean`). This file has the annotation `ann` (cut points,
invariants, variants), the lemmas the obligations need, and the tactics that execute and
close them. Slots are relative to `e`.

**Cut points** at the joins after each stage, so that each obligation has at most 9
paths: `e + 165` (the special cases) and `e + 17` (none applies, also reached from
`e + 165`), `e + 22` (after the swap), `e + 87` (after `a`'s normalization), `e + 142`
(after `b`'s), `e + 150` (after the alignment), `e + 196` (the subtraction), `e + 252`
(after the sum or difference), `e + 278` (before packing). Each invariant `Ij` says that
the result `adddf3Impl a b` is the transcription's next stage applied to the live
registers (and gives the registers and facts the code ahead reads), so an obligation
unfolds one stage and matches its branches with the paths. `e + 318` is the slot after
the last instruction (a `goto` back to `e + 17`): `simp` would execute that `goto`'s
not-taken continuation into the next function, so the cut point stops it, with invariant
`False`.

**Variants** (path-sensitive): at each cut point of the finite path, the cost function of
the stage its invariant names, applied to the same live registers
(`Builtins/Float/Adddf3/Cost.lean`): `finiteCost a b` at `e + 17`, `orderedCost` at
`e + 22`, `bCost` at `e + 87`, `normalizedCost` at `e + 142`, `alignedCost` at `e + 150`,
`subCost` at `e + 196`, `roundPackCost` at `e + 252`, `packCost` at `e + 278`. Each is
written after its stage, with the same `if`s, so an obligation unfolds it and matches its
branches with the paths exactly as for the result (each path pays the CUs the function
adds on that branch, or fewer). `e + 165` (the special cases) has `15`, its longest path
to an `exit`; its path back to `e + 17` contradicts the entry test (`I165`), so it pays
nothing. The entry takes 14 CUs to `e + 17` (or at most 14 to `e + 165`), and
`finiteCost_le` (`Builtins/Float/Adddf3/CostBound.lean`) bounds `finiteCost` by 222 on
the operands the entry test lets through, so the bound comes out at 236: the arithmetic
of which branches can occur together (two subnormal operands never round a tie) is all
in that theorem about the transcription.

**`leading_zeros`** is inlined three times (smear, then SWAR popcount). The `fold_*` `rfl`
lemmas, given to the symbolic execution, fold it back into `clz64 x` step by step, so
path terms stay small.

**Shift amounts**: the execution keeps `n.toNat % 64` (the `toNat` lemmas that would turn
it into `Nat` arithmetic are left out), and `zext32_mod64`, `shamt11`, `add_m8`, `add_m1`,
`shamt_den`, `and63_mod64`, `neg_mod64` rewrite the bytecode's forms (32-bit zero extensions, `& 63`,
`+ 0xfffffff5`, `neg`) to the transcription's.
-/

open Sbpf
set_option linter.unusedSimpArgs false

namespace Builtins.Float.Adddf3

/-! ## Folding the inlined `leading_zeros` back into `clz64`

The symbolic execution builds the smear and the SWAR popcount one register write at a
time; these `rfl` lemmas (passed to `vcgen_exec`) fold each step as soon as it appears,
so that the path terms contain `clz64 x` instead of its 500-fold expansion. -/

theorem fold_smearStep (x : BitVec 64) (k : Nat) : x ||| x >>> k = smearStep x k := rfl
theorem fold_smear (x : BitVec 64) :
    smearStep (smearStep (smearStep (smearStep (smearStep (smearStep x 1) 2) 4) 8) 16) 32 =
      smear x := rfl
theorem fold_pcPairs (x : BitVec 64) :
    x - (x >>> 1 &&& 0x5555555555555555#64) = pcPairs x := rfl
theorem fold_pcNibbles (x : BitVec 64) :
    (x &&& 0x3333333333333333#64) + (x >>> 2 &&& 0x3333333333333333#64) = pcNibbles x := rfl
theorem fold_pcBytes (x : BitVec 64) :
    (x + x >>> 4) &&& 0x0f0f0f0f0f0f0f0f#64 = pcBytes x := rfl
theorem fold_popcount (x : BitVec 64) :
    (pcBytes (pcNibbles (pcPairs x)) * 0x0101010101010101#64) >>> 56 = popcount x := rfl
theorem fold_clz64 (x : BitVec 64) :
    popcount (smear x ^^^ 0xffffffffffffffff#64) = clz64 x := rfl

/-- The count for `0` (the bytecode's `sig == 0` branch sets it to 64 directly). -/
theorem clz64_zero : clz64 0#64 = 64#64 := by decide

/-! ## Shift amounts and bit facts -/

/-- A 32-bit zero extension (`(x << 32) >> 32`) does not change a shift amount mod 64. -/
theorem zext32_mod64 (x : BitVec 64) : ((x <<< 32) >>> 32).toNat % 64 = x.toNat % 64 := by
  simp only [BitVec.toNat_ushiftRight, BitVec.toNat_shiftLeft, Nat.shiftLeft_eq,
    Nat.shiftRight_eq_div_pow]
  omega

/-- `normalize_f64`'s shift, `(clz + 0xfffffff5) as u32`, mod 64 (after `zext32_mod64`). -/
theorem shamt11 (x : BitVec 64) :
    (x + 4294967285#64).toNat % 64 = (x - 11#64).toNat % 64 := by
  bv_omega

/-- The subtraction's `clz - 8`, as the bytecode adds it. -/
theorem add_m8 (x : BitVec 64) : x + 18446744073709551608#64 = x - 8#64 := by bv_omega

/-- The bytecode's `-1` added in the subnormal shift. -/
theorem add_m1 (x : BitVec 64) : x + 18446744073709551615#64 = x - 1#64 := by bv_omega

/-- The subnormal sticky shift: `e - 1` (the bytecode's `(e + -1) & 63`, after
`and63_mod64`) is `64 - (1 - e)` mod 64. -/
theorem shamt_den (x : BitVec 64) :
    (x - 1#64).toNat % 64 = (64#64 - (1#64 - x)).toNat % 64 := by
  bv_omega

/-- The alignment's sticky shift: the bytecode's `-align` (`neg`) is `64 - align` mod 64. -/
theorem neg_mod64 (x : BitVec 64) : (-x).toNat % 64 = (64#64 - x).toNat % 64 := by
  bv_omega

/-- A shift amount masked with `& 63`. -/
theorem and63_mod64 (x : BitVec 64) : (x &&& 63#64).toNat % 64 = x.toNat % 64 := by
  have : (x &&& 63#64).toNat = x.toNat % 64 := by
    rw [BitVec.toNat_and]; exact Nat.and_two_pow_sub_one_eq_mod _ 6
  rw [this]; omega

/-- `(sig | implicit_bit) << 3`, as the bytecode computes it (`sig << 3 | 1 << 55`). -/
theorem or_shl3 (x : BitVec 64) :
    (x ||| 0x10000000000000#64) <<< 3 = x <<< 3 ||| 0x80000000000000#64 := by
  rw [BitVec.shiftLeft_or_distrib]; rfl

/-- The sign bit is clear iff the value is below `2^63`. -/
theorem and_signBit_eq_zero (x : BitVec 64) :
    x &&& 0x8000000000000000#64 = 0#64 ↔ x.toNat < 2 ^ 63 := by
  have e : (0x8000000000000000#64 : BitVec 64) = BitVec.twoPow 64 63 := by decide
  rw [e, BitVec.and_twoPow, ← BitVec.msb_eq_getLsbD_last, BitVec.msb_eq_toNat]
  by_cases h : x.toNat < 2 ^ 63
  · simp [h]
  · simp [show 2 ^ 63 ≤ x.toNat by omega]

/-- The bytecode's test of the sign of `a ^ b` (`if r2 s> -1`). -/
theorem slt_m1 (x : BitVec 64) :
    (18446744073709551615#64).slt x = (x &&& 0x8000000000000000#64 == 0#64) := by
  have h1 := Builtins.Udivmod128.slt_m1_true x
  have h2 := and_signBit_eq_zero x
  cases h : (18446744073709551615#64).slt x <;> cases h' : (x &&& 0x8000000000000000#64 == 0#64) <;>
    simp_all <;> omega

/-- `result & 1` in `pack`: the low bit of the significand field (the sign is bit 63). -/
theorem pack_low (y e s : BitVec 64) (h : s &&& 0x7fffffffffffffff#64 = 0#64) :
    (y &&& 0xfffffffffffff#64 ||| e <<< 52 ||| s) &&& 1#64 = y &&& 1#64 := by
  have hs : s[0] = false := by
    have := congrArg (fun z : BitVec 64 => z[0]) h
    simpa using this
  ext i hi
  by_cases h0 : i = 0
  · subst h0; simp [hs]
  · simp [h0]

/-- The 3 guard bits of a shifted significand are 0. -/
theorem shl3_and7 (x : BitVec 64) : x <<< 3 &&& 7#64 = 0#64 := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_and, show (7#64).toNat = 2 ^ 3 - 1 from rfl, Nat.and_two_pow_sub_one_eq_mod,
    BitVec.toNat_shiftLeft, Nat.shiftLeft_eq]
  simp only [BitVec.toNat_ofNat]
  omega

/-- The sticky bit of a carried sum: `a_significand`'s guard bits are 0, so
`(a + b) & 1 = b & 1`. -/
theorem sum_low (x y : BitVec 64) (h : x &&& 7#64 = 0#64) :
    (x ||| 0x80000000000000#64) + y &&& 1#64 = y &&& 1#64 := by
  have hs : x[0] = false := by
    have := congrArg (fun z : BitVec 64 => z[0]) h
    simpa using this
  ext i hi
  by_cases h0 : i = 0
  · subst h0; simp [BitVec.getElem_add, hs]
  · simp [h0]

/-- `sum_low` with the sum in the other order. -/
theorem sum_low' (x y : BitVec 64) (h : x &&& 7#64 = 0#64) :
    y + (x ||| 0x80000000000000#64) &&& 1#64 = y &&& 1#64 := by
  rw [BitVec.add_comm]; exact sum_low x y h

/-! ## The invariants

`a = s0.regs 1`, `b = s0.regs 2`. Each says which stage of the transcription the result
is, applied to the live registers, and what else the code ahead reads. -/

/-- At `e + 17`, after the special cases (also reached from them when none applies). -/
def I17 (s0 s : State) : Prop :=
  s.regs 1 = s0.regs 1 ∧ s.regs 2 = s0.regs 2 ∧ s.regs 4 = s0.regs 2 &&& absMask ∧
  s.regs 5 = s0.regs 1 &&& absMask ∧ s.regs 6 = s0.regs 1 ∧
  adddf3Impl (s0.regs 1) (s0.regs 2) = addFinite (s0.regs 1) (s0.regs 2)

/-- At `e + 22`, after the swap: `a_rep = r3`, `b_rep = r6`. -/
def I22 (s0 s : State) : Prop :=
  s.regs 1 = s0.regs 1 ∧ s.regs 2 = s0.regs 2 ∧
  s.regs 3 ^^^ s.regs 6 = s0.regs 2 ^^^ s0.regs 1 ∧
  adddf3Impl (s0.regs 1) (s0.regs 2) = addOrdered (s.regs 3) (s.regs 6)

/-- At `e + 87`: `a_rep = r3`, `b_rep = r6`, `a_rep` normalized (`r5`, `r4`), `b_rep`'s
exponent field in `r0` (its significand is `r6 & r7`). -/
def I87 (s0 s : State) : Prop :=
  s.regs 1 = s0.regs 1 ∧ s.regs 2 = s0.regs 2 ∧ s.regs 7 = sigMask ∧
  s.regs 3 ^^^ s.regs 6 = s0.regs 2 ^^^ s0.regs 1 ∧
  adddf3Impl (s0.regs 1) (s0.regs 2) =
    addB (s.regs 3) (s.regs 6) (s.regs 5) (s.regs 4) (s.regs 0) (s.regs 6 &&& sigMask)

/-- At `e + 142`: both normalized (`r5`, `r4` and `r0`, `r6`). -/
def I142 (s0 s : State) : Prop :=
  s.regs 1 = s0.regs 1 ∧ s.regs 2 = s0.regs 2 ∧
  adddf3Impl (s0.regs 1) (s0.regs 2) =
    addNormalized (s.regs 3 &&& signBit) ((s0.regs 2 ^^^ s0.regs 1) &&& signBit != 0)
      (s.regs 5) (s.regs 4) (s.regs 0) (s.regs 6)

/-- At `e + 150`: `b`'s significand aligned (`r7`); `a`'s is `r4 | r1`. -/
def I150 (s0 s : State) : Prop :=
  s.regs 1 = 0x80000000000000#64 ∧ s.regs 2 = s0.regs 2 ^^^ s0.regs 1 ∧ s.regs 4 &&& 7#64 = 0#64 ∧
  adddf3Impl (s0.regs 1) (s0.regs 2) =
    addAligned (s.regs 3 &&& signBit) ((s0.regs 2 ^^^ s0.regs 1) &&& signBit != 0) (s.regs 5)
      (s.regs 4 ||| 0x80000000000000#64) (s.regs 7)

/-- At `e + 165`, the special cases (an operand zero, infinite or NaN): the operands and their
magnitudes, and the test that led here. -/
def I165 (s0 s : State) : Prop :=
  s.regs 1 = s0.regs 1 ∧ s.regs 2 = s0.regs 2 ∧ s.regs 4 = s0.regs 2 &&& absMask ∧
  s.regs 5 = s0.regs 1 &&& absMask ∧ s.regs 6 = s0.regs 1 ∧
  (infRep - 1#64 ≤ (s0.regs 1 &&& absMask) - 1#64 ∨ infRep - 1#64 ≤ (s0.regs 2 &&& absMask) - 1#64)

/-- At `e + 196`, the subtraction: `a`'s significand `r4`, `b`'s aligned one `r7`. -/
def I196 (s0 s : State) : Prop :=
  adddf3Impl (s0.regs 1) (s0.regs 2) =
    addAligned (s.regs 3 &&& signBit) true (s.regs 5) (s.regs 4) (s.regs 7)

/-- At `e + 252`: exponent `r5`, significand `r1`, before the overflow test. -/
def I252 (s0 s : State) : Prop :=
  adddf3Impl (s0.regs 1) (s0.regs 2) = roundPack (s.regs 3 &&& signBit) (s.regs 5) (s.regs 1)

/-- At `e + 278`: packing and rounding; `r3` is the sign alone. -/
def I278 (s0 s : State) : Prop :=
  s.regs 3 &&& absMask = 0 ∧
  adddf3Impl (s0.regs 1) (s0.regs 2) = pack (s.regs 3) (s.regs 5) (s.regs 1)

/-- The annotation: the cut points after each stage, invariant "the result is the next
stage of the transcription applied to the live registers". `e + 318` is the slot after
the function's last instruction (a `goto` back to `e + 17`): `simp` would execute the
not-taken continuation of that `goto` into the next function, so the cut point stops it
there, with invariant `False`. -/
def ann (e : Nat) : Annot Builtins.Generated.Code.adddf3.prog where
  cuts := [e + 17, e + 22, e + 87, e + 142, e + 150, e + 165, e + 196, e + 252, e + 278, e + 318]
  inv := fun j =>
    if j = e + 17 then some I17 else if j = e + 22 then some I22
    else if j = e + 87 then some I87 else if j = e + 142 then some I142
    else if j = e + 150 then some I150 else if j = e + 165 then some I165
    else if j = e + 196 then some I196 else if j = e + 252 then some I252
    else if j = e + 278 then some I278 else if j = e + 318 then some (fun _ _ => False)
    else none
  variant := fun j =>
    if j = e + 17 then some (fun s0 _ => finiteCost (s0.regs 1) (s0.regs 2))
    else if j = e + 22 then some (fun _ s => orderedCost (s.regs 3) (s.regs 6))
    else if j = e + 87 then
      some (fun _ s => bCost (s.regs 3) (s.regs 6) (s.regs 5) (s.regs 4) (s.regs 0) (s.regs 6 &&& sigMask))
    else if j = e + 142 then
      some (fun s0 s => normalizedCost ((s0.regs 2 ^^^ s0.regs 1) &&& signBit != 0)
        (s.regs 5) (s.regs 4) (s.regs 0) (s.regs 6))
    else if j = e + 150 then
      some (fun s0 s => alignedCost ((s0.regs 2 ^^^ s0.regs 1) &&& signBit != 0) (s.regs 5)
        (s.regs 4 ||| 0x80000000000000#64) (s.regs 7))
    else if j = e + 165 then some (fun _ _ => 15)
    else if j = e + 196 then some (fun _ s => subCost (s.regs 5) (s.regs 4) (s.regs 7))
    else if j = e + 252 then some (fun _ s => roundPackCost (s.regs 5) (s.regs 1))
    else if j = e + 278 then some (fun _ s => packCost (s.regs 1))
    else if j = e + 318 then some (fun _ _ => 0)
    else none

/-- `vcgen_exec` with this file's spec, annotation and invariants, the `clz64` folds, and
the shift-amount rewrites. The `toNat` lemmas that would push a shift amount `n.toNat % 64`
into `Nat` arithmetic are left out, so that the amounts keep the form the transcription
states them in. -/
scoped syntax "add_exec" : tactic
/-- `add_exec` for the entry obligation. -/
scoped syntax "add_exec_entry" : tactic

macro_rules
  | `(tactic| add_exec) => `(tactic| vcgen_exec [adddf3ImplSpec, ann, I17, I22, I87, I142, I150,
      I165, I196, I252, I278, fold_smearStep, fold_smear, fold_pcPairs, fold_pcNibbles, fold_pcBytes,
      fold_popcount, fold_clz64, -Sbpf.toNat_add', -Sbpf.toNat_sub', -Sbpf.toNat_mul',
      -BitVec.toNat_shiftLeft, -BitVec.toNat_ushiftRight, -BitVec.shiftLeft_add_distrib,
      -BitVec.toNat_and, -BitVec.toNat_neg, shamt11, add_m8, add_m1, zext32_mod64, shamt_den,
      and63_mod64, neg_mod64])
  | `(tactic| add_exec_entry) => `(tactic| vcgen_exec_entry [adddf3ImplSpec, ann, I17, I22,
      I87, I142, I150, I165, I196, I252, I278])

open Lean Elab Tactic Meta in
/-- `regs_subst`'s first pass: rewrite with every invariant clause `s.regs k = e` whose `e` is
about the entry state `s0`, before the path conditions on `s.regs k` (which `regs_subst`
would otherwise use first when `simp … at *` has moved the clause behind them). -/
scoped elab "inv_subst" : tactic => withMainContext do
  let mut names : Array Name := #[]
  let mut i := 0
  for d in (← getLCtx) do
    if d.isImplementationDetail then continue
    let some (_, l, r) := (← instantiateMVars d.type).eq? | continue
    unless l.isAppOfArity ``Sbpf.State.regs 2 do continue
    let .fvar sid := l.appFn!.appArg! | continue
    if (← sid.getDecl).userName == `s0 then continue
    let mentionsS0 := (r.find? fun e => match e with
      | .fvar id => id != sid && e.isFVar | _ => false).isSome
    unless mentionsS0 do continue
    let n := Name.mkSimple s!"hI{i}"
    i := i + 1
    replaceMainGoal [← (← getMainGoal).rename d.fvarId n]
    names := names.push n
  for n in names do
    evalTactic (← `(tactic| try simp only [$(mkIdent n):ident] at *))

open Lean Elab Tactic Meta in
/-- Rewrite the goal with every hypothesis `x ^^^ y = z` (`I87`'s clause on the signs). -/
scoped elab "rw_xor" : tactic => withMainContext do
  for d in (← getLCtx) do
    if d.isImplementationDetail then continue
    if let some (_, l, _) := (← instantiateMVars d.type).eq? then
      if l.isAppOfArity ``HXor.hXor 6 then
        let g ← getMainGoal
        try
          let r ← g.rewrite (← g.getType) d.toExpr
          let g' ← g.replaceTargetEq r.eNew r.eqProof
          replaceMainGoal (g' :: r.mvarIds)
        catch _ => pure ()

open Lean Elab Tactic Meta in
/-- Close a goal with hypotheses `x = true` and `x = false` (two path conditions on the
same comparison). -/
scoped elab "bool_contra" : tactic => withMainContext do
  let g ← getMainGoal
  let mut ts : Array (Expr × Expr) := #[]
  let mut fs : Array (Expr × Expr) := #[]
  for d in (← getLCtx) do
    if d.isImplementationDetail then continue
    if let some (_, l, r) := (← instantiateMVars d.type).eq? then
      if r.isConstOf ``Bool.true then ts := ts.push (l, d.toExpr)
      if r.isConstOf ``Bool.false then fs := fs.push (l, d.toExpr)
  for (x, ht) in ts do
    for (y, hf) in fs do
      if ← isDefEq x y then
        let pf ← mkAppM ``Bool.false_ne_true #[← mkEqTrans (← mkEqSymm hf) ht]
        g.assign (← mkFalseElim (← g.getType) pf)
        replaceMainGoal []
        return
  throwError "bool_contra: no contradictory pair"

open Lean Elab Tactic Meta in
/-- Clear every hypothesis that mentions `adddf3Impl`. -/
scoped elab "clear_impl" : tactic => withMainContext do
  let mut g ← getMainGoal
  for d in (← getLCtx) do
    if d.isImplementationDetail then continue
    if (← instantiateMVars d.type).find? (·.isConstOf ``adddf3Impl) |>.isSome then
      g ← g.clear d.fvarId
  replaceMainGoal [g]

/-- On a goal `adddf3Impl a b = X` with a hypothesis `adddf3Impl a b = Y` (an invariant's
first clause): the goal `Y = X`, without the hypotheses about `adddf3Impl`, so that the
solvers do not process the transcription twice. -/
scoped macro "use_inv" : tactic => `(tactic| (
  first
    | with_reducible refine Eq.trans ‹adddf3Impl _ _ = _› ?_
    | with_reducible refine Eq.symm (Eq.trans ‹adddf3Impl _ _ = _› ?_)
  clear_impl))

/-- Fail unless the goal is a CU obligation (`_ ≤ _` on `Nat`). -/
scoped macro "cost_goal" : tactic => `(tactic| (
  with_reducible refine (?_ : (_ : Nat) ≤ _)))

/-- After `add_exec`: split the paths, substitute the register clauses (`regs_subst`), and
close each goal. A CU goal (`cost + variant_j ≤ variant_i`, `cost_goal`) unfolds the stage's
cost function (`defs`), splits its `if`s, and closes each branch by `omega` (the two cost
terms are the same, up to a known zero or the sticky bit of a carry) or as contradicting
the path. A goal about the result (`adddf3Impl a b` against the next invariant's
stage, or against `r0` at an `exit`) goes through `use_inv`: unfold the stage (`defs`),
split its `if`s, and close each branch as the path's twin (`rfl`, up to commuting an
`|`, `+`, or a known zero), or as contradicting the path (`contradiction`, `bool_contra`,
`bv_omega`). The other clauses: `simp_all` or `bv_omega`. -/
scoped syntax "add_close" (" [" Lean.Parser.Tactic.simpArg,* "]")? : tactic

macro_rules
  | `(tactic| add_close $[[$args,*]]?) => do
    let args := args.map (·.getElems) |>.getD #[]
    `(tactic| (
      all_goals vcgen_destruct
      all_goals vsplit
      all_goals vcgen_destruct
      all_goals vcgen_canon
      all_goals inv_subst
      all_goals regs_subst
      all_goals first
        | done
        | (use_inv
           simp only [absMask, sigMask, signBit, infRep, quietBit, qnanRep, implicitBit, slt_m1,
             bne_iff_ne, beq_iff_eq, beq_eq_false_iff_ne, ne_eq, BitVec.reduceHShiftLeft,
             BitVec.ofNat_eq_ofNat, BitVec.add_comm, $args,*] at *
           rw_xor
           repeat' split
           all_goals first
             | (with_reducible rfl)
             | contradiction
             | (exact BitVec.or_comm _ _)
             | (simp only [BitVec.or_zero]; done)
             | bool_contra
             | (exfalso; bv_omega)
             | (simp [‹_ &&& 4503599627370495#64 = 0#64›, clz64_zero]; done)
             | (rw [pack_low _ _ _ ‹State.regs _ 3 &&& 9223372036854775807#64 = 0#64›]
                exact BitVec.add_comm _ _)
             | (simp only [sum_low _ _ ‹State.regs _ 4 &&& 7#64 = 0#64›,
                  sum_low' _ _ ‹State.regs _ 4 &&& 7#64 = 0#64›]; done))
        | (cost_goal
           clear_impl
           simp only [absMask, sigMask, signBit, infRep, quietBit, qnanRep, implicitBit, slt_m1,
             bne_iff_ne, beq_iff_eq, beq_eq_false_iff_ne, ne_eq, BitVec.reduceHShiftLeft,
             BitVec.ofNat_eq_ofNat, BitVec.add_comm, $args,*] at *
           rw_xor
           repeat' split
           all_goals first
             | omega
             | contradiction
             | bool_contra
             | (exfalso; bv_omega)
             | (simp [‹_ &&& 4503599627370495#64 = 0#64›, clz64_zero] <;> omega)
             | (simp only [BitVec.or_zero]; omega)
             | (simp only [BitVec.or_comm]; omega)
             | (simp only [sum_low _ _ ‹State.regs _ 4 &&& 7#64 = 0#64›,
                  sum_low' _ _ ‹State.regs _ 4 &&& 7#64 = 0#64›]; omega))
        | safe (simp_all [BitVec.xor_comm, BitVec.and_assoc, absMask, signBit, sigMask, shl3_and7]; done)
        | bv_omega))

/-- The entry's CU obligation on the path to `e + 17`, `14 + finiteCost a b ≤ 236`: closed
by `finiteCost_le` (`Builtins/Float/Adddf3/CostBound.lean`), in `Special.lean`. -/
scoped syntax "entry_cost" : tactic

/-- The entry obligation's closer: the special cases are `adddf3Impl`'s own `if`s, against
the bytecode's (`a_abs - inf <u 0x8010000000000001` for Rust's
`a_abs.wrapping_sub(1) >= inf_rep - 1`). -/
scoped macro "add_close_entry" : tactic => `(tactic| (
  all_goals vcgen_destruct
  all_goals vsplit
  all_goals vcgen_destruct
  all_goals vcgen_canon
  all_goals inv_subst
  all_goals regs_subst
  all_goals first
    | done
    | (exfalso; bv_omega)
    | (simp only [signBit, absMask, infRep] at *; bv_omega)
    | (cost_goal; entry_cost)
    | (simp only [adddf3Impl, signBit, absMask, infRep, quietBit, qnanRep] at *
       repeat' split
       all_goals first
         | (with_reducible rfl)
         | (exfalso; bv_omega)
         | exact BitVec.xor_comm _ _
         | exact BitVec.and_comm _ _
         | (exfalso; simp_all [BitVec.xor_comm]; done))))

/-- The entry slot: the code alone, from slot 0 (`Code.adddf3.prog`). -/
scoped notation "e₀" => (0 : Nat)

/-- The code of `__adddf3` is a leaf: it stays in its slots and calls nothing. -/
theorem adddf3_leaf : Builtins.Generated.Code.adddf3.LeafOk := by leaf_ok

end Builtins.Float.Adddf3
