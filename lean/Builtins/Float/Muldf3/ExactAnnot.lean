import Builtins.Float.Muldf3.Annot
import Builtins.Float.Muldf3.Cost
import Builtins.Udivmod128

/-!
# `__muldf3`: the exact cost, the spec and the annotation

`muldf3ExactSpec`: the bytecode of `__muldf3` returns `muldf3Impl a b` and uses exactly
`muldf3CostOf a b` CUs (`Builtins/Float/Muldf3/Cost.lean`). The annotation has
`muldf3_impl`'s cut points (`Builtins/Float/Muldf3/Annot.lean`); each invariant is the
first clause of `muldf3_impl`'s (the rest of the function computes `muldf3Impl a b` as a
stage of the transcription on the live registers; the `bothSub` clauses, which only served
the bound 195, are dropped) and the CU clause `s.cu + cost = s0.cu + rest`, and each
variant `XV…` is the exact cost of the rest: the cost function of the same stage on the
same registers (`muldf3CoreCost`, `muldf3RoundFiniteCost`, …).
-/

namespace Builtins.Float.Muldf3

open Sbpf

/-- `muldf3ImplSpec` with the exact cost: the entry needs `muldf3CostOf a b` CUs, and the
return leaves exactly that many fewer. -/
def muldf3ExactSpec : Spec where
  pre s := muldf3CostOf (s.regs 1) (s.regs 2) ≤ s.cu
  post s s' := s'.regs 0 = muldf3Impl (s.regs 1) (s.regs 2) ∧
    s'.cu + muldf3CostOf (s.regs 1) (s.regs 2) = s.cu
  writes _ _ := False
  cuBound s := muldf3CostOf (s.regs 1) (s.regs 2)

/-! The CUs still needed at each cut point: the cost of the stage the invariant names, on
the same registers. -/

@[irreducible] def XV26 (_ s : State) : Nat :=
  muldf3CoreCost (s.regs 6) (s.regs 3) ⟨s.regs 5, s.regs 4, s.regs 7⟩
@[irreducible] def XV77 (s0 _ : State) : Nat := muldf3SpecialCost (s0.regs 1) (s0.regs 2)
@[irreducible] def XV95 (_ s : State) : Nat := muldf3RoundFiniteCost (s.regs 2) (s.regs 4) (s.regs 3)
@[irreducible] def XV167 (_ s : State) : Nat :=
  muldf3ClzCost 42 (s.regs 5) +
    (if s.regs 2 < 0x10000000000000#64 then
      8 + muldf3ClzCost 41 (s.regs 4) + 8 + muldf3CoreCost (s.regs 6) (s.regs 3)
        ⟨normSig (s.regs 5), normSig (s.regs 4), 12#64 - clz64 (s.regs 5) - clz64 (s.regs 4) + 12#64⟩
    else 9 + muldf3CoreCost (s.regs 6) (s.regs 3) ⟨normSig (s.regs 5), s.regs 4, 12#64 - clz64 (s.regs 5)⟩)
@[irreducible] def XV214 (_ s : State) : Nat :=
  if s.regs 2 < 0x10000000000000#64 then
    8 + muldf3ClzCost 41 (s.regs 4) + 8 + muldf3CoreCost (s.regs 6) (s.regs 3)
      ⟨shl (s.regs 5) (normShift (s.regs 9)), normSig (s.regs 4), 12#64 - s.regs 9 - clz64 (s.regs 4) + 12#64⟩
  else 9 + muldf3CoreCost (s.regs 6) (s.regs 3) ⟨shl (s.regs 5) (normShift (s.regs 9)), s.regs 4, 12#64 - s.regs 9⟩
@[irreducible] def XV224 (_ s : State) : Nat :=
  muldf3ClzCost 41 (s.regs 4) + 8 +
    muldf3CoreCost (s.regs 6) (s.regs 3) ⟨s.regs 5, normSig (s.regs 4), s.regs 7 - clz64 (s.regs 4) + 12#64⟩
@[irreducible] def XV269 (_ s : State) : Nat :=
  8 + muldf3CoreCost (s.regs 6) (s.regs 3)
    ⟨s.regs 5, shl (s.regs 4) (normShift (s.regs 0)), s.regs 7 - s.regs 0 + 12#64⟩

/-- The CU clause: `rest` CUs still needed, so far `cost - rest` used. -/
def MCuEq (s0 s : State) (rest : Nat) : Prop :=
  s.cu + muldf3CostOf (s0.regs 1) (s0.regs 2) = s0.cu + rest

def XI26 (s0 s : State) : Prop :=
  muldf3Impl (s0.regs 1) (s0.regs 2) =
    muldf3Core (s.regs 6) (s.regs 3) (s.regs 1) ⟨s.regs 5, s.regs 4, s.regs 7⟩ ∧
  MCuEq s0 s (XV26 s0 s)

def XI77 (s0 s : State) : Prop :=
  s.regs 0 = s0.regs 1 ∧ s.regs 2 = s0.regs 2 ∧ s.regs 1 = signOf (s0.regs 1) (s0.regs 2) ∧
  s.regs 6 = expOf (s0.regs 1) ∧ s.regs 3 = expOf (s0.regs 2) ∧
  s.regs 5 = s0.regs 1 &&& 0xfffffffffffff#64 ∧ s.regs 4 = s0.regs 2 &&& 0xfffffffffffff#64 ∧
  (expSpecial (expOf (s0.regs 1)) ∨ expSpecial (expOf (s0.regs 2))) ∧
  MCuEq s0 s (XV77 s0 s)

def XI95 (s0 s : State) : Prop :=
  muldf3Impl (s0.regs 1) (s0.regs 2) =
    muldf3RoundFinite (s.regs 1) (s.regs 2) (s.regs 4) (s.regs 3) ∧
  MCuEq s0 s (XV95 s0 s)

def XI167 (s0 s : State) : Prop :=
  muldf3Impl (s0.regs 1) (s0.regs 2) =
    muldf3Core (s.regs 6) (s.regs 3) (s.regs 1)
      (normB (s.regs 2) (s.regs 4) (normSig (s.regs 5)) (12#64 - clz64 (s.regs 5))) ∧
  s.regs 8 = 0x10000000000000#64 ∧ s.regs 5 ≠ 0#64 ∧
  (s.regs 2 < 0x10000000000000#64 → s.regs 4 ≠ 0#64) ∧ MCuEq s0 s (XV167 s0 s)

def XI214 (s0 s : State) : Prop :=
  muldf3Impl (s0.regs 1) (s0.regs 2) =
    muldf3Core (s.regs 6) (s.regs 3) (s.regs 1)
      (normB (s.regs 2) (s.regs 4) (shl (s.regs 5) (normShift (s.regs 9))) (12#64 - s.regs 9)) ∧
  s.regs 8 = 0x10000000000000#64 ∧ MCuEq s0 s (XV214 s0 s)

def XI224 (s0 s : State) : Prop :=
  muldf3Impl (s0.regs 1) (s0.regs 2) =
    muldf3Core (s.regs 6) (s.regs 3) (s.regs 1)
      ⟨s.regs 5, normSig (s.regs 4), s.regs 7 - clz64 (s.regs 4) + 12#64⟩ ∧
  MCuEq s0 s (XV224 s0 s)

def XI269 (s0 s : State) : Prop :=
  muldf3Impl (s0.regs 1) (s0.regs 2) =
    muldf3Core (s.regs 6) (s.regs 3) (s.regs 1)
      ⟨s.regs 5, shl (s.regs 4) (normShift (s.regs 0)), s.regs 7 - s.regs 0 + 12#64⟩ ∧
  MCuEq s0 s (XV269 s0 s)

/-- The variant of every cut point: the CUs left minus the CUs the return will leave
(`s0.cu - muldf3CostOf a b`). The invariants' CU clauses make it the cost of the rest
(`XV…`); stated on the CU alone, it keeps the cost functions out of the variant
inequalities, where `simp` would otherwise carry the next cut's registers. -/
def XRem (s0 s : State) : Nat :=
  s.cu - (s0.cu - Builtins.Udivmod128.cuv (muldf3CostOf (s0.regs 1) (s0.regs 2)))

/-- `ann`'s cut points, with the invariants `XI…` and the exact variants `XV…`, and `e + 278`
(after the last `goto`) with invariant `False`. -/
def annX (e : Nat) : Annot Builtins.Generated.Code.muldf3.prog where
  cuts := [e + 26, e + 77, e + 95, e + 167, e + 214, e + 224, e + 269, e + 278]
  inv := fun j =>
    if j = e + 26 then some XI26 else if j = e + 77 then some XI77
    else if j = e + 95 then some XI95 else if j = e + 167 then some XI167
    else if j = e + 214 then some XI214 else if j = e + 224 then some XI224
    else if j = e + 269 then some XI269 else if j = e + 278 then some fun _ _ => False
    else none
  variant := fun _ => some XRem

/-- The CU clause as an equation for `s.cu` (for `mul_exec` to rewrite the cut state's CU
with): the entry's `pre` gives `cost ≤ s0.cu`. -/
theorem mcu_of {s0 s : State} {r : Nat} (hpre : muldf3CostOf (s0.regs 1) (s0.regs 2) ≤ s0.cu)
    (h : MCuEq s0 s r) : s.cu = s0.cu - muldf3CostOf (s0.regs 1) (s0.regs 2) + r := by
  unfold MCuEq at h; omega

end Builtins.Float.Muldf3

namespace Builtins.Float.Muldf3

/-- The special-case block costs at least 9 CUs. -/
theorem muldf3SpecialCost_ge (a b : BitVec 64) : 9 ≤ muldf3SpecialCost a b := by
  simp only [muldf3SpecialCost]
  repeat' split
  all_goals omega

/-- Every input costs at least 24 CUs (the entry's paths cost 20 or 24). -/
theorem muldf3CostOf_ge (a b : BitVec 64) : 24 ≤ muldf3CostOf a b := by
  unfold muldf3CostOf
  have := muldf3SpecialCost_ge a b
  split
  · omega
  · split <;> omega

/-- Unfold the invariant hypothesis `h` (`XI…`, `I` its definition) of a cut point's
obligation, as `mul_inv` does. -/
macro "xmul_inv" h:ident I:ident : tactic => `(tactic|
  simp only [Sbpf.Annot.invAt, annX, Nat.add_left_cancel_iff, Nat.reduceEqDiff, ite_true,
    ite_false, Option.elim, $I:ident, Sbpf.cutState, Sbpf.reduceFinValLit, reduceIte] at $h:ident)

set_option hygiene false in
/-- The CU clause `h` of a cut point's invariant, as `s.cu = s0.cu - cost + rest` with the
variant `V` unfolded on the cut state's registers (for `mul_exec`). -/
macro "xmul_cu" hpre:ident h:term:max V:ident : tactic => `(tactic| (
  have hcu := mcu_of $hpre $h
  simp only [Sbpf.cutState, $V:ident, Sbpf.reduceFinValLit, reduceIte, Nat.reduceEqDiff] at hcu))

end Builtins.Float.Muldf3

namespace Builtins.Float.Muldf3

/-- A zero or subnormal operand that is not zero has a nonzero significand (closes the paths
of the special-case block that take `leading_zeros` of `0`). -/
theorem muldf3_sig_of_sub {x : BitVec 64} (h1 : x &&& 0x7fffffffffffffff#64 < 0x10000000000000#64)
    (h2 : ¬ x &&& 0x7fffffffffffffff#64 = 0#64) : ¬ x &&& 0xfffffffffffff#64 = 0#64 := by
  intro h3
  apply h2
  apply BitVec.eq_of_toNat_eq
  have e1 : (x &&& 0x7fffffffffffffff#64).toNat = x.toNat % 2 ^ 63 := by
    rw [BitVec.toNat_and]; exact Nat.and_two_pow_sub_one_eq_mod _ 63
  have e2 : (x &&& 0xfffffffffffff#64).toNat = x.toNat % 2 ^ 52 := by
    rw [BitVec.toNat_and]; exact Nat.and_two_pow_sub_one_eq_mod _ 52
  have h1' := BitVec.lt_def.mp h1
  have h3' := congrArg BitVec.toNat h3
  rw [e1] at h1' ⊢; rw [e2] at h3'
  simp at h1' h3' ⊢
  omega

end Builtins.Float.Muldf3

namespace Builtins.Float.Muldf3

/-- `mul_finish` with two more closers: `omega` (the CU equations, with the cost
functions as atoms) and `muldf3_sig_of_sub` (a nonzero subnormal operand with a zero
significand, the special-case block's `leading_zeros` of `0`). -/
macro "xmul_finish" : tactic => `(tactic| (
  all_goals vcgen_split
  all_goals vcgen_destruct
  all_goals vcgen_canon
  all_goals (try simp only [BitVec.or_zero, Sum.elim_inl, Sum.elim_inr, id_eq, true_or, or_true,
    ite_true, ite_false, muldf3UnfoldShiftLit, muldf3UnfoldShiftLitR, BitVec.reduceHShiftLeft,
    BitVec.reduceHShiftRight, BitVec.reduceAdd, BitVec.reduceSub] at *)
  all_goals first
    | with_reducible rfl
    | omega
    | (generalize muldf3CoreCost _ _ _ = X; omega)
    | (simp only [shl, BitVec.zero_shiftLeft, BitVec.reduceAdd, BitVec.reduceSub]
       first | omega | (generalize muldf3CoreCost _ _ _ = X; omega))
    | exact muldf3_sig_of_sub (x := Sbpf.State.regs _ 1) ‹_› ‹_›
    | exact muldf3_sig_of_sub (x := Sbpf.State.regs _ 2) ‹_› ‹_›
    | (exfalso; exact muldf3_sig_of_sub (x := Sbpf.State.regs _ 1) ‹_› ‹_› ‹_›)
    | (exfalso; exact muldf3_sig_of_sub (x := Sbpf.State.regs _ 2) ‹_› ‹_› ‹_›)
    | bv_omega
    | (exfalso; bv_omega)
    | (simp_all only [Bool.true_eq_false, not_false_eq_true, true_or, or_true, or_false, ite_true, ite_false,
        false_or]; done)))

end Builtins.Float.Muldf3

namespace Builtins.Float.Muldf3

/-- `normSig x` unfolded one step (to unfold `a`'s alone, keeping `b`'s folded). -/
theorem muldf3_normSig_eq (x : BitVec 64) : normSig x = shl x (normShift (clz64 x)) := rfl

/-- `clz64 x` of a nonzero `x`: the SWAR count. -/
theorem muldf3_clz64_ne {x : BitVec 64} (h : x ≠ 0#64) :
    clz64 x = popcount64 (smear64 x ^^^ 0xffffffffffffffff#64) := by
  simp [clz64, h]

end Builtins.Float.Muldf3

namespace Builtins.Float.Muldf3

/-! The cost on the entry's three paths, in the form of its tests. -/

theorem muldf3CostOf_specA {a b : BitVec 64}
    (h : (a >>> 52 &&& 2047#64) + 18446744073709549569#64 < 18446744073709549570#64) :
    muldf3CostOf a b = 20 + muldf3SpecialCost a b := by
  have hs : expSpecial (expOf a) := h
  unfold muldf3CostOf; simp [hs]

theorem muldf3CostOf_specB {a b : BitVec 64}
    (ha : 18446744073709549570#64 ≤ (a >>> 52 &&& 2047#64) + 18446744073709549569#64)
    (hb : (b >>> 52 &&& 2047#64) + 18446744073709549569#64 < 18446744073709549570#64) :
    muldf3CostOf a b = 24 + muldf3SpecialCost a b := by
  have ha' : ¬ expSpecial (expOf a) := BitVec.not_lt.mpr ha
  have hb' : expSpecial (expOf b) := hb
  unfold muldf3CostOf; simp [ha', hb']

theorem muldf3CostOf_normal {a b : BitVec 64}
    (ha : 18446744073709549570#64 ≤ (a >>> 52 &&& 2047#64) + 18446744073709549569#64)
    (hb : 18446744073709549570#64 ≤ (b >>> 52 &&& 2047#64) + 18446744073709549569#64) :
    muldf3CostOf a b = 24 + muldf3CoreCost (a >>> 52 &&& 2047#64) (b >>> 52 &&& 2047#64)
      ⟨a &&& 4503599627370495#64, b &&& 4503599627370495#64, 0#64⟩ := by
  have ha' : ¬ expSpecial (expOf a) := BitVec.not_lt.mpr ha
  have hb' : ¬ expSpecial (expOf b) := BitVec.not_lt.mpr hb
  unfold muldf3CostOf; simp only [ha', hb', or_self, not_false_eq_true, ite_true]; rfl

end Builtins.Float.Muldf3
