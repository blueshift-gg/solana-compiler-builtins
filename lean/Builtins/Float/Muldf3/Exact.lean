import Builtins.Float.Muldf3.ExactAnnot

/-!
# `__muldf3`: the exact cost of every input (proved)

`muldf3_cu_exact_local` (anywhere a program holds the code: `muldf3_cu_exact_at`): the
bytecode of `__muldf3` returns `muldf3Impl a b` in `r0`, writes no
memory, and uses exactly `muldf3CostOf a b` CUs (`Builtins/Float/Muldf3/Cost.lean`), from an
entry with at least that many. The annotation (`Builtins/Float/Muldf3/ExactAnnot.lean`) has
`muldf3_impl`'s cut points; each invariant carries the CU clause `s.cu = s0.cu - cost + rest`
(`rest` the cost function of the invariant's stage on the live registers), and the variant
is the CUs left minus `s0.cu - cost` (`XRem`).

Each obligation: unfold the invariant, turn its CU clause into an equation for `s.cu`
(`xmul_cu`), execute the paths with `mul_exec` (the transcription's stages and the next cut
point's cost function among its lemmas), then put the CU clause into the goals and normalize
the current stage's cost function the same way (`mul_exec` again), and close each goal with
`xmul_finish` (`mul_finish` with `omega` on the CU equations). Where the paths of `e + 167`
take `a`'s `leading_zeros`, only `a`'s `normSig` and `clz64` are unfolded (`b`'s stay folded
on both sides of the CU equation). The entry's cost is generalized during the execution and
evaluated on its three paths after (`muldf3CostOf_specA`, `_specB`, `_normal`).
-/

namespace Builtins.Float.Muldf3

open Sbpf
set_option linter.unusedSimpArgs false
-- One proof at a time (no parallel elaboration), to bound the memory.
set_option Elab.async false

set_option maxRecDepth 200000 in
set_option maxHeartbeats 2000000 in
/-- The entry obligation. -/
theorem xvc_entry : EntryVC Builtins.Generated.Code.muldf3.prog e₀ muldf3ExactSpec (annX e₀) := by
  simp only [Sbpf.EntryVC]
  intro s0 hpre _
  have hge := muldf3CostOf_ge (s0.regs 1) (s0.regs 2)
  simp only [muldf3ExactSpec] at hpre ⊢
  generalize hC : muldf3CostOf (s0.regs 1) (s0.regs 2) = C at hpre hge ⊢
  mul_exec [annX, XRem, XI26, XI77, XV26, XV77, MCuEq, muldf3Impl, muldf3Front, expOf, signOf,
    expSpecial, sum_elim_ite]
  all_goals try simp only [Builtins.Udivmod128.cuv_eq]
  all_goals vcgen_split
  all_goals vcgen_destruct
  all_goals vcgen_canon
  all_goals (try simp only [BitVec.or_zero, Sum.elim_inl, Sum.elim_inr, id_eq, true_or, or_true,
    ite_true, ite_false, muldf3UnfoldShiftLit, muldf3UnfoldShiftLitR, BitVec.reduceHShiftLeft,
    BitVec.reduceHShiftRight, BitVec.reduceAdd, BitVec.reduceSub] at *)
  all_goals try first
    | with_reducible rfl
    | omega
    | bv_omega
    | (exfalso; bv_omega)
    | (simp_all only [Bool.true_eq_false, not_false_eq_true, true_or, or_true, or_false, ite_true, ite_false,
        false_or]; done)
  all_goals first
    | (have := muldf3CostOf_specA (a := s0.regs 1) (b := s0.regs 2) (by with_reducible assumption)
       omega)
    | (have := muldf3CostOf_specB (a := s0.regs 1) (b := s0.regs 2) (by with_reducible assumption)
         (by with_reducible assumption)
       omega)
    | (have := muldf3CostOf_normal (a := s0.regs 1) (b := s0.regs 2) (by with_reducible assumption)
         (by with_reducible assumption)
       omega)

set_option maxRecDepth 200000 in
set_option maxHeartbeats 2000000 in
/-- The obligation of the cut point `e + 26`. -/
theorem xvc_26 : CutVC Builtins.Generated.Code.muldf3.prog e₀ muldf3ExactSpec (annX e₀) (e₀ + 26) := by
  simp only [Sbpf.CutVC]
  intro s0 hpre _ s hinv
  xmul_inv hinv XI26
  simp only [muldf3ExactSpec] at hpre
  xmul_cu hpre hinv.2 XV26
  replace hinv := hinv.1
  mul_exec [annX, XRem, hinv, muldf3ExactSpec, XI95, XV95, MCuEq, muldf3Core, wideMul, muldf3Round]
  all_goals clear hinv
  all_goals try simp only [Builtins.Udivmod128.cuv_eq]
  all_goals try rw [hcu]
  all_goals revert hpre
  all_goals try mul_exec [muldf3CoreCost, wideMul]
  all_goals intro hpre
  xmul_finish

set_option maxRecDepth 200000 in
set_option maxHeartbeats 2000000 in
/-- The obligation of the cut point `e + 77`. -/
theorem xvc_77 : CutVC Builtins.Generated.Code.muldf3.prog e₀ muldf3ExactSpec (annX e₀) (e₀ + 77) := by
  simp only [Sbpf.CutVC]
  intro s0 hpre _ s hinv
  xmul_inv hinv XI77
  simp only [muldf3ExactSpec] at hpre
  have h0 := hinv.1
  have h2 := hinv.2.1
  have h1 := hinv.2.2.1
  have h6 := hinv.2.2.2.1
  have h3 := hinv.2.2.2.2.1
  have h5 := hinv.2.2.2.2.2.1
  have h4 := hinv.2.2.2.2.2.2.1
  have hs := hinv.2.2.2.2.2.2.2.1
  xmul_cu hpre hinv.2.2.2.2.2.2.2.2 XV77
  clear hinv
  have hinv := h0
  mul_exec [annX, XRem, h0, h2, h1, h6, h3, h5, h4, hs, muldf3ExactSpec, XI26, XI167, XI224, XV26, XV167, XV224, MCuEq, muldf3Impl, muldf3Front, normB, sum_elim_ite]
  all_goals clear hinv
  all_goals try simp only [Builtins.Udivmod128.cuv_eq]
  all_goals try rw [hcu]
  all_goals revert hpre
  all_goals try mul_exec [muldf3SpecialCost, muldf3ClzCost, normB, h0, h2, h1, h6, h3, h5, h4, hs]
  xmul_finish

set_option maxRecDepth 200000 in
set_option maxHeartbeats 2000000 in
/-- The obligation of the cut point `e + 95`. -/
theorem xvc_95 : CutVC Builtins.Generated.Code.muldf3.prog e₀ muldf3ExactSpec (annX e₀) (e₀ + 95) := by
  simp only [Sbpf.CutVC]
  intro s0 hpre _ s hinv
  xmul_inv hinv XI95
  simp only [muldf3ExactSpec] at hpre
  xmul_cu hpre hinv.2 XV95
  replace hinv := hinv.1
  mul_exec [annX, XRem, hinv, muldf3ExactSpec, muldf3RoundFinite, muldf3Pack]
  all_goals clear hinv
  all_goals try simp only [Builtins.Udivmod128.cuv_eq]
  all_goals try rw [hcu]
  all_goals revert hpre
  all_goals try mul_exec [muldf3RoundFiniteCost, muldf3PackCost]
  all_goals intro hpre
  xmul_finish

set_option maxRecDepth 200000 in
set_option maxHeartbeats 2000000 in
/-- The obligation of the cut point `e + 167`. -/
theorem xvc_167 : CutVC Builtins.Generated.Code.muldf3.prog e₀ muldf3ExactSpec (annX e₀) (e₀ + 167) := by
  simp only [Sbpf.CutVC]
  intro s0 hpre _ s hinv
  xmul_inv hinv XI167
  simp only [muldf3ExactSpec] at hpre
  have h8 := hinv.2.1
  have h5 := hinv.2.2.1
  have h4 := hinv.2.2.2.1
  xmul_cu hpre hinv.2.2.2.2 XV167
  replace hinv := hinv.1
  mul_exec [annX, XRem, hinv, h8, h5, h4, hcu, Builtins.Udivmod128.cuv_eq, muldf3ClzCost, muldf3ExactSpec, XI214, XV214, MCuEq, muldf3_normSig_eq (s.regs 5), muldf3_clz64_ne h5, normShift, smear64, popcount64]
  all_goals clear hinv
  xmul_finish

set_option maxRecDepth 200000 in
set_option maxHeartbeats 2000000 in
/-- The obligation of the cut point `e + 214`. -/
theorem xvc_214 : CutVC Builtins.Generated.Code.muldf3.prog e₀ muldf3ExactSpec (annX e₀) (e₀ + 214) := by
  simp only [Sbpf.CutVC]
  intro s0 hpre _ s hinv
  xmul_inv hinv XI214
  simp only [muldf3ExactSpec] at hpre
  have h8 := hinv.2.1
  xmul_cu hpre hinv.2.2 XV214
  replace hinv := hinv.1
  mul_exec [annX, XRem, hinv, h8, muldf3ExactSpec, XI26, XI224, XV26, XV224, MCuEq, normB, normShift]
  all_goals clear hinv
  all_goals try simp only [Builtins.Udivmod128.cuv_eq]
  all_goals try rw [hcu]
  all_goals revert hpre
  all_goals try mul_exec [muldf3ClzCost, normB, normShift]
  all_goals intro hpre
  xmul_finish

set_option maxRecDepth 200000 in
set_option maxHeartbeats 2000000 in
/-- The obligation of the cut point `e + 224`. -/
theorem xvc_224 : CutVC Builtins.Generated.Code.muldf3.prog e₀ muldf3ExactSpec (annX e₀) (e₀ + 224) := by
  simp only [Sbpf.CutVC]
  intro s0 hpre _ s hinv
  xmul_inv hinv XI224
  simp only [muldf3ExactSpec] at hpre
  xmul_cu hpre hinv.2 XV224
  replace hinv := hinv.1
  mul_exec [annX, XRem, hinv, muldf3ExactSpec, XI269, XV269, MCuEq, normSig, normShift, clz64, smear64, popcount64]
  all_goals clear hinv
  all_goals try simp only [Builtins.Udivmod128.cuv_eq]
  all_goals try rw [hcu]
  all_goals revert hpre
  all_goals try mul_exec [normSig, normShift, clz64, smear64, popcount64, muldf3ClzCost]
  all_goals intro hpre
  xmul_finish

set_option maxRecDepth 200000 in
set_option maxHeartbeats 2000000 in
/-- The obligation of the cut point `e + 269`. -/
theorem xvc_269 : CutVC Builtins.Generated.Code.muldf3.prog e₀ muldf3ExactSpec (annX e₀) (e₀ + 269) := by
  simp only [Sbpf.CutVC]
  intro s0 hpre _ s hinv
  xmul_inv hinv XI269
  simp only [muldf3ExactSpec] at hpre
  xmul_cu hpre hinv.2 XV269
  replace hinv := hinv.1
  mul_exec [annX, XRem, hinv, muldf3ExactSpec, XI26, XV26, MCuEq, normShift]
  all_goals clear hinv
  all_goals try simp only [Builtins.Udivmod128.cuv_eq]
  all_goals try rw [hcu]
  all_goals revert hpre
  all_goals try mul_exec [normShift]
  all_goals intro hpre
  xmul_finish

/-- The cut point after the function: its invariant is `False`. -/
theorem xvc_278 : CutVC Builtins.Generated.Code.muldf3.prog e₀ muldf3ExactSpec (annX e₀) (e₀ + 278) := by
  intro s0 _ _ s hinv
  simp [Annot.invAt, annX] at hinv

/-- The bytecode of `__muldf3` computes `muldf3Impl (r1) (r2)` in `r0` and uses exactly
`muldf3CostOf (r1) (r2)` CUs (its code alone, from slot 0). -/
theorem muldf3_cu_exact_local : Satisfies Builtins.Generated.Code.muldf3.prog 0 muldf3ExactSpec :=
  vcgen_sound_split (by simp only [Sbpf.CutsAnnotated, annX]; decide) @xvc_entry
    ⟨@xvc_26, @xvc_77, @xvc_95, @xvc_167, @xvc_214, @xvc_224, @xvc_269, @xvc_278⟩

/-- `muldf3_cu_exact_local`, wherever a program holds the code. -/
theorem muldf3_cu_exact_at (p : Program) (e : Nat)
    (h : Contains p e Builtins.Generated.Code.muldf3) : Satisfies p e muldf3ExactSpec :=
  muldf3_cu_exact_local.at_leaf muldf3_leaf h (by pc_free)

end Builtins.Float.Muldf3
