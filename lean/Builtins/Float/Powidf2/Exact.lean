import Builtins.Float.Powidf2.ExactAnnot

/-!
# `__powidf2`: the exact cost of every input (proved)

`powidf2_cu_exact_local` (in the local program `powidf2Q`, `Powidf2/Local.lean`; anywhere a
program holds the three codes: `powidf2_cu_exact_at`): the bytecode of `__powidf2` returns
`powidf2Impl a b` in `r0`, writes no memory, and uses exactly `powidf2CostOf a b` CUs
(`Builtins/Float/Powidf2/Cost.lean`): its own instructions and, for each call, the callee's
exact cost on its operands (`Muldf3.muldf3_cu_exact_at`, `Divdf3.divdf3_cu_exact_at`). The annotation is in
`Builtins/Float/Powidf2/ExactAnnot.lean`. Each obligation executes its paths with `pw_exec`,
closes the result goals by unfolding the transcription one round (`Powidf2/Bits.lean`), and
the CU goals by unfolding the cost one round (`Builtins/Float/Powidf2/CostBits.lean`) in the
CU clause and `pw_omega`.

The path tests are put into the CU equation by rewriting (`ite_eq_left`, `ite_eq_right`), not
by `simp` rewriting the tests to `True`/`False`: the kernel checks the latter's proofs (on
the loops' `if`s) only by unfolding the transcriptions.
-/

open Sbpf Builtins.Float Ieee754.Binary64

namespace Builtins.Float.Powidf2

set_option maxHeartbeats 4000000
set_option linter.unusedSimpArgs false
-- One proof at a time (no parallel elaboration), to bound the memory.
set_option Elab.async false

theorem xvc_entry_neg : Muldf3.EntryVCIf powidf2Q e₀ powidf2ExactSpec (annX e₀) negB := by
  simp only [Muldf3.EntryVCIf]
  intro s0 hpre hpc hs
  unfold negB at hs
  have hd : s0.frames.length + 1 < 64 := hpre.1.1
  have hr10 : (s0.regs 10).toNat + 4096 < 2 ^ 64 := hpre.1.2.1
  have hC := hpre.2
  have hz := powidf2Abs_ne_zero_of_neg _ hs
  pw_exec [powidf2_slt, hs, powidf2_shr_neg _ hs, powidf2_and_one_neg, powidf2_nat_neg _ hs,
    annX, PRem, XI56, XI78, PCuEq, Divdf3.divdf3ExactSpec, powidf2ExactSpec]
  all_goals vcgen_split
  all_goals vcgen_destruct
  all_goals vcgen_canon
  all_goals try simp only [Builtins.Udivmod128.cuv_eq] at *
  all_goals try vcgen_solve
  all_goals try pw_omega
  all_goals try (exfalso; exact hz ‹_›)
  -- the results
  all_goals try (rw [‹(_ : State).regs 0 = Divdf3.divdf3Impl _ _›])
  all_goals try (simp only [res, powidf2Impl_reg, hs, ite_true, oneBits]
                 all_goals first
                 | ((rw [powidf2Trail_odd hz ‹_›,
                     powidf2Loop_done' ‹_›]) <;> rfl)
                 | ((rw [powidf2Trail_odd hz ‹_›]) <;> rfl)
                 | rfl)
  -- the costs
  all_goals try (
    have e := powidf2CostOf_neg_even (s0.regs 1) (s0.regs 2) hs (by with_reducible assumption)
    pw_omega)
  all_goals try (
    have h1 : ¬ powidf2Abs (s0.regs 2) &&& 1#64 = 0#64 := by with_reducible assumption
    have h2 : powidf2Abs (s0.regs 2) < 2#64 := by with_reducible assumption
    have e := powidf2CostOf_neg_odd (s0.regs 1) (s0.regs 2) hs h1
    rw [powidf2RestCostOf_lt h2, ite_eq_left (rfl : true = true)] at e
    try rw [powidf2_oneBits] at e
    try rw [powidf2_oneBits]
    pw_omega)
  all_goals try (
    have h1 : ¬ powidf2Abs (s0.regs 2) &&& 1#64 = 0#64 := by with_reducible assumption
    have h2 : 2#64 ≤ powidf2Abs (s0.regs 2) := by with_reducible assumption
    have e := powidf2CostOf_neg_odd (s0.regs 1) (s0.regs 2) hs h1
    rw [powidf2RestCostOf_ge h2, ite_eq_left (rfl : true = true), ite_eq_left (rfl : true = true)] at e
    try rw [powidf2_oneBits] at e
    try rw [powidf2_oneBits]
    pw_omega)

theorem xvc_entry_pos : Muldf3.EntryVCIf powidf2Q e₀ powidf2ExactSpec (annX e₀)
    (fun s0 => ¬ negB s0) := by
  simp only [Muldf3.EntryVCIf]
  intro s0 hpre hpc hs
  unfold negB at hs
  have hd : s0.frames.length + 1 < 64 := hpre.1.1
  have hr10 : (s0.regs 10).toNat + 4096 < 2 ^ 64 := hpre.1.2.1
  have hC := hpre.2
  pw_exec [powidf2_slt, hs, powidf2_shr_pos _ hs, powidf2_and_one_pos (s0.regs 2),
    powidf2_nat_pos _ hs, annX, PRem, XI19, XI36, PCuEq, powidf2ExactSpec]
  all_goals vcgen_split
  all_goals vcgen_destruct
  all_goals vcgen_canon
  all_goals try simp only [Builtins.Udivmod128.cuv_eq] at *
  all_goals try vcgen_solve
  all_goals try pw_omega
  -- the results
  all_goals try (simp only [res, powidf2Impl_reg, hs, ite_false, oneBits]
                 all_goals first
                 | (simp only [‹powidf2Abs (s0.regs 2) = 0#64›, ite_true]; rfl)
                 | ((simp only [‹¬ powidf2Abs (s0.regs 2) = 0#64›, ite_false]
                     rw [powidf2Trail_odd ‹_› ‹_›, powidf2Loop_done' ‹_›]) <;> rfl)
                 | ((simp only [‹¬ powidf2Abs (s0.regs 2) = 0#64›, ite_false]
                     rw [powidf2Trail_odd ‹_› ‹_›]) <;> rfl)
                 | ((simp only [‹¬ powidf2Abs (s0.regs 2) = 0#64›, ite_false]) <;> rfl))
  -- the costs
  all_goals try (
    have e := powidf2CostOf_pos_zero (s0.regs 1) (s0.regs 2) hs (by with_reducible assumption)
    pw_omega)
  all_goals try (
    have e := powidf2CostOf_pos_even (s0.regs 1) (s0.regs 2) hs (by with_reducible assumption)
      (by with_reducible assumption)
    pw_omega)
  all_goals try (
    have h1 : ¬ powidf2Abs (s0.regs 2) &&& 1#64 = 0#64 := by with_reducible assumption
    have h2 : powidf2Abs (s0.regs 2) < 2#64 := by with_reducible assumption
    have e := powidf2CostOf_pos_odd (s0.regs 1) (s0.regs 2) hs h1
    rw [powidf2RestCostOf_lt h2, ite_eq_right (Bool.false_ne_true)] at e
    pw_omega)
  all_goals try (
    have h1 : ¬ powidf2Abs (s0.regs 2) &&& 1#64 = 0#64 := by with_reducible assumption
    have h2 : 2#64 ≤ powidf2Abs (s0.regs 2) := by with_reducible assumption
    have e := powidf2CostOf_pos_odd (s0.regs 1) (s0.regs 2) hs h1
    rw [powidf2RestCostOf_ge h2, ite_eq_right (Bool.false_ne_true), ite_eq_right (Bool.false_ne_true)] at e
    pw_omega)

theorem xvc_19 : CutVC powidf2Q e₀ powidf2ExactSpec (annX e₀) (e₀ + 19) := by
  simp only [Sbpf.CutVC]
  intro s0 hpre hpc s hinv
  have hd : s0.frames.length + 1 < 64 := hpre.1.1
  have hr10 : (s0.regs 10).toNat + 4096 < 2 ^ 64 := hpre.1.2.1
  have hC := hpre.2
  simp only [Sbpf.Annot.invAt, annX, Nat.add_left_cancel_iff, Nat.reduceEqDiff, ite_true,
    ite_false, Option.elim, XI19, I19, Sbpf.cutState, Sbpf.reduceFinValLit, reduceIte] at hinv
  have hres := hinv.1.1
  have h68 := hinv.1.2.1
  have hne := hinv.1.2.2.1
  have hev := hinv.1.2.2.2
  have hcu := pcu_of hC hinv.2
  rw [powidf2TrailCostOf_even hne hev] at hcu
  clear hinv
  pw_exec [h68, hcu, annX, PRem, XI19, XI36, PCuEq, Muldf3.muldf3ExactSpec, powidf2ExactSpec]
  all_goals vcgen_split
  all_goals vcgen_destruct
  all_goals vcgen_canon
  all_goals try simp only [Builtins.Udivmod128.cuv_eq] at *
  all_goals try vcgen_solve
  all_goals try omega
  all_goals try (exfalso; exact powidf2_shr_ne_zero' hne hev ‹_›)
  all_goals try (exact (powidf2_shr_and_one _).mpr ‹_›)
  -- the results
  all_goals try (rw [‹(_ : State).regs 0 = Muldf3.muldf3Impl _ _›])
  all_goals try (rw [show powidf2Impl (s0.regs 1) ((s0.regs 2).setWidth 32) = res s0 from rfl])
  all_goals try (rw [hres])
  all_goals try (rw [powidf2Trail_even hne hev]; done)
  all_goals try (rw [powidf2Trail_next_odd hne hev ‹_›]; done)
  all_goals try (rw [powidf2Trail_next_odd hne hev ‹_›, powidf2Loop_done' ‹_›]; done)
  -- the costs
  all_goals try (simp only [mulI] at hcu; omega)
  all_goals try (rw [powidf2TrailCostOf_shr_odd ‹_›, powidf2RestCostOf_lt ‹_›] at hcu
                 simp only [mulI, Bool.false_eq_true, ite_false] at hcu; omega)
  all_goals try (rw [powidf2TrailCostOf_shr_odd ‹_›, powidf2RestCostOf_ge ‹_›] at hcu
                 simp only [mulI, Bool.false_eq_true, ite_false] at hcu; omega)

theorem xvc_36 : CutVC powidf2Q e₀ powidf2ExactSpec (annX e₀) (e₀ + 36) := by
  simp only [Sbpf.CutVC]
  intro s0 hpre hpc s hinv
  have hd : s0.frames.length + 1 < 64 := hpre.1.1
  have hr10 : (s0.regs 10).toNat + 4096 < 2 ^ 64 := hpre.1.2.1
  have hC := hpre.2
  simp only [Sbpf.Annot.invAt, annX, Nat.add_left_cancel_iff, Nat.reduceEqDiff, ite_true,
    ite_false, Option.elim, XI36, I36, Sbpf.cutState, Sbpf.reduceFinValLit, reduceIte] at hinv
  have hres := hinv.1.1
  have h2 := hinv.1.2
  have hcu := pcu_of hC hinv.2
  rw [powidf2LoopCostOf_step h2] at hcu
  clear hinv
  pw_exec [annX, PRem, XI36, PCuEq, Muldf3.muldf3ExactSpec, powidf2ExactSpec]
  all_goals vcgen_split
  all_goals vcgen_destruct
  all_goals vcgen_canon
  all_goals try simp only [Builtins.Udivmod128.cuv_eq] at *
  all_goals try vcgen_solve
  all_goals try pw_omega
  all_goals try (exact powidf2_shr_ge ‹_›)
  -- the results
  all_goals try (
    (try rw [show powidf2Impl (s0.regs 1) ((s0.regs 2).setWidth 32) = res s0 from rfl])
    rw [hres, powidf2Loop_step' h2]
    simp only [*, ite_true, ite_false, not_false_eq_true, powidf2Loop_done_shr]
    done)
  -- the costs
  all_goals try regs_subst
  all_goals try regs_subst
  all_goals try simp only [mulI] at hcu
  all_goals try (have h2' : s.regs 8 &&& 2#64 = 0#64 := by with_reducible assumption
                 rw [ite_eq_left h2', ite_eq_left h2'] at hcu)
  all_goals try (have h2' : ¬ s.regs 8 &&& 2#64 = 0#64 := by with_reducible assumption
                 rw [ite_eq_right h2', ite_eq_right h2'] at hcu)
  all_goals try (rw [powidf2LoopCostOf_done_shr (show s.regs 8 ≤ 3#64 by with_reducible assumption)] at hcu)
  all_goals try pw_omega

theorem xvc_56 : CutVC powidf2Q e₀ powidf2ExactSpec (annX e₀) (e₀ + 56) := by
  simp only [Sbpf.CutVC]
  intro s0 hpre hpc s hinv
  have hd : s0.frames.length + 1 < 64 := hpre.1.1
  have hr10 : (s0.regs 10).toNat + 4096 < 2 ^ 64 := hpre.1.2.1
  have hC := hpre.2
  simp only [Sbpf.Annot.invAt, annX, Nat.add_left_cancel_iff, Nat.reduceEqDiff, ite_true,
    ite_false, Option.elim, XI56, I56, Sbpf.cutState, Sbpf.reduceFinValLit, reduceIte] at hinv
  have hres := hinv.1.1
  have h78 := hinv.1.2.1
  have hne := hinv.1.2.2.1
  have hev := hinv.1.2.2.2
  have hcu := pcu_of hC hinv.2
  rw [powidf2TrailCostOf_even hne hev] at hcu
  clear hinv
  pw_exec [h78, hcu, annX, PRem, XI56, XI78, PCuEq, Muldf3.muldf3ExactSpec, Divdf3.divdf3ExactSpec,
    powidf2ExactSpec]
  all_goals vcgen_split
  all_goals vcgen_destruct
  all_goals vcgen_canon
  all_goals try simp only [Builtins.Udivmod128.cuv_eq] at *
  all_goals try vcgen_solve
  all_goals try pw_omega
  all_goals try (exfalso; exact powidf2_shr_ne_zero' hne hev ‹_›)
  all_goals try (exact (powidf2_shr_and_one _).mpr ‹_›)
  -- the results
  all_goals try (
    (try rw [show powidf2Impl (s0.regs 1) ((s0.regs 2).setWidth 32) = res s0 from rfl])
    rw [hres]
    first
    | rw [powidf2Trail_next_odd hne hev ‹_›]
    | rw [powidf2Trail_even hne hev]
    simp only [*, oneBits, powidf2Loop_done']
    try rfl
    done)
  -- the costs
  all_goals try regs_subst
  all_goals try regs_subst
  all_goals try simp only [mulI] at hcu
  all_goals try pw_omega
  all_goals try (
    have h2' : ¬ s.regs 8 &&& 2#64 = 0#64 := by with_reducible assumption
    have h1' : s.regs 8 >>> 1 < 2#64 := by with_reducible assumption
    rw [powidf2TrailCostOf_shr_odd h2', powidf2RestCostOf_lt h1', ite_eq_left (rfl : true = true)] at hcu
    try rw [powidf2_oneBits] at hcu
    try rw [powidf2_oneBits]
    pw_omega)
  all_goals try (
    have h2' : ¬ s.regs 8 &&& 2#64 = 0#64 := by with_reducible assumption
    have h1' : 2#64 ≤ s.regs 8 >>> 1 := by with_reducible assumption
    rw [powidf2TrailCostOf_shr_odd h2', powidf2RestCostOf_ge h1', ite_eq_left (rfl : true = true),
      ite_eq_left (rfl : true = true)] at hcu
    try rw [powidf2_oneBits] at hcu
    try rw [powidf2_oneBits]
    pw_omega)

theorem xvc_78 : CutVC powidf2Q e₀ powidf2ExactSpec (annX e₀) (e₀ + 78) := by
  simp only [Sbpf.CutVC]
  intro s0 hpre hpc s hinv
  have hd : s0.frames.length + 1 < 64 := hpre.1.1
  have hr10 : (s0.regs 10).toNat + 4096 < 2 ^ 64 := hpre.1.2.1
  have hC := hpre.2
  simp only [Sbpf.Annot.invAt, annX, Nat.add_left_cancel_iff, Nat.reduceEqDiff, ite_true,
    ite_false, Option.elim, XI78, I78, Sbpf.cutState, Sbpf.reduceFinValLit, reduceIte] at hinv
  have hres := hinv.1.1
  have h2 := hinv.1.2
  have hcu := pcu_of hC hinv.2
  rw [powidf2LoopCostOf_step h2] at hcu
  clear hinv
  pw_exec [annX, PRem, XI78, PCuEq, Muldf3.muldf3ExactSpec, Divdf3.divdf3ExactSpec, powidf2ExactSpec]
  all_goals vcgen_split
  all_goals vcgen_destruct
  all_goals vcgen_canon
  all_goals try simp only [Builtins.Udivmod128.cuv_eq] at *
  all_goals try vcgen_solve
  all_goals try pw_omega
  all_goals try (exact powidf2_shr_ge ‹_›)
  -- the results
  all_goals try (
    (try rw [show powidf2Impl (s0.regs 1) ((s0.regs 2).setWidth 32) = res s0 from rfl])
    rw [hres, powidf2Loop_step' h2]
    simp only [*, ite_true, ite_false, not_false_eq_true, powidf2Loop_done_shr, oneBits]
    try rfl
    done)
  -- the costs
  all_goals try regs_subst
  all_goals try regs_subst
  all_goals try simp only [mulI] at hcu
  all_goals try (rw [powidf2Loop_step' h2] at hcu)
  all_goals try simp only [mulI] at hcu
  all_goals try (have h2' : s.regs 8 &&& 2#64 = 0#64 := by with_reducible assumption
                 rw [ite_eq_left h2', ite_eq_left h2'] at hcu)
  all_goals try (have h2' : ¬ s.regs 8 &&& 2#64 = 0#64 := by with_reducible assumption
                 rw [ite_eq_right h2', ite_eq_right h2'] at hcu)
  all_goals try (have h3' : s.regs 8 ≤ 3#64 := by with_reducible assumption
                 rw [powidf2LoopCostOf_done_shr h3', powidf2Loop_done_shr h3'] at hcu)
  all_goals try rw [powidf2_oneBits] at hcu
  all_goals try rw [powidf2_oneBits]
  all_goals try pw_omega

/-- `__powidf2` computes `powidf2Impl` and uses exactly `powidf2CostOf a b` CUs (the local
program). -/
theorem powidf2_cu_exact_local : Satisfies powidf2Q 0 powidf2ExactSpec :=
  vcgen_sound_split (by simp only [Sbpf.CutsAnnotated, annX]; decide)
    (@Muldf3.EntryVC.of_cases _ _ _ _ _ @xvc_entry_neg @xvc_entry_pos)
    ⟨@xvc_19, @xvc_36, @xvc_56, @xvc_78⟩

/-- `__powidf2` computes `powidf2Impl` and uses exactly `powidf2CostOf a b` CUs, in any
program that holds its code at `e`, `__muldf3`'s at `em` and `__divdf3`'s at `ed`, each call
reaching its callee. -/
theorem powidf2_cu_exact_at (p : Program) (e em ed : Nat)
    (h : Contains p e Builtins.Generated.Code.powidf2)
    (hm : Contains p em Builtins.Generated.Code.muldf3)
    (hd : Contains p ed Builtins.Generated.Code.divdf3)
    (hcm : ∀ k ∈ powidf2MulSites, CallsTo p (e + k) em) (hcd : CallsTo p (e + 75) ed) :
    Satisfies p e powidf2ExactSpec :=
  Satisfies.reloc (x := (⟨0, 93⟩, e)) (powidf2_link h hm hd hcm hcd)
    (by simp [powidf2Pieces]) (by pc_free) powidf2_cu_exact_local

end Builtins.Float.Powidf2
