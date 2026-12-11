import Builtins.Float.Powisf2.ExactAnnot
import Builtins.Float.Powisf2.CostBits

/-!
# `__powisf2`: the exact cost of every input (proved)

`powisf2_cu_exact_local` (in its local program `powisf2Q`; anywhere a program holds the three
codes: `powisf2_cu_exact_at`): the bytecode of `__powisf2` returns `powisf2Impl a b` in `r0`, writes no
memory, and uses exactly `powisf2CostOf a b` CUs (`Builtins/Float/Powisf2/Cost.lean`): its
own instructions and, for each call, the callee's exact cost on its operands
(`Mulsf3.mulsf3_cu_exact_at`, `Divsf3.divsf3_cu_exact_at`). The annotation is in
`Builtins/Float/Powisf2/ExactAnnot.lean`. The entry is split on the exponent's sign
(`psfEntryVC_of_cases`); at each loop head the mask register is `2^k`, `k` generalized
(`powisfLog`), and the round's cost and result are unfolded once (`powisfTrailCostOf_step`,
`powisfLoopCostOf_step`, `powisfTrail_step`, `powisfLoop_step`). Each obligation executes its
paths with `psf_exec`, closes the result goals by deciding the round's tests with the path's,
and the CU goals by rewriting the CU clause with the same tests (`ite_eq_left`,
`ite_eq_right`, not `simp`, whose proofs the kernel would check by unfolding the
transcriptions) and `psf_omega`.
-/

open Sbpf Builtins.Float Ieee754.Binary32

namespace Builtins.Float.Powisf2

set_option maxHeartbeats 4000000
set_option linter.unusedSimpArgs false
set_option Elab.async false

theorem psx_entry_pos : Muldf3.EntryVCIf powisf2Q e₀ powisf2ExactSpec (annX e₀)
    (fun s0 => ¬ negB s0) := by
  simp only [Muldf3.EntryVCIf]
  intro s0 hpre hpc hs
  unfold negB at hs
  have hd : s0.frames.length + 1 < 64 := hpre.1.1
  have hr10 : (s0.regs 10).toNat + 4096 < 2 ^ 64 := hpre.1.2.1
  have hC := hpre.2
  psf_exec [powisf2_slt, hs, powisf2_shr_pos _ hs, powisf2_and_one_pos (s0.regs 2),
    powisf2_nat_pos _ hs, annX, PsRem, XI14, XI23, PsCuEq, powisf2ExactSpec, mulCall, divCall,
    powisfLog_two, powisfMask_one]
  all_goals vcgen_split
  all_goals vcgen_destruct
  all_goals vcgen_canon
  all_goals try simp only [Builtins.Udivmod128.cuv_eq] at *
  all_goals try vcgen_solve
  -- the results
  all_goals try (
    simp only [res, powisf2Impl_reg, hs, ite_false]
    first
    | (rw [ite_eq_left ‹powisf2Abs (s0.regs 2) = 0#64›])
    | (simp only [‹¬ powisf2Abs (s0.regs 2) = 0#64›, ite_false]
       rw [powisfStart_odd ‹_›, powisfRest_lt (by rw [powisfMask_one]; with_reducible assumption)]
       simp only [ite_true, powisfQuiet]
       first
       | rw [ite_eq_left ‹_›]
       | rw [ite_eq_right (BitVec.not_lt.mpr ‹_›)])
    | (simp only [‹¬ powisf2Abs (s0.regs 2) = 0#64›, ite_false]
       rw [powisfStart_odd ‹_›, powisfRest_ge (by rw [powisfMask_one]; exact BitVec.not_lt.mpr ‹_›)])
    | (simp only [‹¬ powisf2Abs (s0.regs 2) = 0#64›, ite_false]
       rw [powisfStart_even ‹_›]))
  all_goals try (exact (powisf2_and_one_iff _).mp ‹_›)
  -- the costs
  all_goals try (
    have e := powisf2CostOf_pos_zero (s0.regs 1) (s0.regs 2) hs (by with_reducible assumption)
    psf_omega)
  all_goals try (
    have e := powisf2CostOf_pos_even (s0.regs 1) (s0.regs 2) hs (by with_reducible assumption)
      (by with_reducible assumption)
    psf_omega)
  all_goals try (
    have h1 : ¬ powisf2Abs (s0.regs 2) &&& 1#64 = 0#64 := by with_reducible assumption
    have h2 : powisf2Abs (s0.regs 2) < powisfMask 1 := by
      rw [powisfMask_one]; with_reducible assumption
    have e := powisf2CostOf_pos_odd (s0.regs 1) (s0.regs 2) hs (by with_reducible assumption) h1
    rw [powisfRestCostOf_lt h2, ite_eq_right Bool.false_ne_true] at e
    psf_omega)
  all_goals try (
    have h1 : ¬ powisf2Abs (s0.regs 2) &&& 1#64 = 0#64 := by with_reducible assumption
    have h2 : ¬ powisf2Abs (s0.regs 2) < powisfMask 1 := by
      rw [powisfMask_one]; exact BitVec.not_lt.mpr ‹_›
    have e := powisf2CostOf_pos_odd (s0.regs 1) (s0.regs 2) hs (by with_reducible assumption) h1
    rw [powisfRestCostOf_ge h2, ite_eq_right Bool.false_ne_true] at e
    psf_omega)


theorem psx_entry_neg : Muldf3.EntryVCIf powisf2Q e₀ powisf2ExactSpec (annX e₀)
    negB := by
  simp only [Muldf3.EntryVCIf]
  intro s0 hpre hpc hs
  unfold negB at hs
  have hd : s0.frames.length + 1 < 64 := hpre.1.1
  have hr10 : (s0.regs 10).toNat + 4096 < 2 ^ 64 := hpre.1.2.1
  have hC := hpre.2
  have hz := powisf2Abs_ne_zero_of_neg _ hs
  psf_exec [powisf2_slt, hs, powisf2_shr_neg _ hs, powisf2_and_one_neg, powisf2_nat_neg _ hs,
    annX, PsRem, XI45, XI55, PsCuEq, powisf2ExactSpec, mulCall, divCall, Divsf3.divsf3ExactSpec,
    powisfLog_two, powisfMask_one]
  all_goals vcgen_split
  all_goals vcgen_destruct
  all_goals vcgen_canon
  all_goals try simp only [Builtins.Udivmod128.cuv_eq] at *
  all_goals try vcgen_solve
  all_goals try (exfalso; exact hz ‹_›)
  -- the results
  all_goals try (rw [‹(_ : State).regs 0 = Divsf3.divsf3Impl _ _›])
  all_goals try (
    simp only [res, powisf2Impl_reg, hs, ite_true]
    first
    | (rw [powisfStart_odd ‹_›, powisfRest_lt (by rw [powisfMask_one]; with_reducible assumption)]
       rfl)
    | (rw [powisfStart_odd ‹_›, powisfRest_ge (by rw [powisfMask_one]; exact BitVec.not_lt.mpr ‹_›)])
    | (rw [powisfStart_even ‹_›]))
  all_goals try (exact (powisf2_and_one_iff _).mp ‹_›)
  -- the costs
  all_goals try (
    have e := powisf2CostOf_neg_even (s0.regs 1) (s0.regs 2) hs (by with_reducible assumption)
    psf_omega)
  all_goals try (
    have h1 : ¬ powisf2Abs (s0.regs 2) &&& 1#64 = 0#64 := by with_reducible assumption
    have h2 : powisf2Abs (s0.regs 2) < powisfMask 1 := by
      rw [powisfMask_one]; with_reducible assumption
    have e := powisf2CostOf_neg_odd (s0.regs 1) (s0.regs 2) hs h1
    rw [powisfRestCostOf_lt h2, ite_eq_left rfl, psf_oneReg] at e
    psf_omega)
  all_goals try (
    have h1 : ¬ powisf2Abs (s0.regs 2) &&& 1#64 = 0#64 := by with_reducible assumption
    have h2 : ¬ powisf2Abs (s0.regs 2) < powisfMask 1 := by
      rw [powisfMask_one]; exact BitVec.not_lt.mpr ‹_›
    have e := powisf2CostOf_neg_odd (s0.regs 1) (s0.regs 2) hs h1
    rw [powisfRestCostOf_ge h2, ite_eq_left rfl] at e
    psf_omega)


theorem psx_vc_14 : CutVC powisf2Q e₀ powisf2ExactSpec (annX e₀) (e₀ + 14) := by
  simp only [Sbpf.CutVC]
  intro s0 hpre hpc s hinv
  have hd : s0.frames.length + 1 < 64 := hpre.1.1
  have hr10 : (s0.regs 10).toNat + 4096 < 2 ^ 64 := hpre.1.2.1
  have hC := hpre.2
  simp only [Sbpf.Annot.invAt, annX, Nat.add_left_cancel_iff, Nat.reduceEqDiff, ite_true,
    ite_false, Option.elim, XI14, I14, Sbpf.cutState, Sbpf.reduceFinValLit, reduceIte] at hinv
  have h7 := hinv.1.1
  have h8 := hinv.1.2.1
  have hres := hinv.1.2.2.1
  have hne := hinv.1.2.2.2.1
  have hmod := hinv.1.2.2.2.2
  have hcu := psf_cu_of hC hinv.2
  clear hinv
  generalize hk : powisfLog (s.regs 8) = k at h8 hres hmod hcu
  have hN32 := powisf2Abs_lt32 (s0.regs 2)
  have hkle : 2 ^ k ≤ (nOf s0).toNat :=
    powisf_le_of_mod (fun h => hne (BitVec.eq_of_toNat_eq (by simpa using h))) hmod
  have hk32 : k < 32 := powisf_k_lt hkle hN32
  rw [powisfTrailCostOf_step (by omega)] at hcu
  psf_exec [h7, h8, hcu, annX, PsRem, XI14, XI23, PsCuEq, Mulsf3.mulsf3ExactSpec,
    powisf2ExactSpec, mulCall, powisfMask_shl, psf_mask_and_comm,
    powisfLog_mask (show k + 1 < 64 by omega)]
  all_goals vcgen_split
  all_goals vcgen_destruct
  all_goals vcgen_canon
  all_goals try simp only [Builtins.Udivmod128.cuv_eq] at *
  all_goals try vcgen_solve
  all_goals try regs_subst
  all_goals try regs_subst
  -- the results
  all_goals try (
    (try rw [show powisf2Impl (s0.regs 1) ((s0.regs 2).setWidth 32) = res s0 from rfl])
    rw [hres, powisfTrail_step (by omega)]
    (try simp only [← BitVec.not_lt] at *)
    simp only [mulI, *, ite_true, ite_false, powisfRest, powisfQuiet, not_false_eq_true,
      Bool.false_eq_true]
    done)
  -- the facts
  all_goals try (exact powisf_mod_succ hmod ((powisf_and_mask_iff _ (by omega)).mp ‹_›))
  all_goals try (
    have := BitVec.le_def.mp ‹powisfMask (k + 1) ≤ nOf s0›
    rwa [powisfMask_toNat (by omega)] at this)
  -- the costs
  all_goals try simp only [mulI] at hcu
  all_goals try (rw [ite_eq_left ‹nOf s0 &&& powisfMask k = 0#64›] at hcu; psf_omega)
  all_goals try (
    rw [ite_eq_right ‹¬ nOf s0 &&& powisfMask k = 0#64›, powisfRestCostOf_lt ‹_›,
      ite_eq_right Bool.false_ne_true] at hcu
    psf_omega)
  all_goals try (
    rw [ite_eq_right ‹¬ nOf s0 &&& powisfMask k = 0#64›,
      powisfRestCostOf_ge (BitVec.not_lt.mpr ‹powisfMask (k + 1) ≤ nOf s0›),
      ite_eq_right Bool.false_ne_true] at hcu
    psf_omega)


theorem psx_vc_23 : CutVC powisf2Q e₀ powisf2ExactSpec (annX e₀) (e₀ + 23) := by
  simp only [Sbpf.CutVC]
  intro s0 hpre hpc s hinv
  have hd : s0.frames.length + 1 < 64 := hpre.1.1
  have hr10 : (s0.regs 10).toNat + 4096 < 2 ^ 64 := hpre.1.2.1
  have hC := hpre.2
  simp only [Sbpf.Annot.invAt, annX, Nat.add_left_cancel_iff, Nat.reduceEqDiff, ite_true,
    ite_false, Option.elim, XI23, I23, Sbpf.cutState, Sbpf.reduceFinValLit, reduceIte] at hinv
  have h7 := hinv.1.1
  have h8 := hinv.1.2.1
  have hres := hinv.1.2.2.1
  have hkle := hinv.1.2.2.2
  have hcu := psf_cu_of hC hinv.2
  clear hinv
  generalize hk : powisfLog (s.regs 8) = k at h8 hres hkle hcu
  have hN32 := powisf2Abs_lt32 (s0.regs 2)
  have hk32 : k < 32 := powisf_k_lt hkle hN32
  rw [powisfLoopCostOf_step (by omega)] at hcu
  psf_exec [h7, h8, hcu, annX, PsRem, XI23, PsCuEq, Mulsf3.mulsf3ExactSpec,
    powisf2ExactSpec, mulCall, powisfMask_shl, psf_mask_and_comm,
    powisfLog_mask (show k + 1 < 64 by omega)]
  all_goals vcgen_split
  all_goals vcgen_destruct
  all_goals vcgen_canon
  all_goals try simp only [Builtins.Udivmod128.cuv_eq] at *
  all_goals try vcgen_solve
  all_goals try regs_subst
  all_goals try regs_subst
  -- the results
  all_goals try (
    (try rw [show powisf2Impl (s0.regs 1) ((s0.regs 2).setWidth 32) = res s0 from rfl])
    rw [hres, powisfLoop_step (by omega)]
    (try simp only [← BitVec.not_lt] at *)
    simp only [mulI, *, ite_true, ite_false, not_false_eq_true, Bool.false_eq_true]
    done)
  -- the facts
  all_goals try (exact powisf_le_succ hkle ((powisf_and_mask_iff _ (by omega)).mp ‹_›))
  all_goals try (
    have := BitVec.le_def.mp ‹powisfMask (k + 1) ≤ nOf s0›
    rwa [powisfMask_toNat (by omega)] at this)
  -- the costs
  all_goals try simp only [mulI] at hcu
  all_goals try (rw [ite_eq_left ‹nOf s0 &&& powisfMask k = 0#64›] at hcu; psf_omega)
  all_goals try (
    rw [ite_eq_right ‹¬ nOf s0 &&& powisfMask k = 0#64›, ite_eq_left ‹nOf s0 < powisfMask (k + 1)›,
      ite_eq_right Bool.false_ne_true] at hcu
    psf_omega)
  all_goals try (
    rw [ite_eq_right ‹¬ nOf s0 &&& powisfMask k = 0#64›,
      ite_eq_right (BitVec.not_lt.mpr ‹powisfMask (k + 1) ≤ nOf s0›)] at hcu
    psf_omega)
  all_goals try (rw [ite_eq_right ‹¬ nOf s0 &&& powisfMask k = 0#64›] at hcu; psf_omega)


theorem psx_vc_45 : CutVC powisf2Q e₀ powisf2ExactSpec (annX e₀) (e₀ + 45) := by
  simp only [Sbpf.CutVC]
  intro s0 hpre hpc s hinv
  have hd : s0.frames.length + 1 < 64 := hpre.1.1
  have hr10 : (s0.regs 10).toNat + 4096 < 2 ^ 64 := hpre.1.2.1
  have hC := hpre.2
  simp only [Sbpf.Annot.invAt, annX, Nat.add_left_cancel_iff, Nat.reduceEqDiff, ite_true,
    ite_false, Option.elim, XI45, I45, Sbpf.cutState, Sbpf.reduceFinValLit, reduceIte] at hinv
  have h8 := hinv.1.1
  have h7 := hinv.1.2.1
  have hres := hinv.1.2.2.1
  have hne := hinv.1.2.2.2.1
  have hmod := hinv.1.2.2.2.2
  have hcu := psf_cu_of hC hinv.2
  clear hinv
  generalize hk : powisfLog (s.regs 7) = k at h7 hres hmod hcu
  have hN32 := powisf2Abs_lt32 (s0.regs 2)
  have hkle : 2 ^ k ≤ (nOf s0).toNat :=
    powisf_le_of_mod (fun h => hne (BitVec.eq_of_toNat_eq (by simpa using h))) hmod
  have hk32 : k < 32 := powisf_k_lt hkle hN32
  rw [powisfTrailCostOf_step (by omega)] at hcu
  psf_exec [h7, h8, hcu, annX, PsRem, XI45, XI55, PsCuEq, Mulsf3.mulsf3ExactSpec,
    Divsf3.divsf3ExactSpec, powisf2ExactSpec, mulCall, divCall, powisfMask_shl, psf_mask_and_comm,
    powisfLog_mask (show k + 1 < 64 by omega)]
  all_goals vcgen_split
  all_goals vcgen_destruct
  all_goals vcgen_canon
  all_goals try simp only [Builtins.Udivmod128.cuv_eq] at *
  all_goals try vcgen_solve
  all_goals try regs_subst
  all_goals try regs_subst
  -- the results
  all_goals try (
    (try rw [show powisf2Impl (s0.regs 1) ((s0.regs 2).setWidth 32) = res s0 from rfl])
    rw [hres, powisfTrail_step (by omega)]
    (try simp only [← BitVec.not_lt] at *)
    simp only [mulI, *, ite_true, ite_false, powisfRest, not_false_eq_true, Bool.false_eq_true]
    done)
  -- the facts
  all_goals try (exact powisf_mod_succ hmod ((powisf_and_mask_iff _ (by omega)).mp ‹_›))
  all_goals try (
    have := BitVec.le_def.mp ‹powisfMask (k + 1) ≤ nOf s0›
    rwa [powisfMask_toNat (by omega)] at this)
  -- the costs
  all_goals try simp only [mulI] at hcu
  all_goals try (rw [ite_eq_left ‹nOf s0 &&& powisfMask k = 0#64›] at hcu; psf_omega)
  all_goals try (
    rw [ite_eq_right ‹¬ nOf s0 &&& powisfMask k = 0#64›, powisfRestCostOf_lt ‹_›] at hcu
    first | rw [ite_eq_left rfl] at hcu | rw [ite_eq_left trivial] at hcu
    rw [psf_oneReg] at hcu
    psf_omega)
  all_goals try (
    rw [ite_eq_right ‹¬ nOf s0 &&& powisfMask k = 0#64›,
      powisfRestCostOf_ge (BitVec.not_lt.mpr ‹powisfMask (k + 1) ≤ nOf s0›)] at hcu
    first | rw [ite_eq_left rfl] at hcu | rw [ite_eq_left trivial] at hcu
    psf_omega)

theorem psx_vc_55 : CutVC powisf2Q e₀ powisf2ExactSpec (annX e₀) (e₀ + 55) := by
  simp only [Sbpf.CutVC]
  intro s0 hpre hpc s hinv
  have hd : s0.frames.length + 1 < 64 := hpre.1.1
  have hr10 : (s0.regs 10).toNat + 4096 < 2 ^ 64 := hpre.1.2.1
  have hC := hpre.2
  simp only [Sbpf.Annot.invAt, annX, Nat.add_left_cancel_iff, Nat.reduceEqDiff, ite_true,
    ite_false, Option.elim, XI55, I55, Sbpf.cutState, Sbpf.reduceFinValLit, reduceIte] at hinv
  have h8 := hinv.1.1
  have h7 := hinv.1.2.1
  have hres := hinv.1.2.2.1
  have hkle := hinv.1.2.2.2
  have hcu := psf_cu_of hC hinv.2
  clear hinv
  generalize hk : powisfLog (s.regs 7) = k at h7 hres hkle hcu
  have hN32 := powisf2Abs_lt32 (s0.regs 2)
  have hk32 : k < 32 := powisf_k_lt hkle hN32
  rw [powisfLoopCostOf_step (by omega)] at hcu
  psf_exec [h7, h8, hcu, annX, PsRem, XI55, PsCuEq, Mulsf3.mulsf3ExactSpec,
    Divsf3.divsf3ExactSpec, powisf2ExactSpec, mulCall, divCall, powisfMask_shl, psf_mask_and_comm,
    powisfLog_mask (show k + 1 < 64 by omega)]
  all_goals vcgen_split
  all_goals vcgen_destruct
  all_goals vcgen_canon
  all_goals try simp only [Builtins.Udivmod128.cuv_eq] at *
  all_goals try vcgen_solve
  all_goals try regs_subst
  all_goals try regs_subst
  -- the results
  all_goals try (
    (try rw [show powisf2Impl (s0.regs 1) ((s0.regs 2).setWidth 32) = res s0 from rfl])
    rw [hres, powisfLoop_step (by omega)]
    (try simp only [← BitVec.not_lt] at *)
    simp only [mulI, *, ite_true, ite_false, not_false_eq_true, Bool.false_eq_true]
    done)
  -- the facts
  all_goals try (exact powisf_le_succ hkle ((powisf_and_mask_iff _ (by omega)).mp ‹_›))
  all_goals try (
    have := BitVec.le_def.mp ‹powisfMask (k + 1) ≤ nOf s0›
    rwa [powisfMask_toNat (by omega)] at this)
  -- the costs
  all_goals try simp only [mulI] at hcu
  all_goals try (rw [ite_eq_left ‹nOf s0 &&& powisfMask k = 0#64›] at hcu; psf_omega)
  all_goals try (
    rw [ite_eq_right ‹¬ nOf s0 &&& powisfMask k = 0#64›, ite_eq_left ‹nOf s0 < powisfMask (k + 1)›]
      at hcu
    first | rw [ite_eq_left rfl] at hcu | rw [ite_eq_left trivial] at hcu
    rw [psf_oneReg] at hcu
    psf_omega)
  all_goals try (
    rw [ite_eq_right ‹¬ nOf s0 &&& powisfMask k = 0#64›,
      ite_eq_right (BitVec.not_lt.mpr ‹powisfMask (k + 1) ≤ nOf s0›)] at hcu
    psf_omega)
  all_goals try (rw [ite_eq_right ‹¬ nOf s0 &&& powisfMask k = 0#64›] at hcu; psf_omega)

/-- `__powisf2` computes `powisf2Impl` and uses exactly `powisf2CostOf a b` CUs (its local
program). -/
theorem powisf2_cu_exact_local : Satisfies powisf2Q 0 powisf2ExactSpec :=
  vcgen_sound_split (by simp only [Sbpf.CutsAnnotated, annX]; decide)
    (@psfEntryVC_of_cases _ _ _ _ _ @psx_entry_neg @psx_entry_pos)
    ⟨@psx_vc_14, @psx_vc_23, @psx_vc_45, @psx_vc_55⟩

/-- `__powisf2` computes `powisf2Impl` and uses exactly `powisf2CostOf a b` CUs, in any program
that holds its code at `e`, `__mulsf3`'s at `em` and `__divsf3`'s at `ed`, its calls reaching
them. -/
theorem powisf2_cu_exact_at (p : Program) (e em ed : Nat)
    (h : Contains p e Builtins.Generated.Code.powisf2)
    (hm : Contains p em Builtins.Generated.Code.mulsf3)
    (hd : Contains p ed Builtins.Generated.Code.divsf3)
    (hcm : ∀ k ∈ powisf2MulSites, CallsTo p (e + k) em) (hcd : CallsTo p (e + 69) ed) :
    Satisfies p e powisf2ExactSpec :=
  Satisfies.reloc (x := (⟨0, Builtins.Generated.Code.powisf2.len⟩, e))
    (powisf2_link h hm hd hcm hcd) (by simp [powisf2Pieces]) (by pc_free) powisf2_cu_exact_local

end Builtins.Float.Powisf2
