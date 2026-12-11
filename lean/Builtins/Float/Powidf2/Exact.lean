import Builtins.Float.Powidf2.ExactAnnot
import Builtins.Float.Powidf2.CostBits

/-!
# `__powidf2`: the exact cost of every input (proved)

`powidf2_cu_exact_local` (in its local program `powidf2Q`; anywhere a program holds the three
codes: `powidf2_cu_exact_at`): the bytecode of `__powidf2` returns `powidf2Impl a b` in `r0`, writes no
memory, and uses exactly `powidf2CostOf a b` CUs (`Builtins/Float/Powidf2/Cost.lean`): its
own instructions and, for each call, the callee's exact cost on its operands
(`Muldf3.muldf3_cu_exact_at`, `Divdf3.divdf3_cu_exact_at`). The annotation is in
`Builtins/Float/Powidf2/ExactAnnot.lean`. The entry is split on the exponent's sign
(`Muldf3.EntryVC.of_cases`); at each loop head the mask register is `2^k`, `k` generalized
(`powidf2Log`), and the round's cost and result are unfolded once (`powidf2TrailCostOf_step`,
`powidf2LoopCostOf_step`, `powidf2Trail_step`, `powidf2Loop_step`). Each obligation executes its
paths with `pw_exec`, closes the result goals by deciding the round's tests with the path's,
and the CU goals by rewriting the CU clause with the same tests (`ite_eq_left`,
`ite_eq_right`, not `simp`, whose proofs the kernel would check by unfolding the
transcriptions) and `pw_omega`.
-/

open Sbpf Builtins.Float Ieee754.Binary64

namespace Builtins.Float.Powidf2

set_option maxHeartbeats 4000000
set_option linter.unusedSimpArgs false
set_option Elab.async false

theorem pdx_entry_pos : Muldf3.EntryVCIf powidf2Q e₀ powidf2ExactSpec (annX e₀)
    (fun s0 => ¬ negB s0) := by
  simp only [Muldf3.EntryVCIf]
  intro s0 hpre hpc hs
  unfold negB at hs
  have hd : s0.frames.length + 1 < 64 := hpre.1.1
  have hr10 : (s0.regs 10).toNat + 4096 < 2 ^ 64 := hpre.1.2.1
  have hC := hpre.2
  pw_exec [powidf2_slt, hs, powidf2_shr_pos _ hs, powidf2_and_one_pos (s0.regs 2),
    powidf2_nat_pos _ hs, annX, PRem, XI17, XI27, PCuEq, powidf2ExactSpec, mulCall, divCall,
    powidf2Log_two, powidf2Mask_one]
  all_goals vcgen_split
  all_goals vcgen_destruct
  all_goals vcgen_canon
  all_goals try simp only [Builtins.Udivmod128.cuv_eq] at *
  all_goals try vcgen_solve
  -- the results
  all_goals try (
    simp only [res, powidf2Impl_reg, hs, ite_false]
    first
    | (rw [ite_eq_left ‹powidf2Abs (s0.regs 2) = 0#64›]; rfl)
    | (simp only [‹¬ powidf2Abs (s0.regs 2) = 0#64›, ite_false]
       rw [powidf2Start_odd ‹_›, powidf2Rest_lt (by rw [powidf2Mask_one]; with_reducible assumption)])
    | (simp only [‹¬ powidf2Abs (s0.regs 2) = 0#64›, ite_false]
       rw [powidf2Start_odd ‹_›,
         powidf2Rest_ge (by rw [powidf2Mask_one]; exact BitVec.not_lt.mpr ‹_›)])
    | (simp only [‹¬ powidf2Abs (s0.regs 2) = 0#64›, ite_false]
       rw [powidf2Start_even ‹_›]))
  all_goals try (exact (powidf2_and_one_iff _).mp ‹_›)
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
    have h2 : powidf2Abs (s0.regs 2) < powidf2Mask 1 := by
      rw [powidf2Mask_one]; with_reducible assumption
    have e := powidf2CostOf_pos_odd (s0.regs 1) (s0.regs 2) hs (by with_reducible assumption) h1
    rw [powidf2RestCostOf_lt h2, ite_eq_right Bool.false_ne_true] at e
    pw_omega)
  all_goals try (
    have h1 : ¬ powidf2Abs (s0.regs 2) &&& 1#64 = 0#64 := by with_reducible assumption
    have h2 : ¬ powidf2Abs (s0.regs 2) < powidf2Mask 1 := by
      rw [powidf2Mask_one]; exact BitVec.not_lt.mpr ‹_›
    have e := powidf2CostOf_pos_odd (s0.regs 1) (s0.regs 2) hs (by with_reducible assumption) h1
    rw [powidf2RestCostOf_ge h2] at e
    pw_omega)

theorem pdx_entry_neg : Muldf3.EntryVCIf powidf2Q e₀ powidf2ExactSpec (annX e₀)
    negB := by
  simp only [Muldf3.EntryVCIf]
  intro s0 hpre hpc hs
  unfold negB at hs
  have hd : s0.frames.length + 1 < 64 := hpre.1.1
  have hr10 : (s0.regs 10).toNat + 4096 < 2 ^ 64 := hpre.1.2.1
  have hC := hpre.2
  have hz := powidf2Abs_ne_zero_of_neg _ hs
  pw_exec [powidf2_slt, hs, powidf2_shr_neg _ hs, powidf2_and_one_neg, powidf2_nat_neg _ hs,
    annX, PRem, XI49, XI59, PCuEq, powidf2ExactSpec, mulCall, divCall, Divdf3.divdf3ExactSpec,
    powidf2Log_two, powidf2Mask_one]
  all_goals vcgen_split
  all_goals vcgen_destruct
  all_goals vcgen_canon
  all_goals try simp only [Builtins.Udivmod128.cuv_eq] at *
  all_goals try vcgen_solve
  all_goals try (exfalso; exact hz ‹_›)
  -- the results
  all_goals try (rw [‹(_ : State).regs 0 = Divdf3.divdf3Impl _ _›])
  all_goals try (
    simp only [res, powidf2Impl_reg, hs, ite_true]
    first
    | (rw [powidf2Start_odd ‹_›, powidf2Rest_lt (by rw [powidf2Mask_one]; with_reducible assumption)]
       rfl)
    | (rw [powidf2Start_odd ‹_›,
         powidf2Rest_ge (by rw [powidf2Mask_one]; exact BitVec.not_lt.mpr ‹_›)])
    | (rw [powidf2Start_even ‹_›]))
  all_goals try (exact (powidf2_and_one_iff _).mp ‹_›)
  -- the costs
  all_goals try (
    have e := powidf2CostOf_neg_even (s0.regs 1) (s0.regs 2) hs (by with_reducible assumption)
    pw_omega)
  all_goals try (
    have h1 : ¬ powidf2Abs (s0.regs 2) &&& 1#64 = 0#64 := by with_reducible assumption
    have h2 : powidf2Abs (s0.regs 2) < powidf2Mask 1 := by
      rw [powidf2Mask_one]; with_reducible assumption
    have e := powidf2CostOf_neg_odd (s0.regs 1) (s0.regs 2) hs h1
    rw [powidf2RestCostOf_lt h2, ite_eq_left rfl, powidf2_oneBits] at e
    pw_omega)
  all_goals try (
    have h1 : ¬ powidf2Abs (s0.regs 2) &&& 1#64 = 0#64 := by with_reducible assumption
    have h2 : ¬ powidf2Abs (s0.regs 2) < powidf2Mask 1 := by
      rw [powidf2Mask_one]; exact BitVec.not_lt.mpr ‹_›
    have e := powidf2CostOf_neg_odd (s0.regs 1) (s0.regs 2) hs h1
    rw [powidf2RestCostOf_ge h2] at e
    pw_omega)

theorem pdx_vc_17 : CutVC powidf2Q e₀ powidf2ExactSpec (annX e₀) (e₀ + 17) := by
  simp only [Sbpf.CutVC]
  intro s0 hpre hpc s hinv
  have hd : s0.frames.length + 1 < 64 := hpre.1.1
  have hr10 : (s0.regs 10).toNat + 4096 < 2 ^ 64 := hpre.1.2.1
  have hC := hpre.2
  simp only [Sbpf.Annot.invAt, annX, Nat.add_left_cancel_iff, Nat.reduceEqDiff, ite_true,
    ite_false, Option.elim, XI17, I17, Sbpf.cutState, Sbpf.reduceFinValLit, reduceIte] at hinv
  have h8 := hinv.1.1
  have h9 := hinv.1.2.1
  have hres := hinv.1.2.2.1
  have hne := hinv.1.2.2.2.1
  have hmod := hinv.1.2.2.2.2
  have hcu := pcu_of hC hinv.2
  clear hinv
  generalize hk : powidf2Log (s.regs 9) = k at h9 hres hmod hcu
  have hN32 := powidf2Abs_lt32 (s0.regs 2)
  have hkle : 2 ^ k ≤ (nOf s0).toNat :=
    powidf2_le_of_mod (fun h => hne (BitVec.eq_of_toNat_eq (by simpa using h))) hmod
  have hk32 : k < 32 := powidf2_k_lt hkle hN32
  rw [powidf2TrailCostOf_step (by omega)] at hcu
  pw_exec [h8, h9, hcu, annX, PRem, XI17, XI27, PCuEq, Muldf3.muldf3ExactSpec,
    powidf2ExactSpec, mulCall, powidf2Mask_shl, powidf2_mask_and_comm,
    powidf2Log_mask (show k + 1 < 64 by omega)]
  all_goals vcgen_split
  all_goals vcgen_destruct
  all_goals vcgen_canon
  all_goals try simp only [Builtins.Udivmod128.cuv_eq] at *
  all_goals try vcgen_solve
  all_goals try regs_subst
  all_goals try regs_subst
  -- the results
  all_goals try (
    (try rw [show powidf2Impl (s0.regs 1) ((s0.regs 2).setWidth 32) = res s0 from rfl])
    rw [hres, powidf2Trail_step (by omega)]
    (try simp only [← BitVec.not_lt] at *)
    simp only [mulI, *, ite_true, ite_false, powidf2Rest, not_false_eq_true,
      Bool.false_eq_true]
    done)
  -- the facts
  all_goals try (exact powidf2_mod_succ hmod ((powidf2_and_mask_iff _ (by omega)).mp ‹_›))
  all_goals try (
    have := BitVec.le_def.mp ‹powidf2Mask (k + 1) ≤ nOf s0›
    rwa [powidf2Mask_toNat (by omega)] at this)
  -- the costs
  all_goals try simp only [mulI] at hcu
  all_goals try (rw [ite_eq_left ‹nOf s0 &&& powidf2Mask k = 0#64›] at hcu; pw_omega)
  all_goals try (
    rw [ite_eq_right ‹¬ nOf s0 &&& powidf2Mask k = 0#64›, powidf2RestCostOf_lt ‹_›,
      ite_eq_right Bool.false_ne_true] at hcu
    pw_omega)
  all_goals try (
    rw [ite_eq_right ‹¬ nOf s0 &&& powidf2Mask k = 0#64›,
      powidf2RestCostOf_ge (BitVec.not_lt.mpr ‹powidf2Mask (k + 1) ≤ nOf s0›)] at hcu
    pw_omega)

theorem pdx_vc_27 : CutVC powidf2Q e₀ powidf2ExactSpec (annX e₀) (e₀ + 27) := by
  simp only [Sbpf.CutVC]
  intro s0 hpre hpc s hinv
  have hd : s0.frames.length + 1 < 64 := hpre.1.1
  have hr10 : (s0.regs 10).toNat + 4096 < 2 ^ 64 := hpre.1.2.1
  have hC := hpre.2
  simp only [Sbpf.Annot.invAt, annX, Nat.add_left_cancel_iff, Nat.reduceEqDiff, ite_true,
    ite_false, Option.elim, XI27, I27, Sbpf.cutState, Sbpf.reduceFinValLit, reduceIte] at hinv
  have h8 := hinv.1.1
  have h9 := hinv.1.2.1
  have hres := hinv.1.2.2.1
  have hkle := hinv.1.2.2.2
  have hcu := pcu_of hC hinv.2
  clear hinv
  generalize hk : powidf2Log (s.regs 9) = k at h9 hres hkle hcu
  have hN32 := powidf2Abs_lt32 (s0.regs 2)
  have hk32 : k < 32 := powidf2_k_lt hkle hN32
  rw [powidf2LoopCostOf_step (by omega)] at hcu
  pw_exec [h8, h9, hcu, annX, PRem, XI27, PCuEq, Muldf3.muldf3ExactSpec,
    powidf2ExactSpec, mulCall, powidf2Mask_shl, powidf2_mask_and_comm,
    powidf2Log_mask (show k + 1 < 64 by omega)]
  all_goals vcgen_split
  all_goals vcgen_destruct
  all_goals vcgen_canon
  all_goals try simp only [Builtins.Udivmod128.cuv_eq] at *
  all_goals try vcgen_solve
  all_goals try regs_subst
  all_goals try regs_subst
  -- the results
  all_goals try (
    (try rw [show powidf2Impl (s0.regs 1) ((s0.regs 2).setWidth 32) = res s0 from rfl])
    rw [hres, powidf2Loop_step (by omega)]
    (try simp only [← BitVec.not_lt] at *)
    simp only [mulI, *, ite_true, ite_false, not_false_eq_true, Bool.false_eq_true]
    done)
  -- the facts
  all_goals try (exact powidf2_le_succ hkle ((powidf2_and_mask_iff _ (by omega)).mp ‹_›))
  all_goals try (
    have := BitVec.le_def.mp ‹powidf2Mask (k + 1) ≤ nOf s0›
    rwa [powidf2Mask_toNat (by omega)] at this)
  -- the costs
  all_goals try simp only [mulI] at hcu
  all_goals try (rw [ite_eq_left ‹nOf s0 &&& powidf2Mask k = 0#64›] at hcu; pw_omega)
  all_goals try (
    rw [ite_eq_right ‹¬ nOf s0 &&& powidf2Mask k = 0#64›,
      ite_eq_left ‹nOf s0 < powidf2Mask (k + 1)›, ite_eq_right Bool.false_ne_true] at hcu
    pw_omega)
  all_goals try (
    rw [ite_eq_right ‹¬ nOf s0 &&& powidf2Mask k = 0#64›,
      ite_eq_right (BitVec.not_lt.mpr ‹powidf2Mask (k + 1) ≤ nOf s0›),
      ite_eq_right Bool.false_ne_true] at hcu
    pw_omega)
  all_goals try (
    rw [ite_eq_right ‹¬ nOf s0 &&& powidf2Mask k = 0#64›] at hcu
    by_cases hl : nOf s0 < powidf2Mask (k + 1)
    · rw [ite_eq_left hl, ite_eq_right Bool.false_ne_true] at hcu; pw_omega
    · rw [ite_eq_right hl, ite_eq_right Bool.false_ne_true] at hcu; pw_omega)

theorem pdx_vc_49 : CutVC powidf2Q e₀ powidf2ExactSpec (annX e₀) (e₀ + 49) := by
  simp only [Sbpf.CutVC]
  intro s0 hpre hpc s hinv
  have hd : s0.frames.length + 1 < 64 := hpre.1.1
  have hr10 : (s0.regs 10).toNat + 4096 < 2 ^ 64 := hpre.1.2.1
  have hC := hpre.2
  simp only [Sbpf.Annot.invAt, annX, Nat.add_left_cancel_iff, Nat.reduceEqDiff, ite_true,
    ite_false, Option.elim, XI49, I49, Sbpf.cutState, Sbpf.reduceFinValLit, reduceIte] at hinv
  have h8 := hinv.1.1
  have h7 := hinv.1.2.1
  have hres := hinv.1.2.2.1
  have hne := hinv.1.2.2.2.1
  have hmod := hinv.1.2.2.2.2
  have hcu := pcu_of hC hinv.2
  clear hinv
  generalize hk : powidf2Log (s.regs 7) = k at h7 hres hmod hcu
  have hN32 := powidf2Abs_lt32 (s0.regs 2)
  have hkle : 2 ^ k ≤ (nOf s0).toNat :=
    powidf2_le_of_mod (fun h => hne (BitVec.eq_of_toNat_eq (by simpa using h))) hmod
  have hk32 : k < 32 := powidf2_k_lt hkle hN32
  rw [powidf2TrailCostOf_step (by omega)] at hcu
  pw_exec [h7, h8, hcu, annX, PRem, XI49, XI59, PCuEq, Muldf3.muldf3ExactSpec,
    Divdf3.divdf3ExactSpec, powidf2ExactSpec, mulCall, divCall, powidf2Mask_shl,
    powidf2_mask_and_comm, powidf2Log_mask (show k + 1 < 64 by omega)]
  all_goals vcgen_split
  all_goals vcgen_destruct
  all_goals vcgen_canon
  all_goals try simp only [Builtins.Udivmod128.cuv_eq] at *
  all_goals try vcgen_solve
  all_goals try regs_subst
  all_goals try regs_subst
  -- the results
  all_goals try (
    (try rw [show powidf2Impl (s0.regs 1) ((s0.regs 2).setWidth 32) = res s0 from rfl])
    rw [hres, powidf2Trail_step (by omega)]
    (try simp only [← BitVec.not_lt] at *)
    simp only [mulI, *, ite_true, ite_false, powidf2Rest, not_false_eq_true, Bool.false_eq_true,
      powidf2_oneBits]
    done)
  -- the facts
  all_goals try (exact powidf2_mod_succ hmod ((powidf2_and_mask_iff _ (by omega)).mp ‹_›))
  all_goals try (
    have := BitVec.le_def.mp ‹powidf2Mask (k + 1) ≤ nOf s0›
    rwa [powidf2Mask_toNat (by omega)] at this)
  -- the costs
  all_goals try simp only [mulI] at hcu
  all_goals try (rw [ite_eq_left ‹nOf s0 &&& powidf2Mask k = 0#64›] at hcu; pw_omega)
  all_goals try (
    rw [ite_eq_right ‹¬ nOf s0 &&& powidf2Mask k = 0#64›, powidf2RestCostOf_lt ‹_›] at hcu
    first | rw [ite_eq_left rfl] at hcu | rw [ite_eq_left trivial] at hcu
    rw [powidf2_oneBits] at hcu
    pw_omega)
  all_goals try (
    rw [ite_eq_right ‹¬ nOf s0 &&& powidf2Mask k = 0#64›,
      powidf2RestCostOf_ge (BitVec.not_lt.mpr ‹powidf2Mask (k + 1) ≤ nOf s0›)] at hcu
    pw_omega)

theorem pdx_vc_59 : CutVC powidf2Q e₀ powidf2ExactSpec (annX e₀) (e₀ + 59) := by
  simp only [Sbpf.CutVC]
  intro s0 hpre hpc s hinv
  have hd : s0.frames.length + 1 < 64 := hpre.1.1
  have hr10 : (s0.regs 10).toNat + 4096 < 2 ^ 64 := hpre.1.2.1
  have hC := hpre.2
  simp only [Sbpf.Annot.invAt, annX, Nat.add_left_cancel_iff, Nat.reduceEqDiff, ite_true,
    ite_false, Option.elim, XI59, I59, Sbpf.cutState, Sbpf.reduceFinValLit, reduceIte] at hinv
  have h8 := hinv.1.1
  have h7 := hinv.1.2.1
  have hres := hinv.1.2.2.1
  have hkle := hinv.1.2.2.2
  have hcu := pcu_of hC hinv.2
  clear hinv
  generalize hk : powidf2Log (s.regs 7) = k at h7 hres hkle hcu
  have hN32 := powidf2Abs_lt32 (s0.regs 2)
  have hk32 : k < 32 := powidf2_k_lt hkle hN32
  rw [powidf2LoopCostOf_step (by omega)] at hcu
  pw_exec [h7, h8, hcu, annX, PRem, XI59, PCuEq, Muldf3.muldf3ExactSpec,
    Divdf3.divdf3ExactSpec, powidf2ExactSpec, mulCall, divCall, powidf2Mask_shl,
    powidf2_mask_and_comm, powidf2Log_mask (show k + 1 < 64 by omega)]
  all_goals vcgen_split
  all_goals vcgen_destruct
  all_goals vcgen_canon
  all_goals try simp only [Builtins.Udivmod128.cuv_eq] at *
  all_goals try vcgen_solve
  all_goals try regs_subst
  all_goals try regs_subst
  -- the results
  all_goals try (
    (try rw [show powidf2Impl (s0.regs 1) ((s0.regs 2).setWidth 32) = res s0 from rfl])
    rw [hres, powidf2Loop_step (by omega)]
    (try simp only [← BitVec.not_lt] at *)
    simp only [mulI, *, ite_true, ite_false, not_false_eq_true, Bool.false_eq_true,
      powidf2_oneBits]
    done)
  -- the facts
  all_goals try (exact powidf2_le_succ hkle ((powidf2_and_mask_iff _ (by omega)).mp ‹_›))
  all_goals try (
    have := BitVec.le_def.mp ‹powidf2Mask (k + 1) ≤ nOf s0›
    rwa [powidf2Mask_toNat (by omega)] at this)
  -- the costs
  all_goals try simp only [mulI] at hcu
  all_goals try (rw [ite_eq_left ‹nOf s0 &&& powidf2Mask k = 0#64›] at hcu; pw_omega)
  all_goals try (
    rw [ite_eq_right ‹¬ nOf s0 &&& powidf2Mask k = 0#64›,
      ite_eq_left ‹nOf s0 < powidf2Mask (k + 1)›] at hcu
    first | rw [ite_eq_left rfl] at hcu | rw [ite_eq_left trivial] at hcu
    rw [powidf2_oneBits] at hcu
    pw_omega)
  all_goals try (
    rw [ite_eq_right ‹¬ nOf s0 &&& powidf2Mask k = 0#64›,
      ite_eq_right (BitVec.not_lt.mpr ‹powidf2Mask (k + 1) ≤ nOf s0›)] at hcu
    first | rw [ite_eq_left rfl] at hcu | rw [ite_eq_left trivial] at hcu
    pw_omega)
  all_goals try (
    rw [ite_eq_right ‹¬ nOf s0 &&& powidf2Mask k = 0#64›] at hcu
    by_cases hl : nOf s0 < powidf2Mask (k + 1)
    · rw [ite_eq_left hl] at hcu
      first | rw [ite_eq_left rfl] at hcu | rw [ite_eq_left trivial] at hcu
      pw_omega
    · rw [ite_eq_right hl] at hcu
      first | rw [ite_eq_left rfl] at hcu | rw [ite_eq_left trivial] at hcu
      pw_omega)

/-- `__powidf2` computes `powidf2Impl` and uses exactly `powidf2CostOf a b` CUs (its local
program). -/
theorem powidf2_cu_exact_local : Satisfies powidf2Q 0 powidf2ExactSpec :=
  vcgen_sound_split (by simp only [Sbpf.CutsAnnotated, annX]; decide)
    (@Muldf3.EntryVC.of_cases _ _ _ _ _ @pdx_entry_neg @pdx_entry_pos)
    ⟨@pdx_vc_17, @pdx_vc_27, @pdx_vc_49, @pdx_vc_59⟩

/-- `__powidf2` computes `powidf2Impl` and uses exactly `powidf2CostOf a b` CUs, in any
program that holds its code at `e`, `__muldf3`'s at `em` and `__divdf3`'s at `ed`, each call
reaching its callee. -/
theorem powidf2_cu_exact_at (p : Program) (e em ed : Nat)
    (h : Contains p e Builtins.Generated.Code.powidf2)
    (hm : Contains p em Builtins.Generated.Code.muldf3)
    (hd : Contains p ed Builtins.Generated.Code.divdf3)
    (hcm : ∀ k ∈ powidf2MulSites, CallsTo p (e + k) em) (hcd : CallsTo p (e + 76) ed) :
    Satisfies p e powidf2ExactSpec :=
  Satisfies.reloc (x := (⟨0, 80⟩, e))
    (powidf2_link h hm hd hcm hcd) (by simp [powidf2Pieces]) (by pc_free) powidf2_cu_exact_local

end Builtins.Float.Powidf2
