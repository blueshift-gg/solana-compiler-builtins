import Builtins.Float.Divsf3.ExactAnnot

/-!
# `__divsf3`, exact cost: the obligation of the entry

The entry obligation of `annX` (`Builtins/Float/Divsf3/ExactAnnot.lean`), in a module of its
own to keep the peak memory down; `e + 29`'s is in `Builtins/Float/Divsf3/Exact29.lean`,
`e + 81`'s in `Builtins/Float/Divsf3/Exact81.lean`, the others in
`Builtins/Float/Divsf3/ExactObl.lean`, and `Builtins/Float/Divsf3/Exact.lean`
assembles them and describes the proof.
-/

namespace Builtins.Float.Divsf3

open Sbpf Builtins.Udivmod128
set_option linter.unusedSimpArgs false
set_option maxHeartbeats 1000000
set_option Elab.async false

theorem dsx_vc_entry : EntryVC Builtins.Generated.program e₀ divsf3ExactSpec (annX e₀) := by
  simp only [EntryVC, Sbpf.reduceClosedGetD]
  intro s0 hpre _
  simp only [divsf3ExactSpec] at hpre
  divsf_exec_goal [divsf3ExactSpec, annX, DsRem, DsCuEq, DsI18, DsI29, I18, I29]
  all_goals try simp only [Builtins.Udivmod128.cuv_eq] at *
  all_goals vcgen_split
  all_goals vcgen_destruct
  all_goals vcgen_canon
  all_goals try (have hcu := divsf3CostOf_def (s0.regs 1) (s0.regs 2); divsfx_cu [
    divsfTail17Cost_def, ex, sig])
  all_goals divsf_clear_cu
  all_goals have fa := fields (s0.regs 1)
  all_goals have fb := fields (s0.regs 2)
  -- a subnormal `b` on the fast path
  all_goals try (simp only [SubB, tailE, Sbpf.regsOf_1, Sbpf.regsOf_2] at *; exfalso; bv_omega)
  -- the magnitudes
  all_goals try (simp only [ex, sig, sgn]; done)
  all_goals try (bv_omega; done)
  all_goals try (simp only [ex]; bv_omega; done)
  -- the results
  all_goals (unfold divsf3Impl cold special tail17 ex sig sgn; simp only)
  all_goals (repeat' split)
  all_goals first
    | (with_reducible rfl)
    | (exfalso; simp_all; done)
    | (exfalso; bv_omega; done)
    | (simp only [← BitVec.shiftLeft_add]; done)

end Builtins.Float.Divsf3
