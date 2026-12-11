import Builtins.Float.Divsf3.ExactAnnot

/-!
# `__divsf3`, exact cost: the obligation of `e + 29`

The obligation of `e + 29` of `annX` (`Builtins/Float/Divsf3/ExactAnnot.lean`), the cold
path, in a module of its own to keep the peak memory down; `Builtins/Float/Divsf3/Exact.lean`
assembles the obligations and describes the proof. The invariant's register equations
rewrite the registers (and the CU clause's `divsfColdCost`) to the entry's fields before the
execution, so that the paths and their closers are those of the entry before the cut.
-/

namespace Builtins.Float.Divsf3

open Sbpf Builtins.Udivmod128
set_option linter.unusedSimpArgs false
set_option maxHeartbeats 1000000
set_option Elab.async false

theorem dsx_vc_29 : CutVC Builtins.Generated.program e₀ divsf3ExactSpec (annX e₀) (e₀ + 29) := by
  simp only [CutVC, Sbpf.reduceClosedGetD]
  intro s0 hpre _ s hinv
  simp only [divsf3ExactSpec] at hpre
  divsfx_inv hinv DsI29
  have hcu := divsf3_cu_of hpre hinv.2
  replace hinv := hinv.1
  simp only [I29, ex, sig, sgn] at hinv
  have h1 := hinv.1
  have h2 := hinv.2.1
  have h3 := hinv.2.2.1
  have h4 := hinv.2.2.2.1
  have h5 := hinv.2.2.2.2.1
  have hc := hinv.2.2.2.2.2
  clear hinv
  simp (config := { decide := true }) only [↓reduceIte] at h1 h2 h3 h4 h5
  simp only [h1, h2, h4, h5] at hcu
  divsf_exec_goal [divsf3ExactSpec, annX, DsRem, DsCuEq, DsI45, DsI81, I45, I81, h1, h2, h3,
    h4, h5]
  all_goals try simp only [Builtins.Udivmod128.cuv_eq] at *
  all_goals vcgen_split
  all_goals vcgen_destruct
  all_goals vcgen_canon
  all_goals try divsfx_cu [divsfColdCost_def, divsfSpecACost_def, divsfSpecBCost_def, ex, sig]
  all_goals divsf_clear_cu
  all_goals have fa := fields (s0.regs 1)
  all_goals have fb := fields (s0.regs 2)
  -- the magnitudes
  all_goals try (simp only [ex, sig]; done)
  all_goals try (bv_omega; done)
  -- the results
  all_goals (unfold divsf3Impl cold special tail17 ex sig sgn; simp only)
  all_goals (repeat' split)
  all_goals first
    | (with_reducible rfl)
    | (exfalso; simp_all; done)
    | (exfalso; bv_omega; done)
    | (simp only [← BitVec.shiftLeft_add]; done)

end Builtins.Float.Divsf3
