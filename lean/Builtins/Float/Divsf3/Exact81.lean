import Builtins.Float.Divsf3.ExactAnnot

/-!
# `__divsf3`, exact cost: the obligation of `e + 81`

The obligation of `e + 81` of `annX` (`Builtins/Float/Divsf3/ExactAnnot.lean`), in a module
of its own to keep the peak memory down; `Builtins/Float/Divsf3/Exact.lean` assembles the
obligations and describes the proof.
-/

namespace Builtins.Float.Divsf3

open Sbpf Builtins.Udivmod128
set_option linter.unusedSimpArgs false
set_option maxHeartbeats 1000000
set_option Elab.async false

theorem dsx_vc_81 : CutVC Builtins.Generated.program e₀ divsf3ExactSpec (annX e₀) (e₀ + 81) := by
  simp only [CutVC, Sbpf.reduceClosedGetD]
  intro s0 hpre _ s hinv
  simp only [divsf3ExactSpec] at hpre
  divsfx_inv hinv DsI81
  have hcu := divsf3_cu_of hpre hinv.2
  replace hinv := hinv.1
  divsf_exec [divsf3ExactSpec, annX, DsRem, DsCuEq, I81, I101, I110, I45, DsI101, DsI110, DsI45]
  all_goals try simp only [Builtins.Udivmod128.cuv_eq] at *
  all_goals vcgen_split
  all_goals vcgen_destruct
  all_goals vcgen_canon
  all_goals try divsfx_cu [divsfRestACost_def]
  all_goals divsf_clear_cu
  all_goals have fa := fields (s0.regs 1)
  all_goals have fb := fields (s0.regs 2)
  all_goals try (with_reducible assumption)
  all_goals try (simp only [StartOk]; decide)
  all_goals try (simp only [ExpOk, ex, sig] at *; bv_omega; done)
  all_goals try (exfalso; simp only [ex, sig] at *; bv_omega; done)
  -- the results
  all_goals (
    obtain ⟨hI, -⟩ : restA _ _ _ _ _ _ _ = divsf3Impl _ _ ∧ True :=
      ⟨by with_reducible assumption, trivial⟩
    rw [← hI]; unfold restA norm16 norm8; simp only)
  all_goals (repeat' split)
  all_goals first
    | (with_reducible rfl)
    | (exfalso; simp_all; done)
    | (exfalso; bv_omega; done)
    | (simp only [← BitVec.shiftLeft_add]; done)

end Builtins.Float.Divsf3
