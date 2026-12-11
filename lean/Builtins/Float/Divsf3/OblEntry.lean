import Builtins.Float.Divsf3.Fields
import Builtins.Udivmod128

/-! # `__divsf3`, layer 1: the entry and the cold path's first cut

Obligations of `Divsf3.ann` (`Builtins/Float/Divsf3/Annot.lean`), one theorem each,
assembled in `Builtins/Float/Divsf3/Layer1.lean`: the entry (the fast path to `e + 18`, the
special operands, `e + 45`, `e + 81`) and `e + 81` (`a`'s search, or `e + 110`). Each
executes its paths (`vcgen_exec`), closes the variant inequalities (`V18`, `V81`, split on
`SubA`/`SubB`, the infeasible combinations refuted by `omega` with the operands' field facts
`fields`), and the invariants by unfolding the transcription along the path's tests. -/

open Sbpf Builtins.Udivmod128
set_option linter.unusedSimpArgs false

namespace Builtins.Float.Divsf3

set_option maxHeartbeats 1000000
set_option Elab.async false

theorem vc_entry : EntryVC Builtins.Generated.Code.divsf3.prog e₀ divsf3ImplSpec (ann e₀) := by
  vc_goal [divsf3ImplSpec, ann]
  vcgen_exec_entry [divsf3ImplSpec, ann, I18, I29]
  all_goals vcgen_split
  all_goals vcgen_destruct
  all_goals vcgen_canon
  all_goals have fa := fields (s0.regs 1)
  all_goals have fb := fields (s0.regs 2)
  -- the variants
  all_goals try (
    simp only [V18, V29]
    split
    all_goals first
      | omega
      | (exfalso; simp only [SubA, SubB] at *; bv_omega))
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

theorem vc_81 : CutVC Builtins.Generated.Code.divsf3.prog e₀ divsf3ImplSpec (ann e₀) (e₀ + 81) := by
  vc_goal [divsf3ImplSpec, ann]
  vcgen_exec [divsf3ImplSpec, ann, I81, I101, I110, I45]
  all_goals vcgen_split
  all_goals vcgen_destruct
  all_goals vcgen_canon
  all_goals have fa := fields (s0.regs 1)
  all_goals have fb := fields (s0.regs 2)
  all_goals try (with_reducible assumption)
  all_goals try (simp only [StartOk]; decide)
  -- the variants
  all_goals try (
    simp only [V81]
    split
    all_goals first
      | omega
      | (exfalso; simp only [SubA, ex, sig] at *; bv_omega))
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
