import Builtins.Float.Divsf3.ExactAnnot

/-!
# `__divsf3`, exact cost: the obligations from `e + 18`, `e + 45`, the searches

Obligations of `annX` (`Builtins/Float/Divsf3/ExactAnnot.lean`), one theorem each: `e + 18`,
`e + 45`, `e + 101`, `e + 110`, `e + 122` and `e + 136`; the entry's and `e + 81`'s are in
`Builtins/Float/Divsf3/{ExactEntry,Exact81}.lean`, and `Builtins/Float/Divsf3/Exact.lean` assembles
them and describes the proof.
-/

namespace Builtins.Float.Divsf3

open Sbpf Builtins.Udivmod128
set_option linter.unusedSimpArgs false
set_option maxHeartbeats 1000000
set_option Elab.async false

theorem dsx_vc_18 : CutVC Builtins.Generated.program e₀ divsf3ExactSpec (annX e₀) (e₀ + 18) := by
  simp only [CutVC, Sbpf.reduceClosedGetD]
  intro s0 hpre _ s hinv
  simp only [divsf3ExactSpec] at hpre
  divsfx_inv hinv DsI18
  have hcu := divsf3_cu_of hpre hinv.2
  replace hinv := hinv.1
  divsf_exec [divsf3ExactSpec, annX, DsRem, DsCuEq, I18, I45, DsI45]
  all_goals try simp only [Builtins.Udivmod128.cuv_eq] at *
  all_goals vcgen_split
  all_goals vcgen_destruct
  all_goals vcgen_canon
  all_goals try divsfx_cu [divsfTail18Cost_def]
  all_goals divsf_clear_cu
  -- the results
  all_goals try (exfalso; simp_all; done)
  all_goals (
    obtain ⟨hI, -⟩ : tail18 _ _ _ _ _ = divsf3Impl _ _ ∧ True :=
      ⟨by with_reducible assumption, trivial⟩
    rw [← hI]; unfold tail18 tailSub; simp only)
  all_goals (repeat' split)
  all_goals first
    | (with_reducible rfl)
    | (exfalso; simp_all; done)
    | (exfalso; bv_omega; done)
    | (simp [Sbpf.toNat_sub', -BitVec.toNat_sub]; done)

theorem dsx_vc_45 : CutVC Builtins.Generated.program e₀ divsf3ExactSpec (annX e₀) (e₀ + 45) := by
  simp only [CutVC, Sbpf.reduceClosedGetD]
  intro s0 hpre _ s hinv
  simp only [divsf3ExactSpec] at hpre
  divsfx_inv hinv DsI45
  have hcu := divsf3_cu_of hpre hinv.2
  replace hinv := hinv.1
  divsf_exec [divsf3ExactSpec, annX, DsRem, DsCuEq, I45, I81, DsI81]
  all_goals try simp only [Builtins.Udivmod128.cuv_eq] at *
  all_goals vcgen_split
  all_goals vcgen_destruct
  all_goals vcgen_canon
  all_goals try divsfx_cu []
  all_goals divsf_clear_cu
  all_goals assumption

theorem dsx_vc_101 : CutVC Builtins.Generated.program e₀ divsf3ExactSpec (annX e₀) (e₀ + 101) := by
  simp only [CutVC, Sbpf.reduceClosedGetD]
  intro s0 hpre _ s hinv
  simp only [divsf3ExactSpec] at hpre
  divsfx_inv hinv DsI101
  have hcu := divsf3_cu_of hpre hinv.2
  replace hinv := hinv.1
  divsf_exec [divsf3ExactSpec, annX, DsRem, DsCuEq, I101, I110, DsI110]
  all_goals try simp only [Builtins.Udivmod128.cuv_eq] at *
  all_goals vcgen_split
  all_goals vcgen_destruct
  all_goals vcgen_canon
  all_goals try divsfx_cu [divsfA101Cost_def, divsfNorm4Cost_def, norm4, norm2, norm1]
  all_goals divsf_clear_cu
  all_goals try (with_reducible assumption)
  all_goals try omega
  all_goals try (simp only [ExpOk, StartOk] at *; bv_omega; done)
  -- the results
  all_goals (
    obtain ⟨hI, -⟩ : restB _ _ _ _ _ _ = divsf3Impl _ _ ∧ True :=
      ⟨by with_reducible assumption, trivial⟩
    rw [← hI]; unfold norm4 norm2 norm1; try simp only)
  all_goals (repeat' split)
  all_goals first
    | (with_reducible rfl)
    | (exfalso; simp_all; done)
    | (exfalso; bv_omega; done)
    | (simp only [← BitVec.shiftLeft_add]; done)

theorem dsx_vc_110 : CutVC Builtins.Generated.program e₀ divsf3ExactSpec (annX e₀) (e₀ + 110) := by
  simp only [CutVC, Sbpf.reduceClosedGetD]
  intro s0 hpre _ s hinv
  simp only [divsf3ExactSpec] at hpre
  divsfx_inv hinv DsI110
  have hcu := divsf3_cu_of hpre hinv.2
  replace hinv := hinv.1
  divsf_exec [divsf3ExactSpec, annX, DsRem, DsCuEq, I110, I18, I122, DsI18, DsI122]
  all_goals try simp only [Builtins.Udivmod128.cuv_eq] at *
  all_goals vcgen_split
  all_goals vcgen_destruct
  all_goals vcgen_canon
  all_goals try divsfx_cu [divsfRestBCost_def, divsfTail17Cost_def]
  all_goals divsf_clear_cu
  all_goals have fb := fields (s0.regs 2)
  all_goals try (with_reducible assumption)
  all_goals try omega
  all_goals try (simp only [StartOk]; decide)
  all_goals try (simp only [SubB, ex, sig] at *; exfalso; bv_omega; done)
  all_goals try (simp only [SubB, ex, sig] at *; bv_omega; done)
  all_goals try (bv_omega; done)
  -- the results
  all_goals (
    obtain ⟨hI, -⟩ : restB _ _ _ _ _ _ = divsf3Impl _ _ ∧ True :=
      ⟨by with_reducible assumption, trivial⟩
    rw [← hI]; unfold restB norm16 norm8 tail17; simp only)
  all_goals (repeat' split)
  all_goals first
    | (with_reducible rfl)
    | (exfalso; simp_all; done)
    | (exfalso; bv_omega; done)
    | (simp only [← BitVec.shiftLeft_add]; done)

theorem dsx_vc_122 : CutVC Builtins.Generated.program e₀ divsf3ExactSpec (annX e₀) (e₀ + 122) := by
  simp only [CutVC, Sbpf.reduceClosedGetD]
  intro s0 hpre _ s hinv
  simp only [divsf3ExactSpec] at hpre
  divsfx_inv hinv DsI122
  have hcu := divsf3_cu_of hpre hinv.2
  replace hinv := hinv.1
  divsf_exec [divsf3ExactSpec, annX, DsRem, DsCuEq, I122, I18, DsI18]
  all_goals try simp only [Builtins.Udivmod128.cuv_eq] at *
  all_goals vcgen_split
  all_goals vcgen_destruct
  all_goals vcgen_canon
  all_goals try divsfx_cu [divsfB122Cost_def, divsfB2Cost_def, divsfB1Cost_def,
    divsfTail17Cost_def]
  all_goals divsf_clear_cu
  all_goals try (with_reducible assumption)
  all_goals try (simp only [ite_true, *]; done)
  all_goals try (bv_omega; done)
  all_goals try (rw [msb_false_iff]; unfold tailE
                 simp only [ExpOk, StartOk, Sbpf.regsOf_1, Sbpf.regsOf_2] at *
                 try simp only [Fin.isValue, Fin.val_one, Fin.val_two, Nat.reduceEqDiff, ite_false,
                   show ((1 : Fin 11) : Nat) = 1 from rfl, show ((2 : Fin 11) : Nat) = 2 from rfl]
                 bv_omega)
  -- the results
  all_goals (
    obtain ⟨hI, -⟩ : tail17 _ _ _ _ _ = divsf3Impl _ _ ∧ True :=
      ⟨by with_reducible assumption, trivial⟩
    rw [← hI]; unfold norm4 norm2 norm1 tail17; try simp only)
  all_goals (repeat' split)
  all_goals first
    | (with_reducible rfl)
    | (exfalso; simp_all; done)
    | (exfalso; bv_omega; done)
    | (simp only [← BitVec.shiftLeft_add]; done)

theorem dsx_vc_136 : CutVC Builtins.Generated.program e₀ divsf3ExactSpec (annX e₀) (e₀ + 136) := by
  intro s0 _ _ s hinv
  simp [Annot.invAt, annX] at hinv

end Builtins.Float.Divsf3
