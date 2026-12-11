import Builtins.Float.Divsf3.Fields
import Builtins.Udivmod128

/-! # `__divsf3`, layer 1: the searches and the tail

Obligations of `Divsf3.ann` (`Builtins/Float/Divsf3/Annot.lean`), one theorem each,
assembled in `Builtins/Float/Divsf3/Layer1.lean`: `e + 18` (the division and the packing),
`e + 45` (`±∞`), `e + 101` (the rest of `a`'s search), `e + 110` (`b`'s search, or the
join), `e + 122` (the rest of `b`'s search), and `e + 136` (after the final `goto`). -/

open Sbpf Builtins.Udivmod128
set_option linter.unusedSimpArgs false

namespace Builtins.Float.Divsf3

set_option maxHeartbeats 1000000
set_option Elab.async false

theorem vc_18 : CutVC Builtins.Generated.Code.divsf3.prog e₀ divsf3ImplSpec (ann e₀) (e₀ + 18) := by
  vc_goal [divsf3ImplSpec, ann]
  vcgen_exec [divsf3ImplSpec, ann, I18, I45]
  all_goals vcgen_split
  all_goals vcgen_destruct
  all_goals vcgen_canon
  -- the variants
  all_goals try (simp only [V18]; split <;> omega)
  all_goals try (simp only [V18]; split
                 · exfalso
                   have := tiny_msb (e := s.regs 1 - s.regs 2 + 0x3f000000#64)
                     (by with_reducible assumption) (by with_reducible assumption)
                   simp_all [tailE]
                 · omega)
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

theorem vc_45 : CutVC Builtins.Generated.Code.divsf3.prog e₀ divsf3ImplSpec (ann e₀) (e₀ + 45) := by
  vc_goal [divsf3ImplSpec, ann]
  vcgen_exec [divsf3ImplSpec, ann, I45, I81]
  all_goals vcgen_split
  all_goals vcgen_destruct
  all_goals vcgen_canon
  all_goals assumption

theorem vc_101 : CutVC Builtins.Generated.Code.divsf3.prog e₀ divsf3ImplSpec (ann e₀) (e₀ + 101) := by
  vc_goal [divsf3ImplSpec, ann]
  vcgen_exec [divsf3ImplSpec, ann, I101, I110]
  all_goals vcgen_split
  all_goals vcgen_destruct
  all_goals vcgen_canon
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

theorem vc_110 : CutVC Builtins.Generated.Code.divsf3.prog e₀ divsf3ImplSpec (ann e₀) (e₀ + 110) := by
  vc_goal [divsf3ImplSpec, ann]
  vcgen_exec [divsf3ImplSpec, ann, I110, I18, I122]
  all_goals vcgen_split
  all_goals vcgen_destruct
  all_goals vcgen_canon
  all_goals have fb := fields (s0.regs 2)
  all_goals try (with_reducible assumption)
  all_goals try omega
  all_goals try (simp only [StartOk]; decide)
  all_goals try (simp only [V18]; split <;> omega)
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

theorem vc_122 : CutVC Builtins.Generated.Code.divsf3.prog e₀ divsf3ImplSpec (ann e₀) (e₀ + 122) := by
  vc_goal [divsf3ImplSpec, ann]
  vcgen_exec [divsf3ImplSpec, ann, I122, I18]
  all_goals vcgen_split
  all_goals vcgen_destruct
  all_goals vcgen_canon
  all_goals try (with_reducible assumption)
  all_goals try (simp only [V18, ite_true, *]; done)
  all_goals try (simp only [V18]; split <;> omega)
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

theorem vc_136 : CutVC Builtins.Generated.Code.divsf3.prog e₀ divsf3ImplSpec (ann e₀) (e₀ + 136) := by
  intro s0 _ _ s hinv
  simp [Annot.invAt, ann] at hinv

end Builtins.Float.Divsf3
