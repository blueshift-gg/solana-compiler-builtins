import Builtins.Float.Divdf3.ExactAnnot

/-!
# `__divdf3`: the exact cost of every input (proved)

`divdf3_cu_exact_local` (anywhere a program holds the code: `divdf3_cu_exact_at`): the
bytecode of `__divdf3` returns `divdf3Impl a b` in `r0`, writes no
memory, and uses exactly `divdf3CostOf a b` CUs (`Builtins/Float/Divdf3/Cost.lean`), from
an entry with at least that many. The annotation is `divdf3_impl`'s, each invariant with its
CU clause (`Builtins/Float/Divdf3/ExactAnnot.lean`); each obligation below is the one of
`Builtins/Float/Divdf3/{Entry,Round}.lean` with the CU goals closed by `xcu`: the
variants are the stages' costs still to come, so a path's cost is the stage it ran,
evaluated on the path's tests.
-/

open Sbpf Builtins.Udivmod128
set_option linter.unusedSimpArgs false

namespace Builtins.Float.Divdf3

-- One proof at a time (no parallel elaboration), to bound the memory.
set_option maxHeartbeats 2000000
set_option Elab.async false

theorem xvc_entry : EntryVC Builtins.Generated.Code.divdf3.prog e₀ divdf3ExactSpec (annX e₀) := by
  vc_goal [divdf3ExactSpec, annX]
  vcgen_exec_entry [divdf3ExactSpec, annX, X50, I50, Keep, CuEq]
  all_goals vsplit
  all_goals vcgen_destruct
  all_goals vcgen_canon
  all_goals try (not_cost; dsolve)
  all_goals try (
    revert_cost_facts
    simp only [divdf3CostOf_eq s0 s0, XR50, divdf3SpecialCost, specialCase, infRep, absMask]
    try simp only [*, ite_true, ite_false, ↓reduceIte, reduceCtorEq]
    cases_cost_ifs_inner
    all_goals (intros; omega))
  all_goals simp_all [divdf3Impl, specialCase, sign, infRep, signBit, absMask, quietBit, qnanRep,
    ← BitVec.not_le]

theorem xvc_50 : CutVC Builtins.Generated.Code.divdf3.prog e₀ divdf3ExactSpec (annX e₀) (e₀ + 50) := by
  vc_goal [divdf3ExactSpec, annX]
  vcgen_exec [divdf3ExactSpec, annX, X50, X105, X113, I50, I105, I113, Keep, CuEq]
  all_goals vsplit
  all_goals vcgen_destruct
  all_goals vcgen_canon
  all_goals try dsolve
  all_goals regs_subst_rev
  all_goals try dsolve
  all_goals try xcu
  norm_close (s0.regs 1)

theorem xvc_105 : CutVC Builtins.Generated.Code.divdf3.prog e₀ divdf3ExactSpec (annX e₀) (e₀ + 105) := by
  vc_goal [divdf3ExactSpec, annX]
  vcgen_exec [divdf3ExactSpec, annX, X105, X113, I105, I113, Keep, CuEq]
  all_goals vsplit
  all_goals vcgen_destruct
  all_goals vcgen_canon
  all_goals try dsolve
  all_goals regs_subst_rev
  all_goals try dsolve
  all_goals try xcu
  sub_close (s0.regs 1)

theorem xvc_113 : CutVC Builtins.Generated.Code.divdf3.prog e₀ divdf3ExactSpec (annX e₀) (e₀ + 113) := by
  vc_goal [divdf3ExactSpec, annX]
  vcgen_exec [divdf3ExactSpec, annX, X113, X160, X168, I113, I160, I168, Keep, CuEq]
  all_goals vsplit
  all_goals vcgen_destruct
  all_goals vcgen_canon
  all_goals try dsolve
  all_goals try xcu_sa
  all_goals regs_subst_rev
  all_goals try dsolve
  norm_close (s0.regs 2)

theorem xvc_160 : CutVC Builtins.Generated.Code.divdf3.prog e₀ divdf3ExactSpec (annX e₀) (e₀ + 160) := by
  vc_goal [divdf3ExactSpec, annX]
  vcgen_exec [divdf3ExactSpec, annX, X160, X168, I160, I168, Keep, CuEq]
  all_goals vsplit
  all_goals vcgen_destruct
  all_goals vcgen_canon
  all_goals try dsolve
  all_goals regs_subst_rev
  all_goals try dsolve
  all_goals try xcu
  sub_close (s0.regs 2)

theorem xvc_168 : CutVC Builtins.Generated.Code.divdf3.prog e₀ divdf3ExactSpec (annX e₀) (e₀ + 168) := by
  dx_run [divdf3ExactSpec, annX, X168, X203, I168, I203, Keep, CuEq]
  all_goals (
    first
      | (have h : normSig (s0.regs 1) ||| 4503599627370496#64 <
            normSig (s0.regs 2) ||| 4503599627370496#64 := by with_reducible assumption
         try simp only [nOf, dOf, numer_of_lt h, expo_of_lt h, q1, q2, r1, remainder0, remainderCarry,
           denom, withImplicit, divisor32, implicitBit, BitVec.reduceShiftLeftShiftLeft, XR168, XR203,
           divdf3DivCost] at *)
      | (have h : normSig (s0.regs 2) ||| 4503599627370496#64 ≤
            normSig (s0.regs 1) ||| 4503599627370496#64 := by with_reducible assumption
         try simp only [nOf, dOf, numer_of_le h, expo_of_le h, q1, q2, r1, remainder0, remainderCarry,
           denom, withImplicit, divisor32, implicitBit, BitVec.reduceShiftLeftShiftLeft, XR168, XR203,
           divdf3DivCost] at *))
  all_goals try rfl
  all_goals try (first | (with_reducible contradiction) | (exfalso; bv_contra))
  all_goals try (split <;> first | rfl | (with_reducible contradiction) | (exfalso; bv_contra))
  all_goals (cases_cost_ifs; intros; omega)

theorem xvc_203 : CutVC Builtins.Generated.Code.divdf3.prog e₀ divdf3ExactSpec (annX e₀) (e₀ + 203) := by
  dx_run [divdf3ExactSpec, annX, X203, X212, I203, I212, Keep, CuEq]
  all_goals (
    first
      | (have hp : (0#64).slt (expo (s0.regs 1) (s0.regs 2)) = true := by
           with_reducible assumption
         try simp only [rawShift_of_pos hp, divdf3Impl_of_none (by with_reducible assumption),
           roundPack]
         try xcu [xRP, divdf3RoundPackCost, rawShift_of_pos hp, zext32, hp])
      | (have hp : (0#64).slt (expo (s0.regs 1) (s0.regs 2)) = false := by
           with_reducible assumption
         try simp only [rawShift_of_nonpos hp, divdf3Impl_of_none (by with_reducible assumption),
           roundPack]
         try xcu [xRP, divdf3RoundPackCost, rawShift_of_nonpos hp, zext32, hp]))
  all_goals try (split <;>
    first | (with_reducible rfl) | (exfalso; with_reducible contradiction) | (exfalso; bv_contra))
  all_goals try (simp only [zext32]; with_reducible assumption)
  all_goals try exact (by decide : zext32 2#64 ≤ 63#64)
  all_goals try (
    refine eq_ite_pos ?_ (by with_reducible rfl)
    simp only [zext32]; with_reducible assumption)

theorem xvc_212 : CutVC Builtins.Generated.Code.divdf3.prog e₀ divdf3ExactSpec (annX e₀) (e₀ + 212) := by
  dx_run [divdf3ExactSpec, annX, X212, X231, I212, I231, Keep, CuEq]
  all_goals try simp only [amt_shift, amt_halfway] at *
  all_goals try xcu [divdf3RoundCost, shl, lshr, quotient, remainder, ne_eq, sub_eq_zero_iff']
  all_goals try simp only [roundedSig, shl, lshr, quotient, remainder, ne_eq, sub_eq_zero_iff']
  all_goals (
    first
      | (refine eq_ite_pos ?_ (by with_reducible rfl)
         first
           | exact Or.inl (by with_reducible assumption)
           | exact Or.inr ⟨by with_reducible assumption, Or.inl (by with_reducible assumption)⟩
           | exact Or.inr ⟨by with_reducible assumption, Or.inr (by with_reducible assumption)⟩)
      | (refine eq_ite_neg ?_ (by with_reducible rfl)
         rintro (h | ⟨h1, h2 | h2⟩) <;>
           first | (exfalso; bv_contra) | (with_reducible contradiction)))

theorem xvc_231 : CutVC Builtins.Generated.Code.divdf3.prog e₀ divdf3ExactSpec (annX e₀) (e₀ + 231) := by
  dx_run [divdf3ExactSpec, annX, X231, I231, Keep, CuEq]
  all_goals try xcu [divdf3PackCost, sext32]
  all_goals (
    have hn : specialCase (s0.regs 1) (s0.regs 2) = none := by with_reducible assumption
    have h63 : ¬ 63#64 < zext32 (rawShift (expo (s0.regs 1) (s0.regs 2))) :=
      BitVec.not_lt.mpr (by with_reducible assumption)
    rw [divdf3Impl_of_none hn]
    simp only [roundPack, exponentBits, h63, sext32, nOf, dOf, infRep, ite_false]
    simp only [*, ite_true, ite_false, Bool.false_eq_true, BitVec.add_zero])

/-- The cut point after the function: its invariant is `False`. -/
theorem xvc_250 : CutVC Builtins.Generated.Code.divdf3.prog e₀ divdf3ExactSpec (annX e₀) (e₀ + 250) := by
  intro s0 _ _ s hinv
  simp [Annot.invAt, annX] at hinv

/-- The bytecode of `__divdf3` computes `divdf3Impl (r1) (r2)` in `r0` and uses exactly
`divdf3CostOf (r1) (r2)` CUs (its code alone, from slot 0). -/
theorem divdf3_cu_exact_local : Satisfies Builtins.Generated.Code.divdf3.prog 0 divdf3ExactSpec :=
  vcgen_sound_split (by simp only [Sbpf.CutsAnnotated, annX]; decide) @xvc_entry
    ⟨@xvc_50, @xvc_105, @xvc_113, @xvc_160, @xvc_168, @xvc_203, @xvc_212, @xvc_231, @xvc_250⟩

/-- `divdf3_cu_exact_local`, wherever a program holds the code. -/
theorem divdf3_cu_exact_at (p : Program) (e : Nat)
    (h : Contains p e Builtins.Generated.Code.divdf3) : Satisfies p e divdf3ExactSpec :=
  divdf3_cu_exact_local.at_leaf divdf3_leaf h (by pc_free)

end Builtins.Float.Divdf3
