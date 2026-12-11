import Sbpf.VcgenTac
import Builtins.Float.Fmodf.Annot
import Builtins.Float.Fmodf.Cost

/-!
# `fmodf`, layer 1: the bytecode computes `fmodfImpl`

`fmodf_impl_local`: from every call entry, the bytecode of `fmodf` (its code alone, from slot
0) returns `fmodfImpl r1 r2`
(`Builtins/Float/Fmodf/Impl.lean`) in `r0` within `fmodfCost r1 r2` CUs. The obligations
of the annotation (`Builtins/Float/Fmodf/Annot.lean`), one theorem each, assembled by
`vcgen_sound_split`, and `fmodf_impl_at` moves it to any program that holds the code:

* the entry: the early exits (each result is `fmodfImpl` on its branch conditions) and the
  paths into the loop and the tail (the invariant is `fmodfImpl`'s last stage on the
  registers; the bound is `fmodfCost` by `fmodfCost_nn`, `fmodfCost_ns`, `fmodfCost_ss`,
  `Fmodf/Cost.lean`);
* the loop: one more step of the transcription (`fmodfReduce_step`), 4 CUs of the variant;
* the tail: the last step (`fmodfReduce_last`), and each of the normalization's paths is
  `fmodfNorm`'s branch, at most `fmodfNormMax ey` CUs (`fmodfNormMax_cases`).
-/

namespace Builtins.Float

open Sbpf

set_option maxHeartbeats 4000000

theorem fmodf_vc_entry :
    EntryVC Generated.Code.fmodf.prog 0 fmodfImplSpec (fmodfAnnot 0) := by
  vc_run [fmodfImplSpec, fmodfSpec, fmodfAnnot, fmodfRest]
  rename_i s0 hpre hpc
  have hc := fmodfCost_ge (s0.regs 1) (s0.regs 2)
  all_goals vcgen_split
  all_goals vcgen_destruct
  all_goals vcgen_canon
  all_goals first
    | (simp_all; done)
    | omega
    | bv_omega
    | (simp only [fmodfV42, fmodfV46, regsOf_4, regsOf_5]
       first
         | (rw [fmodfCost_nn (s0.regs 1) (s0.regs 2) ?_ ?_ ?_] <;> bv_omega)
         | (rw [fmodfCost_ns (s0.regs 1) (s0.regs 2) ?_ ?_] <;> bv_omega)
         | (rw [fmodfCost_ss (s0.regs 1) (s0.regs 2) ?_ ?_] <;> bv_omega))
    | ((try simp only [← BitVec.not_lt] at *); simp [fmodfImpl, *]; done)

theorem fmodf_vc_42 :
    CutVC Generated.Code.fmodf.prog 0 fmodfImplSpec (fmodfAnnot 0) (0 + 42) := by
  vc_run [fmodfImplSpec, fmodfSpec, fmodfAnnot, fmodfRest, fmodfV42, fmodfV46]
  rename_i s0 hpre hpc s hinv
  obtain ⟨h4, h5, hr⟩ := hinv
  rw [fmodfReduce_step h4] at hr
  simp only [fmodfStep] at hr
  all_goals vcgen_split
  all_goals vcgen_destruct
  all_goals vcgen_canon
  all_goals vcgen_solve

theorem fmodf_vc_46 :
    CutVC Generated.Code.fmodf.prog 0 fmodfImplSpec (fmodfAnnot 0) (0 + 46) := by
  vc_run [fmodfImplSpec, fmodfSpec, fmodfAnnot, fmodfRest, fmodfV46]
  rename_i s0 hpre hpc s hinv
  obtain ⟨h4, h5, hr⟩ := hinv
  rw [fmodfReduce_last (by bv_omega)] at hr
  rw [← hr]
  generalize s.regs 1 <<< ((s.regs 5).toNat % 64) % s.regs 0 = q at *
  clear hr
  have hnm := fmodfNormMax_cases (s.regs 4).toNat
  all_goals vcgen_split
  all_goals vcgen_destruct
  all_goals vcgen_canon
  all_goals first
    | (simp_all; done)
    | bv_omega
    | ((try simp only [← BitVec.not_lt] at *); simp [fmodfTail, fmodfNorm, *]; done)

/-- Every cut point of `fmodfAnnot e` has an invariant and a variant. -/
theorem fmodfAnnot_cuts (e : Nat) : CutsAnnotated (fmodfAnnot e) := by
  intro j hj
  simp only [fmodfAnnot, List.mem_cons, List.not_mem_nil, or_false] at hj
  rcases hj with rfl | rfl <;> simp [fmodfAnnot]

/-- Layer 1: the bytecode computes `fmodfImpl` within `fmodfCost` CUs. -/
theorem fmodf_impl_local : Satisfies Generated.Code.fmodf.prog 0 fmodfImplSpec :=
  vcgen_sound_split (fmodfAnnot_cuts _) @fmodf_vc_entry ⟨@fmodf_vc_42, @fmodf_vc_46⟩

/-- Layer 1, wherever a program holds the code. -/
theorem fmodf_impl_at (p : Program) (e : Nat) (h : Contains p e Generated.Code.fmodf) :
    Satisfies p e fmodfImplSpec :=
  fmodf_impl_local.at_leaf fmodf_leaf h (by pc_free)

end Builtins.Float
