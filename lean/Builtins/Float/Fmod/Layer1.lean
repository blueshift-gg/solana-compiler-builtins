import Sbpf.VcgenTac
import Builtins.Float.Fmod.Annot
import Builtins.Float.Fmod.Cost
import Builtins.Float.Fmod.Tail

/-!
# `fmod`, layer 1: the bytecode computes `fmodImpl`

`fmod_impl_local`: from every call entry, the bytecode of `fmod` (its code alone, from slot 0) returns `fmodImpl r1 r2`
(`Builtins/Float/Fmod/Impl.lean`) in `r0` within `fmodCost r1 r2` CUs. The obligations of
the annotation (`Builtins/Float/Fmod/Annot.lean`), one theorem each, assembled by
`vcgen_sound_split`, and `fmod_impl_at` moves it to any program that holds the code:

* the entry: the early exits (each result is `fmodImpl` on its branch conditions) and the
  paths into the loops (the invariant is `fmodImpl`'s last stage on the registers; the
  bound is `fmodCost` by `fmodCost_normal`/`fmodCost_sub`, `Fmod/Cost.lean`);
* the loops: one more round (`fmodReduce_round`) or step (`fmodReduce_step`) of the
  transcription, 18 or 4 CUs of the variant;
* the tail (`Fmod/Tail.lean`, a module of its own for memory): the last step
  (`fmodReduce_last`), and each of the normalization's paths is `fmodNorm`'s branch, at
  most `3 + fmodNormMax ey` CUs (`fmodNormMax_cases`);
* `e + 118`: invariant `False`.
-/

namespace Builtins.Float

open Sbpf

set_option maxHeartbeats 4000000

theorem fmod_vc_entry : EntryVC Generated.Code.fmod.prog 0 fmodImplSpec (fmodAnnot 0) := by
  vc_run [fmodImplSpec, fmodSpec, fmodAnnot, fmodRest]
  rename_i s0 hpre hpc
  have hc := fmodCost_ge (s0.regs 1) (s0.regs 2)
  all_goals vcgen_split
  all_goals vcgen_destruct
  all_goals vcgen_canon
  all_goals first
    | (simp_all; done)
    | omega
    | bv_omega
    | (simp only [fmodV49, fmodV69, fmodV73, regsOf_1, regsOf_4]
       first
         | rw [fmodCost_normal (s0.regs 1) (s0.regs 2) (by bv_omega) (by bv_omega) (by bv_omega)]
           bv_omega
         | rw [fmodCost_sub (s0.regs 1) (s0.regs 2) (by bv_omega) (by bv_omega)]; bv_omega)
    | ((try simp only [← BitVec.not_lt] at *); simp [fmodImpl, *]; done)

theorem fmod_vc_49 :
    CutVC Generated.Code.fmod.prog 0 fmodImplSpec (fmodAnnot 0) (0 + 49) := by
  vc_run [fmodImplSpec, fmodSpec, fmodAnnot, fmodRest, fmodV49, fmodV69, fmodV73]
  rename_i s0 hpre hpc s hinv
  obtain ⟨h4, h5, hr⟩ := hinv
  rw [fmodReduce_round h4] at hr
  simp only [fmodRound, fmodStep] at hr
  all_goals vcgen_split
  all_goals vcgen_destruct
  all_goals vcgen_canon
  all_goals vcgen_solve

theorem fmod_vc_69 :
    CutVC Generated.Code.fmod.prog 0 fmodImplSpec (fmodAnnot 0) (0 + 69) := by
  vc_run [fmodImplSpec, fmodSpec, fmodAnnot, fmodRest, fmodV49, fmodV69, fmodV73]
  rename_i s0 hpre hpc s hinv
  obtain ⟨h4, h4', h5, hr⟩ := hinv
  rw [fmodReduce_step (BitVec.not_lt.mpr h4') h4] at hr
  simp only [fmodStep] at hr
  all_goals vcgen_split
  all_goals vcgen_destruct
  all_goals vcgen_canon
  all_goals vcgen_solve

theorem fmod_vc_118 :
    CutVC Generated.Code.fmod.prog 0 fmodImplSpec (fmodAnnot 0) (0 + 118) := by
  vc_run [fmodImplSpec, fmodSpec, fmodAnnot]

/-- Every cut point of `fmodAnnot e` has an invariant and a variant. -/
theorem fmodAnnot_cuts (e : Nat) : CutsAnnotated (fmodAnnot e) := by
  intro j hj
  simp only [fmodAnnot, List.mem_cons, List.not_mem_nil, or_false] at hj
  rcases hj with rfl | rfl | rfl | rfl <;> simp [fmodAnnot]

/-- Layer 1: the bytecode computes `fmodImpl` within `fmodCost` CUs. -/
theorem fmod_impl_local : Satisfies Generated.Code.fmod.prog 0 fmodImplSpec :=
  vcgen_sound_split (fmodAnnot_cuts _) @fmod_vc_entry
    ⟨@fmod_vc_49, @fmod_vc_69, @fmod_vc_73, @fmod_vc_118⟩

/-- Layer 1, wherever a program holds the code. -/
theorem fmod_impl_at (p : Program) (e : Nat) (h : Contains p e Generated.Code.fmod) :
    Satisfies p e fmodImplSpec :=
  fmod_impl_local.at_leaf fmod_leaf h (by pc_free)

end Builtins.Float
