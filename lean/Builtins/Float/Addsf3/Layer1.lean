import Builtins.Float.Addsf3.Annot

/-!
# `__addsf3`: the bytecode computes the transcription (proved)

`addsf_impl`: the shipped bytecode of `__addsf3` meets `addsfImplSpec`, i.e. returns
`addsfImpl a b` (`Builtins/Float/Addsf3/Impl.lean`) for the registers `a = r1`, `b = r2`,
writes no memory, and takes at most 87 CUs. The annotation (8 cut points) is in
`Builtins/Float/Addsf3/Annot.lean`; each obligation is a theorem of its own (`addsf_vc_entry`,
`addsf_vc_k` for the cut point `e + k`), assembled by `vcgen_sound_split`.

`addsfImplSpec` is meant both for the second layer (`addsfImpl` against
`Ieee754.Binary32.add`) and as the callee summary of `__subsf3`'s nested call: its `pre`
is `True`.
-/

open Sbpf
set_option linter.unusedSimpArgs false

namespace Builtins.Float.Addsf3

set_option maxHeartbeats 800000
set_option Elab.async false

-- The extraction found the entry (otherwise the proofs would be about slot 0).
#guard (Builtins.Generated.entry "addsf3").isSome

theorem addsf_vc_entry : EntryVC Builtins.Generated.program e₀ addsfImplSpec (addsf_ann e₀) := by
  addsf_run
  addsf_close [addsfImpl, addsfXY, addsf_lo]

theorem addsf_vc_14 : CutVC Builtins.Generated.program e₀ addsfImplSpec (addsf_ann e₀) (e₀ + 14) := by
  addsf_run
  addsf_close [addsfXY, addsfSpecial]

theorem addsf_vc_26 : CutVC Builtins.Generated.program e₀ addsfImplSpec (addsf_ann e₀) (e₀ + 26) := by
  addsf_run
  addsf_close [addsfMain, addsfLinear]

theorem addsf_vc_37 : CutVC Builtins.Generated.program e₀ addsfImplSpec (addsf_ann e₀) (e₀ + 37) := by
  addsf_run
  addsf_close [addsfD, addsfZ]

theorem addsf_vc_60 : CutVC Builtins.Generated.program e₀ addsfImplSpec (addsf_ann e₀) (e₀ + 60) := by
  addsf_run
  addsf_close [addsfHot, n64S2, n64S1, n64Tail]

theorem addsf_vc_104 : CutVC Builtins.Generated.program e₀ addsfImplSpec (addsf_ann e₀) (e₀ + 104) := by
  addsf_run
  addsf_close [addsfCold, addsfC13, addsfC6]

theorem addsf_vc_116 : CutVC Builtins.Generated.program e₀ addsfImplSpec (addsf_ann e₀) (e₀ + 116) := by
  addsf_run
  addsf_close [addsfC3, addsfC2, addsfC1]

theorem addsf_vc_131 : CutVC Builtins.Generated.program e₀ addsfImplSpec (addsf_ann e₀) (e₀ + 131) := by
  addsf_run
  addsf_close [addsfExit]

/-- `e + 165`, past the end of the function: invariant `False`. -/
theorem addsf_vc_165 : CutVC Builtins.Generated.program e₀ addsfImplSpec (addsf_ann e₀) (e₀ + 165) := by
  intro s0 _ _ s hinv
  simp [Annot.invAt, addsf_ann] at hinv

/-- `__addsf3` computes `addsfImpl r1 r2` into `r0`, writes no memory, and takes at most
87 CUs. -/
theorem addsf_impl :
    Satisfies Builtins.Generated.program ((Builtins.Generated.entry "addsf3").getD 0)
      addsfImplSpec :=
  vcgen_sound_split (by simp only [Sbpf.CutsAnnotated, addsf_ann]; decide) @addsf_vc_entry
    ⟨@addsf_vc_14, @addsf_vc_26, @addsf_vc_37, @addsf_vc_60, @addsf_vc_104, @addsf_vc_116,
      @addsf_vc_131, @addsf_vc_165⟩

end Builtins.Float.Addsf3
