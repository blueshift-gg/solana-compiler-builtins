import Builtins.Float.Sqrt.Entry
import Builtins.Float.Sqrt.Tail

/-!
# `sqrt`, layer 1: the bytecode computes `sqrtImpl`

`sqrt_impl`: from its entry `e`, the bytecode returns `sqrtImpl r1`
(`Builtins/Float/Sqrt/Impl.lean`) within 78 CUs, writing no memory (`sqrtImplSpec`).
The annotation and the argument are in `Builtins/Float/Sqrt/Annot.lean`; the obligations
are proved one by one (`Sbpf.VcSplit`): the entry (`sqrt_vc_entry`,
`Builtins/Float/Sqrt/Entry.lean`), the cut points `e + 39` and `e + 56` (`sqrt_vc_39`,
`sqrt_vc_56`, `Builtins/Float/Sqrt/Tail.lean`), and `e + 106` below, whose invariant is
`False`.
-/

namespace Builtins.Float

open Sbpf

/-- The cut point after the function: its invariant is `False`. -/
theorem sqrt_vc_106 :
    CutVC Generated.program sqrtEntry sqrtImplSpec (sqrtAnnot sqrtEntry) (sqrtEntry + 106) := by
  intro s0 _ _ s hinv
  simp [Annot.invAt, sqrtAnnot] at hinv

/-- Layer 1: the bytecode computes `sqrtImpl r1` within 78 CUs. -/
theorem sqrt_impl : Satisfies Generated.program sqrtEntry sqrtImplSpec :=
  vcgen_sound_split (by simp only [Sbpf.CutsAnnotated, sqrtAnnot]; decide) @sqrt_vc_entry
    ⟨@sqrt_vc_39, @sqrt_vc_56, @sqrt_vc_106⟩

end Builtins.Float
