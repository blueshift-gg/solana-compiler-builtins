import Builtins.Float.Sqrt.Entry
import Builtins.Float.Sqrt.Tail

/-!
# `sqrt`, layer 1: the bytecode computes `sqrtImpl`

`sqrt_impl_local`: from its entry `e`, the bytecode (its code alone, from slot 0) returns `sqrtImpl r1`
(`Builtins/Float/Sqrt/Impl.lean`) within 78 CUs, writing no memory (`sqrtImplSpec`).
The annotation and the argument are in `Builtins/Float/Sqrt/Annot.lean`; the obligations
are proved one by one (`Sbpf.VcSplit`): the entry (`sqrt_vc_entry`,
`Builtins/Float/Sqrt/Entry.lean`), the cut points `e + 39` and `e + 56` (`sqrt_vc_39`,
`sqrt_vc_56`, `Builtins/Float/Sqrt/Tail.lean`), and `e + 106` below, whose invariant is
`False`. `sqrt_impl_at` moves it to any program that holds the code.
-/

namespace Builtins.Float

open Sbpf

/-- The cut point after the function: its invariant is `False`. -/
theorem sqrt_vc_106 :
    CutVC Generated.Code.sqrt.prog 0 sqrtImplSpec (sqrtAnnot 0) (0 + 106) := by
  intro s0 _ _ s hinv
  simp [Annot.invAt, sqrtAnnot] at hinv

/-- Layer 1: the bytecode computes `sqrtImpl r1` within 78 CUs. -/
theorem sqrt_impl_local : Satisfies Generated.Code.sqrt.prog 0 sqrtImplSpec :=
  vcgen_sound_split (by simp only [Sbpf.CutsAnnotated, sqrtAnnot]; decide) @sqrt_vc_entry
    ⟨@sqrt_vc_39, @sqrt_vc_56, @sqrt_vc_106⟩

/-- Layer 1, wherever a program holds the code. -/
theorem sqrt_impl_at (p : Program) (e : Nat) (h : Contains p e Generated.Code.sqrt) :
    Satisfies p e sqrtImplSpec :=
  sqrt_impl_local.at_leaf sqrt_leaf h (by pc_free)

end Builtins.Float
