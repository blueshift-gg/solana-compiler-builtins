import Builtins.Float.Sqrtf.Entry
import Builtins.Float.Sqrtf.Join

/-!
# `sqrtf`, layer 1: the bytecode computes `sqrtfImpl`

`sqrtf_impl_local`: from its entry `e`, the bytecode (its code alone, from slot 0) returns
`sqrtfImpl r1` (`Builtins/Float/Sqrtf/Impl.lean`) within 60 CUs, writing no memory (`sqrtfImplSpec`).
The annotation and the argument are in `Builtins/Float/Sqrtf/Annot.lean`; the obligations
are proved one by one (`Sbpf.VcSplit`): the entry (`sqrtf_vc_entry`,
`Builtins/Float/Sqrtf/Entry.lean`), the join `e + 40` (`sqrtf_vc_40`,
`Builtins/Float/Sqrtf/Join.lean`), and `e + 85` below, whose invariant is `False`.
`sqrtf_impl_at` moves it to any program that holds the code.
-/

namespace Builtins.Float

open Sbpf

/-- The cut point after the function: its invariant is `False`. -/
theorem sqrtf_vc_85 :
    CutVC Generated.Code.sqrtf.prog 0 sqrtfImplSpec (sqrtfAnnot 0) (0 + 85) := by
  intro s0 _ _ s hinv
  simp [Annot.invAt, sqrtfAnnot] at hinv

/-- Layer 1: the bytecode computes `sqrtfImpl r1` within 60 CUs. -/
theorem sqrtf_impl_local : Satisfies Generated.Code.sqrtf.prog 0 sqrtfImplSpec :=
  vcgen_sound_split (by simp only [Sbpf.CutsAnnotated, sqrtfAnnot]; decide) @sqrtf_vc_entry
    ⟨@sqrtf_vc_40, @sqrtf_vc_85⟩

/-- Layer 1, wherever a program holds the code. -/
theorem sqrtf_impl_at (p : Program) (e : Nat) (h : Contains p e Generated.Code.sqrtf) :
    Satisfies p e sqrtfImplSpec :=
  sqrtf_impl_local.at_leaf sqrtf_leaf h (by pc_free)

end Builtins.Float
