import Builtins.Float.Cbrtf.Entry
import Builtins.Float.Cbrtf.Join

/-!
# `cbrtf`, layer 1: the bytecode computes `cbrtfImpl`

`cbrtf_impl_local`: from its entry `e`, the bytecode (its code alone, from slot 0) returns
`cbrtfImpl r1` (`Builtins/Float/Cbrtf/Impl.lean`) within 75 CUs, writing no memory (`cbrtfImplSpec`).
The annotation and the argument are in `Builtins/Float/Cbrtf/Annot.lean`; the
obligations are proved one by one (`Sbpf.VcSplit`): the entry (`cbrtf_vc_entry`,
`Builtins/Float/Cbrtf/Entry.lean`), the join `e + 42` (`cbrtf_vc_42`,
`Builtins/Float/Cbrtf/Join.lean`), and `e + 97` below, whose invariant is `False`.
`cbrtf_impl_at` moves it to any program that holds the code.
-/

namespace Builtins.Float

open Sbpf

/-- The cut point after the function: its invariant is `False`. -/
theorem cbrtf_vc_97 :
    CutVC Generated.Code.cbrtf.prog 0 cbrtfImplSpec (cbrtfAnnot 0) (0 + 97) := by
  intro s0 _ _ s hinv
  simp [Annot.invAt, cbrtfAnnot] at hinv

/-- Layer 1: the bytecode computes `cbrtfImpl r1` within 75 CUs. -/
theorem cbrtf_impl_local : Satisfies Generated.Code.cbrtf.prog 0 cbrtfImplSpec :=
  vcgen_sound_split (by simp only [Sbpf.CutsAnnotated, cbrtfAnnot]; decide) @cbrtf_vc_entry
    ⟨@cbrtf_vc_42, @cbrtf_vc_97⟩

/-- Layer 1, wherever a program holds the code. -/
theorem cbrtf_impl_at (p : Program) (e : Nat) (h : Contains p e Generated.Code.cbrtf) :
    Satisfies p e cbrtfImplSpec :=
  cbrtf_impl_local.at_leaf cbrtf_leaf h (by pc_free)

end Builtins.Float
