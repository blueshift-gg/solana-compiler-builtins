import Builtins.Float.Divsf3.Obl
import Builtins.Float.Divsf3.OblEntry
import Builtins.Float.Divsf3.Obl29

/-!
# `__divsf3`, layer 1: the bytecode computes the transcription (proved)

`divsf3_impl_local`: the shipped bytecode of `__divsf3` (its code alone, from slot 0; anywhere
a program holds it: `divsf3_impl_at`) returns `divsf3Impl a b`
(`Builtins/Float/Divsf3/Impl.lean`) for `a = r1`, `b = r2`, writes no memory, and takes at
most 84 CUs (`divsf3ImplSpec`), the cost of the worst feasible path (tight:
`divsf3_not_cu83`). The annotation is in `Builtins/Float/Divsf3/Annot.lean`, the
obligations, one theorem each, in `Builtins/Float/Divsf3/{OblEntry,Obl29,Obl}.lean`, assembled here by
`vcgen_sound_split`.
-/

open Sbpf

namespace Builtins.Float.Divsf3

/-- The bytecode of `__divsf3` computes `divsf3Impl (r1) (r2)` in `r0`, within 84 CUs (its
code alone, from slot 0). -/
theorem divsf3_impl_local : Satisfies Builtins.Generated.Code.divsf3.prog 0 divsf3ImplSpec :=
  vcgen_sound_split (by simp only [Sbpf.CutsAnnotated, ann]; decide) @vc_entry
    ⟨@vc_18, @vc_29, @vc_45, @vc_81, @vc_101, @vc_110, @vc_122, @vc_136⟩

/-- `divsf3_impl_local`, wherever a program holds the code. -/
theorem divsf3_impl_at (p : Program) (e : Nat) (h : Contains p e Builtins.Generated.Code.divsf3) :
    Satisfies p e divsf3ImplSpec :=
  divsf3_impl_local.at_leaf divsf3_leaf h (by pc_free)

end Builtins.Float.Divsf3
