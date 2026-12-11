import Builtins.Float.Divsf3.Obl
import Builtins.Float.Divsf3.OblEntry
import Builtins.Float.Divsf3.Obl29

/-!
# `__divsf3`, layer 1: the bytecode computes the transcription (proved)

`divsf3_impl`: the shipped bytecode of `__divsf3` returns `divsf3Impl a b`
(`Builtins/Float/Divsf3/Impl.lean`) for `a = r1`, `b = r2`, writes no memory, and takes at
most 84 CUs (`divsf3ImplSpec`), the cost of the worst feasible path (tight:
`divsf3_not_cu83`). The annotation is in `Builtins/Float/Divsf3/Annot.lean`, the
obligations, one theorem each, in `Builtins/Float/Divsf3/{OblEntry,Obl29,Obl}.lean`, assembled here by
`vcgen_sound_split`.
-/

open Sbpf

namespace Builtins.Float.Divsf3

-- The extraction found the entry (otherwise the proof would be about slot 0, the
-- `getD` default).
#guard (Builtins.Generated.entry "divsf3").isSome

/-- The bytecode of `__divsf3` computes `divsf3Impl (r1) (r2)` in `r0`, within 84 CUs. -/
theorem divsf3_impl :
    Satisfies Builtins.Generated.program ((Builtins.Generated.entry "divsf3").getD 0)
      divsf3ImplSpec :=
  vcgen_sound_split (by simp only [Sbpf.CutsAnnotated, ann]; decide) @vc_entry
    ⟨@vc_18, @vc_29, @vc_45, @vc_81, @vc_101, @vc_110, @vc_122, @vc_136⟩

end Builtins.Float.Divsf3
