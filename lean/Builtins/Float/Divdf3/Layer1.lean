import Builtins.Float.Divdf3.Entry
import Builtins.Float.Divdf3.Round

/-!
# `__divdf3`, layer 1: the bytecode computes the transcription (proved)

`divdf3_impl`: the shipped bytecode of `__divdf3` returns `divdf3Impl a b`
(`Builtins/Float/Divdf3/Impl.lean`, the transcription of `src/float/divdf3.rs`) for
`a = r1`, `b = r2`, writes no memory, and takes at most 197 CUs (`divdf3ImplSpec`), the
cost of the worst feasible path (tight: `divdf3_not_cu196`). The spec, the invariants
and the path-sensitive variants are in `Builtins/Float/Divdf3/Annot.lean`; the
obligations, one theorem each, in `Builtins/Float/Divdf3/{Entry,Round}.lean`, assembled
here by `vcgen_sound_split`. The paths the variants do not pay for (a subnormal result
or an exact tie, with two subnormal operands) are refuted with the facts of
`Builtins/Float/Divdf3/Tight.lean`.

This module imports nothing pending: `divdf3ImplSpec` is standalone (it does not
mention `divdf3Spec`), and the entry is `(Generated.entry "divdf3").getD 0` itself.
Relating `divdf3Impl` to `Ieee754.Binary64.div` (layer 2) and the no-vacuity checks are
separate.
-/

open Sbpf

namespace Builtins.Float.Divdf3

/-- The cut point after the function: its invariant is `False`. -/
theorem vc_250 : CutVC Builtins.Generated.program e₀ divdf3ImplSpec (ann e₀) (e₀ + 250) := by
  intro s0 _ _ s hinv
  simp [Annot.invAt, ann] at hinv

-- The extraction found the entry (otherwise the proof would be about slot 0, the
-- `getD` default).
#guard (Builtins.Generated.entry "divdf3").isSome

/-- The bytecode of `__divdf3` computes `divdf3Impl (r1) (r2)` in `r0`, within 197 CUs. -/
theorem divdf3_impl :
    Satisfies Builtins.Generated.program ((Builtins.Generated.entry "divdf3").getD 0)
      divdf3ImplSpec :=
  vcgen_sound_split (by simp only [Sbpf.CutsAnnotated, ann]; decide) @vc_entry
    ⟨@vc_50, @vc_105, @vc_113, @vc_160, @vc_168, @vc_203, @vc_212, @vc_231, @vc_250⟩

end Builtins.Float.Divdf3
