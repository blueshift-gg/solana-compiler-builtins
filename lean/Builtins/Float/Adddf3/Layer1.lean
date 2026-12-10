import Builtins.Float.Adddf3.Special
import Builtins.Float.Adddf3.Normalize
import Builtins.Float.Adddf3.Sum

/-!
# `__adddf3`: the bytecode computes the transcription (proved)

`adddf3_impl`: the shipped bytecode of `__adddf3` meets `adddf3ImplSpec`, i.e. returns
`adddf3Impl a b` (`Builtins/Float/Adddf3/Impl.lean`, the transcription of
`src/float/adddf3.rs`) for the bit patterns `a = r1`, `b = r2`, writes no memory, and
takes at most 236 CUs (the bound of `adddf3Spec`: the most expensive feasible path, 14
below the longest syntactic one, and tight by `adddf3_not_cu235`). The variants are the
cost functions of `Builtins/Float/Adddf3/Cost.lean`; the entry obligation bounds them by
`finiteCost_le` (`Builtins/Float/Adddf3/CostBound.lean`).

The annotation (10 cut points) and the proof structure are in `Builtins/Float/Adddf3/Annot.lean`;
each obligation is a theorem of its own (`vc_entry`, `vc_k` for the cut point `e + k`) in
`Builtins/Float/Adddf3/{Special,Normalize,Sum}.lean`, assembled here by
`vcgen_sound_split`.

`adddf3ImplSpec` is meant both for the second layer (`adddf3Impl` against
`Ieee754.Binary64.add`, then `Satisfies.mono` into `adddf3Spec`) and as the callee summary
of `__subdf3`'s nested call (`Satisfies.call`): its `pre` is `True`.
-/

open Sbpf

namespace Builtins.Float.Adddf3

-- The extraction found the entry (otherwise the proofs would be about slot 0, the
-- `getD` default).
#guard (Builtins.Generated.entry "adddf3").isSome

/-- `__adddf3` computes `adddf3Impl r1 r2` into `r0`, writes no memory, and takes at most
236 CUs. -/
theorem adddf3_impl :
    Satisfies Builtins.Generated.program ((Builtins.Generated.entry "adddf3").getD 0)
      adddf3ImplSpec :=
  vcgen_sound_split (by simp only [Sbpf.CutsAnnotated, ann]; decide) @vc_entry
    ⟨@vc_17, @vc_22, @vc_87, @vc_142, @vc_150, @vc_165, @vc_196, @vc_252, @vc_278, @vc_318⟩

end Builtins.Float.Adddf3
