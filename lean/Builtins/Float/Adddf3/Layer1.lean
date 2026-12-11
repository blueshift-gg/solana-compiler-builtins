import Builtins.Float.Adddf3.Special
import Builtins.Float.Adddf3.Normalize
import Builtins.Float.Adddf3.Sum

/-!
# `__adddf3`: the bytecode computes the transcription (proved)

`adddf3_impl_local`: the shipped bytecode of `__adddf3` (its code alone, from slot 0; anywhere
a program holds it: `adddf3_impl_at`) meets `adddf3ImplSpec`, i.e. returns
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

/-- `__adddf3` computes `adddf3Impl r1 r2` into `r0`, writes no memory, and takes at most
236 CUs (its code alone, from slot 0). -/
theorem adddf3_impl_local : Satisfies Builtins.Generated.Code.adddf3.prog 0 adddf3ImplSpec :=
  vcgen_sound_split (by simp only [Sbpf.CutsAnnotated, ann]; decide) @vc_entry
    ⟨@vc_17, @vc_22, @vc_87, @vc_142, @vc_150, @vc_165, @vc_196, @vc_252, @vc_278, @vc_318⟩

/-- `adddf3_impl_local`, wherever a program holds the code. -/
theorem adddf3_impl_at (p : Program) (e : Nat) (h : Contains p e Builtins.Generated.Code.adddf3) :
    Satisfies p e adddf3ImplSpec :=
  adddf3_impl_local.at_leaf adddf3_leaf h (by pc_free)

end Builtins.Float.Adddf3
