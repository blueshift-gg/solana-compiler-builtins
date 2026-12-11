import Builtins.Float.Fma.Layer1a
import Builtins.Float.Fma.Layer1c
import Builtins.Float.Fma.Layer1d
import Builtins.Float.Fma.Layer1e
import Builtins.Float.Fma.Layer1f
import Builtins.Float.Fma.Layer1g
import Builtins.Float.Fma.Layer1b

/-!
# `fma`, layer 1: the bytecode computes `fmaImpl`

`fma_impl_local` assembles the obligations of `fmaAnnot` (`Builtins/Float/Fma/Annot.lean`):
`Layer1a.lean` (the entry), `Layer1c.lean` (the special operands), `Layer1e.lean` (the
unpacking), `Layer1d.lean` (the product), `Layer1f.lean` and `Layer1g.lean` (the two
directions of the alignment) and `Layer1b.lean` (the sum, the normalization and the
rounding), with `vcgen_sound_split`, on the code alone (`Builtins.Generated.Code.fma.prog`, from
slot 0); `fma_impl_at` moves it to any program that holds the code.
-/

namespace Builtins.Float.Fma

open Sbpf

/-- Layer 1: the bytecode computes `fmaImpl r1 r2 r3` within 265 CUs. -/
theorem fma_impl_local : Satisfies Builtins.Generated.Code.fma.prog 0 fmaImplSpec :=
  vcgen_sound_split (by simp only [Sbpf.CutsAnnotated, fmaAnnot]; decide) @vc_entry
    ⟨@vc_21, @vc_88, @vc_117, @vc_118, @vc_142, @vc_188, @vc_213, @vc_221, @vc_236, @vc_284, @vc_310,
      @vc_344, @vc_398⟩

/-- Layer 1, wherever a program holds the code. -/
theorem fma_impl_at (p : Program) (e : Nat) (h : Contains p e Builtins.Generated.Code.fma) :
    Satisfies p e fmaImplSpec :=
  fma_impl_local.at_leaf fma_leaf h (by pc_free)

end Builtins.Float.Fma
