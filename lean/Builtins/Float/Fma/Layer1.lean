import Builtins.Float.Fma.Layer1a
import Builtins.Float.Fma.Layer1c
import Builtins.Float.Fma.Layer1d
import Builtins.Float.Fma.Layer1e
import Builtins.Float.Fma.Layer1f
import Builtins.Float.Fma.Layer1g
import Builtins.Float.Fma.Layer1b

/-!
# `fma`, layer 1: the bytecode computes `fmaImpl`

`fma_impl` assembles the obligations of `fmaAnnot` (`Builtins/Float/Fma/Annot.lean`):
`Layer1a.lean` (the entry), `Layer1c.lean` (the special operands), `Layer1e.lean` (the
unpacking), `Layer1d.lean` (the product), `Layer1f.lean` and `Layer1g.lean` (the two
directions of the alignment) and `Layer1b.lean` (the sum, the normalization and the
rounding), with `vcgen_sound_split`.
-/

namespace Builtins.Float.Fma

open Sbpf

/-- Layer 1: the bytecode computes `fmaImpl r1 r2 r3` within 265 CUs. -/
theorem fma_impl : Satisfies Builtins.Generated.program fmaEntry fmaImplSpec :=
  vcgen_sound_split (by simp only [Sbpf.CutsAnnotated, fmaAnnot]; decide) @vc_entry
    ⟨@vc_21, @vc_88, @vc_117, @vc_118, @vc_142, @vc_188, @vc_213, @vc_221, @vc_236, @vc_284, @vc_310,
      @vc_344, @vc_398⟩

end Builtins.Float.Fma
