import Builtins.Float.Muldf3.Entry
import Builtins.Float.Muldf3.Norm
import Builtins.Float.Muldf3.Join

/-!
# `__muldf3`, layer 1: the bytecode computes `muldf3Impl` (proved)

`muldf3_impl`: the shipped bytecode of `__muldf3` returns `muldf3Impl a b`
(`Builtins/Float/Muldf3/Impl.lean`, a `BitVec 64` transcription of `src/float/muldf3.rs`)
for `a = r1`, `b = r2`, in `r0`, with no stores, within 221 CUs (`muldf3ImplSpec`). The
annotation (seven cut points) and how the proof goes are in
`Builtins/Float/Muldf3/Annot.lean`; each obligation is a theorem of its own
(`Builtins/Float/Muldf3/{Entry,Norm,Join}.lean`), assembled here by `vcgen_sound_split`.

Relating `muldf3Impl` to `Ieee754.Binary64.mul` (and so proving `muldf3_verified` in
`Builtins/Float/Muldf3.lean`) is the separate, pure-math layer 2.
-/

open Sbpf

namespace Builtins.Float.Muldf3

-- The extraction found the entry (otherwise the proofs would be about slot 0, the `getD`
-- default).
#guard (Builtins.Generated.entry "muldf3").isSome

/-- `__muldf3` computes `muldf3Impl` of its operands, within 221 CUs. -/
theorem muldf3_impl :
    Satisfies Builtins.Generated.program ((Builtins.Generated.entry "muldf3").getD 0)
      muldf3ImplSpec :=
  vcgen_sound_split (by simp only [Sbpf.CutsAnnotated, ann]; decide) @vc_entry
    ⟨@vc_26, @vc_77, @vc_95, @vc_167, @vc_214, @vc_224, @vc_269⟩

end Builtins.Float.Muldf3
