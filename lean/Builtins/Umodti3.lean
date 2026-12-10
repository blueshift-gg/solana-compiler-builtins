import Builtins.Umodti3.Entry
import Builtins.Umodti3.Q33
import Builtins.Umodti3.D64
import Builtins.Umodti3.Q64
import Builtins.Correct

/-!
# `__umodti3`: u128 remainder (proved)

`umodti3_verified`: the shipped bytecode of `__umodti3` meets `Umodti3.spec`. The spec, the invariants
and the annotation `Umodti3.ann`, and how the proof goes, are in `Builtins/Umodti3/Annot.lean`. Each
of its obligations is a theorem of its own (`vc_entry`, `vc_k` for the cut point `e + k`) in
`Builtins/Umodti3/{Entry,Q33,D64,Q64}.lean`, assembled here by `vcgen_sound_split`: so that no
module needs more than about 3 GB to build (one theorem for all of them took 16 GB).
-/

open Sbpf Builtins.Udivmod128

namespace Builtins.Umodti3

theorem satisfies : Satisfies Builtins.Generated.program e₀ spec :=
  vcgen_sound_split (by simp only [Sbpf.CutsAnnotated, ann]; decide) @vc_entry
    ⟨@vc_37, @vc_67, @vc_93, @vc_105, @vc_134, @vc_158, @vc_178, @vc_183, @vc_223, @vc_236,
      @vc_270, @vc_289, @vc_314, @vc_329, @vc_352, @vc_359, @vc_374, @vc_394, @vc_412,
      @vc_438, @vc_446, @vc_460, @vc_476, @vc_488, @vc_528, @vc_550⟩

end Builtins.Umodti3

namespace Builtins

-- The extraction found the entry (otherwise the proofs would be about slot 0, the
-- `getD` default).
#guard (Builtins.Generated.entry "umodti3").isSome

/-- The semantics of `__umodti3`, the same for every build: `Umodti3.spec` without its bound
(`Builtins/Correct.lean`). -/
def umodti3Sem : SemSpec := Umodti3.spec.sem

open Builtins.Umodti3 in
/-- `__umodti3` meets its spec, non-vacuously. -/
theorem umodti3_verified :
    Verified Builtins.Generated.program ((Builtins.Generated.entry "umodti3").getD 0) (umodti3Sem.withBound Umodti3.spec.cuBound) :=
  ⟨Umodti3.satisfies,
   Float.feasible_of_entryState (cu := 253)
     ⟨⟨48, rfl⟩, by decide, by decide⟩ (Nat.le_refl _),
   fun _ _ => rfl⟩

/-- Every build of `__umodti3` must meet `umodti3Sem`: this one does (within the harness bound). -/
theorem umodti3_correct : Correct Builtins.Generated.program ((Builtins.Generated.entry "umodti3").getD 0) umodti3Sem :=
  umodti3_verified.correct

/-- The defined behaviour on a zero divisor: remainder `n`. -/
theorem umodti3_mod_zero (n : BitVec 128) : n % 0#128 = n := BitVec.umod_zero

end Builtins
