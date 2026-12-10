import Builtins.Udivti3.Entry
import Builtins.Udivti3.Q33
import Builtins.Udivti3.D64
import Builtins.Udivti3.Q64
import Builtins.Correct

/-!
# `__udivti3`: u128 division (proved)

`udivti3_verified`: the shipped bytecode of `__udivti3` meets `Udivti3.spec`. The spec, the invariants
and the annotation `Udivti3.ann`, and how the proof goes, are in `Builtins/Udivti3/Annot.lean`. Each
of its obligations is a theorem of its own (`vc_entry`, `vc_k` for the cut point `e + k`) in
`Builtins/Udivti3/{Entry,Q33,D64,Q64}.lean`, assembled here by `vcgen_sound_split`: so that no
module needs more than about 3 GB to build (one theorem for all of them took 16 GB).
-/

open Sbpf Builtins.Udivmod128

namespace Builtins.Udivti3

theorem satisfies : Satisfies Builtins.Generated.program e₀ spec :=
  vcgen_sound_split (by simp only [Sbpf.CutsAnnotated, ann]; decide) @vc_entry
    ⟨@vc_35, @vc_65, @vc_89, @vc_101, @vc_130, @vc_154, @vc_173, @vc_178, @vc_220, @vc_231,
      @vc_283, @vc_302, @vc_332, @vc_346, @vc_367, @vc_374, @vc_389, @vc_406, @vc_424,
      @vc_450, @vc_458, @vc_473, @vc_486, @vc_499, @vc_544, @vc_555⟩

end Builtins.Udivti3

namespace Builtins

-- The extraction found the entry (otherwise the proofs would be about slot 0, the
-- `getD` default).
#guard (Builtins.Generated.entry "udivti3").isSome

/-- The semantics of `__udivti3`, the same for every build: `Udivti3.spec` without its bound
(`Builtins/Correct.lean`). -/
def udivti3Sem : SemSpec := Udivti3.spec.sem

open Builtins.Udivti3 in
/-- `__udivti3` meets its spec, non-vacuously. -/
theorem udivti3_verified :
    Verified Builtins.Generated.program ((Builtins.Generated.entry "udivti3").getD 0) (udivti3Sem.withBound Udivti3.spec.cuBound) :=
  ⟨Udivti3.satisfies,
   Float.feasible_of_entryState (cu := 244)
     ⟨⟨48, rfl⟩, by decide, by decide⟩ (Nat.le_refl _),
   fun _ _ => rfl⟩

/-- Every build of `__udivti3` must meet `udivti3Sem`: this one does (within the harness bound). -/
theorem udivti3_correct : Correct Builtins.Generated.program ((Builtins.Generated.entry "udivti3").getD 0) udivti3Sem :=
  udivti3_verified.correct

/-- The defined behaviour on a zero divisor: quotient 0. -/
theorem udivti3_div_zero (n : BitVec 128) : n / 0#128 = 0#128 := BitVec.udiv_zero

end Builtins
