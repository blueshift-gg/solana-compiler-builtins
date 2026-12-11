import Builtins.Float.Negdf2.General
import Builtins.Generated.Entries
import Builtins.LinkHarness

/-!
# `__negdf2` in the harness

The link of `__negdf2`'s proofs (`Builtins/Float/Negdf2/General.lean`, about any program that
holds its code) to the harness program: its entry (`Generated/Entries.lean`), that the harness
holds the code there (`negdf2_contains`, decided on the bytes), and each theorem at that entry.
-/

namespace Builtins.Float

open Sbpf

/-- The entry slot of `__negdf2` in the harness program (`Generated/Entries.lean`). -/
def negdf2Entry : Nat := (Generated.entry "negdf2").getD 0

-- The extraction found the entry (otherwise `negdf2Entry` would be the `getD` default).
#guard (Generated.entry "negdf2").isSome

/-- The harness holds the code of `__negdf2` at its entry. -/
theorem negdf2_contains : Contains Generated.program negdf2Entry Generated.Code.negdf2 :=
  contains_of_chunks _ rfl (by decide) (by decide +kernel)

theorem negdf2_satisfies : Satisfies Generated.program negdf2Entry negdf2Spec :=
  negdf2_satisfies_at _ _ negdf2_contains

theorem negdf2_verified :
    Verified Generated.program negdf2Entry (negdf2Sem.withBound negdf2Spec.cuBound) :=
  negdf2_verified_at _ _ negdf2_contains

/-- Every build of `__negdf2` must meet `negdf2Sem`: this one does (within the harness bound). -/
theorem negdf2_correct : Correct Generated.program negdf2Entry negdf2Sem :=
  negdf2_verified.correct

theorem negdf2_cu_exact : Satisfies Generated.program negdf2Entry negdf2CuSpec :=
  negdf2_cu_exact_at _ _ negdf2_contains

theorem negdf2_not_wrong_post :
    ¬ Correct Generated.program negdf2Entry { negdf2Sem with post := negdf2PostPlusOne } :=
  negdf2_not_wrong_post_at _ _ negdf2_contains

theorem negdf2_not_cu3 :
    ¬ Satisfies Generated.program negdf2Entry { negdf2Spec with cuBound := fun _ => 3 } :=
  negdf2_not_cu3_at _ _ negdf2_contains

end Builtins.Float
