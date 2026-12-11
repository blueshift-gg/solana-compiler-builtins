import Builtins.Float.Roundf.General
import Builtins.Generated.Entries
import Builtins.LinkHarness

/-!
# `roundf` in the harness

The link of `roundf`'s proofs (`Builtins/Float/Roundf/General.lean`, about any program that holds
its code) to the harness program: its entry (`Generated/Entries.lean`), that the harness holds
the code there (`roundf_contains`, decided on the bytes), and each theorem at that entry.
-/

namespace Builtins.Float

open Sbpf

/-- The entry slot of `roundf` in the harness program (`Generated/Entries.lean`). -/
def roundfEntry : Nat := (Generated.entry "roundf").getD 0

-- The extraction found the entry (otherwise `roundfEntry` would be the `getD` default).
#guard (Generated.entry "roundf").isSome

/-- The harness holds the code of `roundf` at its entry. -/
theorem roundf_contains : Contains Generated.program roundfEntry Generated.Code.roundf :=
  contains_of_chunks _ rfl (by decide) (by decide +kernel)

theorem roundf_impl : Satisfies Generated.program roundfEntry roundfImplSpec :=
  roundf_impl_at _ _ roundf_contains

/-- `roundf` meets `roundfSpec`: `roundf_impl` and `roundfImpl_eq`. -/
theorem roundf_verified :
    Verified Generated.program roundfEntry (roundfSem.withBound roundfSpec.cuBound) :=
  roundf_verified_at _ _ roundf_contains

/-- Every build of `roundf` must meet `roundfSem`: this one does (within the harness
bound). -/
theorem roundf_correct : Correct Generated.program roundfEntry roundfSem :=
  roundf_correct_at _ _ roundf_contains

theorem roundf_cu_worst : Satisfies Generated.program roundfEntry roundfCuSpec :=
  roundf_cu_worst_at _ _ roundf_contains

theorem roundf_not_wrong_post :
    ¬ Correct Generated.program roundfEntry { roundfSem with post := roundfPostPlusOne } :=
  roundf_not_wrong_post_at _ _ roundf_contains

theorem roundf_not_cu16 :
    ¬ Satisfies Generated.program roundfEntry { roundfSpec with cuBound := fun _ => 16 } :=
  roundf_not_cu16_at _ _ roundf_contains

end Builtins.Float
