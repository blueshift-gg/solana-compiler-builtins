import Builtins.Float.RoundAway.General
import Builtins.Generated.Entries
import Builtins.LinkHarness

/-!
# `round` in the harness

The link of `round`'s proofs (`Builtins/Float/RoundAway/General.lean`, about any program that holds
its code) to the harness program: its entry (`Generated/Entries.lean`), that the harness holds
the code there (`round_contains`, decided on the bytes), and each theorem at that entry.
-/

namespace Builtins.Float

open Sbpf

/-- The entry slot of `round` in the harness program (`Generated/Entries.lean`). -/
def roundEntry : Nat := (Generated.entry "round").getD 0

-- The extraction found the entry (otherwise `roundEntry` would be the `getD` default).
#guard (Generated.entry "round").isSome

/-- The harness holds the code of `round` at its entry. -/
theorem round_contains : Contains Generated.program roundEntry Generated.Code.round :=
  contains_of_chunks _ rfl (by decide) (by decide +kernel)

theorem round_impl : Satisfies Generated.program roundEntry roundImplSpec :=
  round_impl_at _ _ round_contains

/-- `round` meets `roundSpec`: `round_impl` and `roundImpl_eq`. -/
theorem round_verified :
    Verified Generated.program roundEntry (roundSem.withBound roundSpec.cuBound) :=
  round_verified_at _ _ round_contains

/-- Every build of `round` must meet `roundSem`: this one does (within the harness bound). -/
theorem round_correct : Correct Generated.program roundEntry roundSem :=
  round_correct_at _ _ round_contains

theorem round_cu_worst : Satisfies Generated.program roundEntry roundCuSpec :=
  round_cu_worst_at _ _ round_contains

theorem round_not_wrong_post :
    ¬ Correct Generated.program roundEntry { roundSem with post := roundPostPlusOne } :=
  round_not_wrong_post_at _ _ round_contains

theorem round_not_cu17 :
    ¬ Satisfies Generated.program roundEntry { roundSpec with cuBound := fun _ => 17 } :=
  round_not_cu17_at _ _ round_contains

end Builtins.Float
