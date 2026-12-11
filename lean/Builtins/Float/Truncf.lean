import Builtins.Float.Truncf.General
import Builtins.Generated.Entries
import Builtins.LinkHarness

/-!
# `truncf` in the harness

The link of `truncf`'s proofs (`Builtins/Float/Truncf/General.lean`, about any program that holds
its code) to the harness program: its entry (`Generated/Entries.lean`), that the harness holds
the code there (`truncf_contains`, decided on the bytes), and each theorem at that entry.
-/

namespace Builtins.Float

open Sbpf

/-- The entry slot of `truncf` in the harness program (`Generated/Entries.lean`). -/
def truncfEntry : Nat := (Generated.entry "truncf").getD 0

-- The extraction found the entry (otherwise `truncfEntry` would be the `getD` default).
#guard (Generated.entry "truncf").isSome

/-- The harness holds the code of `truncf` at its entry. -/
theorem truncf_contains : Contains Generated.program truncfEntry Generated.Code.truncf :=
  contains_of_chunks _ rfl (by decide) (by decide +kernel)

theorem truncf_impl : Satisfies Generated.program truncfEntry truncfImplSpec :=
  truncf_impl_at _ _ truncf_contains

/-- `truncf` meets `truncfSpec`: `truncf_impl` and `truncfImpl_eq`. -/
theorem truncf_verified :
    Verified Generated.program truncfEntry (truncfSem.withBound truncfSpec.cuBound) :=
  truncf_verified_at _ _ truncf_contains

/-- Every build of `truncf` must meet `truncfSem`: this one does (within the harness
bound). -/
theorem truncf_correct : Correct Generated.program truncfEntry truncfSem :=
  truncf_correct_at _ _ truncf_contains

theorem truncf_cu_worst : Satisfies Generated.program truncfEntry truncfCuSpec :=
  truncf_cu_worst_at _ _ truncf_contains

theorem truncf_not_wrong_post :
    ¬ Correct Generated.program truncfEntry { truncfSem with post := truncfPostPlusOne } :=
  truncf_not_wrong_post_at _ _ truncf_contains

theorem truncf_not_cu13 :
    ¬ Satisfies Generated.program truncfEntry { truncfSpec with cuBound := fun _ => 13 } :=
  truncf_not_cu13_at _ _ truncf_contains

end Builtins.Float
