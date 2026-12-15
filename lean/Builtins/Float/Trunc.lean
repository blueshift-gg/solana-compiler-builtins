import Builtins.Float.Trunc.General
import Builtins.Generated.Entries
import Builtins.LinkHarness

/-!
# `trunc` in the harness

The link of `trunc`'s proofs (`Builtins/Float/Trunc/General.lean`, about any program that holds
its code) to the harness program: its entry (`Generated/Entries.lean`), that the harness holds
the code there (`trunc_contains`, decided on the bytes), and each theorem at that entry.
-/

namespace Builtins.Float

open Sbpf

/-- The entry slot of `trunc` in the harness program (`Generated/Entries.lean`). -/
def truncEntry : Nat := (Generated.entry "trunc").getD 0

-- The extraction found the entry (otherwise `truncEntry` would be the `getD` default).
#guard (Generated.entry "trunc").isSome

/-- The harness holds the code of `trunc` at its entry. -/
theorem trunc_contains : Contains Generated.program truncEntry Generated.Code.trunc :=
  contains_of_chunks _ rfl (by decide) (by decide +kernel)

theorem trunc_impl : Satisfies Generated.program truncEntry truncImplSpec :=
  trunc_impl_at _ _ trunc_contains

/-- `trunc` meets `truncSpec`: `trunc_impl` and `truncImpl_eq`. -/
theorem trunc_verified :
    Verified Generated.program truncEntry (truncSem.withBound truncSpec.cuBound) :=
  trunc_verified_at _ _ trunc_contains

/-- Every build of `trunc` must meet `truncSem`: this one does (within the harness bound). -/
theorem trunc_correct : Correct Generated.program truncEntry truncSem :=
  trunc_correct_at _ _ trunc_contains

theorem trunc_cu_worst : Satisfies Generated.program truncEntry truncCuSpec :=
  trunc_cu_worst_at _ _ trunc_contains

theorem trunc_not_wrong_post :
    ¬ Correct Generated.program truncEntry { truncSem with post := truncPostPlusOne } :=
  trunc_not_wrong_post_at _ _ trunc_contains

theorem trunc_not_cu11 :
    ¬ Satisfies Generated.program truncEntry { truncSpec with cuBound := fun _ => 11 } :=
  trunc_not_cu11_at _ _ trunc_contains

end Builtins.Float
