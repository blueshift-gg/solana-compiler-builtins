import Builtins.Float.Rintf.General
import Builtins.Generated.Entries
import Builtins.LinkHarness

/-!
# `rintf` in the harness

The link of `rintf`'s proofs (`Builtins/Float/Rintf/General.lean`, about any program that holds
its code) to the harness program: its entry (`Generated/Entries.lean`), that the harness holds
the code there (`rintf_contains`, decided on the bytes), and each theorem at that entry.
-/

namespace Builtins.Float

open Sbpf

/-- The entry slot of `rintf` in the harness program (`Generated/Entries.lean`). -/
def rintfEntry : Nat := (Generated.entry "rintf").getD 0

-- The extraction found the entry (otherwise `rintfEntry` would be the `getD` default).
#guard (Generated.entry "rintf").isSome

/-- The harness holds the code of `rintf` at its entry. -/
theorem rintf_contains : Contains Generated.program rintfEntry Generated.Code.rintf :=
  contains_of_chunks _ rfl (by decide) (by decide +kernel)

theorem rintf_impl : Satisfies Generated.program rintfEntry rintfImplSpec :=
  rintf_impl_at _ _ rintf_contains

/-- `rintf` meets `rintfSpec`: `rintf_impl` and `rintfImpl_eq`. -/
theorem rintf_verified :
    Verified Generated.program rintfEntry (rintfSem.withBound rintfSpec.cuBound) :=
  rintf_verified_at _ _ rintf_contains

/-- Every build of `rintf` must meet `rintfSem`: this one does (within the harness
bound). -/
theorem rintf_correct : Correct Generated.program rintfEntry rintfSem :=
  rintf_correct_at _ _ rintf_contains

theorem rintf_cu_worst : Satisfies Generated.program rintfEntry rintfCuSpec :=
  rintf_cu_worst_at _ _ rintf_contains

theorem rintf_not_wrong_post :
    ¬ Correct Generated.program rintfEntry { rintfSem with post := rintfPostPlusOne } :=
  rintf_not_wrong_post_at _ _ rintf_contains

theorem rintf_not_cu20 :
    ¬ Satisfies Generated.program rintfEntry { rintfSpec with cuBound := fun _ => 20 } :=
  rintf_not_cu20_at _ _ rintf_contains

end Builtins.Float
