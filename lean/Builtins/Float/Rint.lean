import Builtins.Float.Rint.General
import Builtins.Generated.Entries
import Builtins.LinkHarness

/-!
# `rint` in the harness

The link of `rint`'s proofs (`Builtins/Float/Rint/General.lean`, about any program that holds
its code) to the harness program: its entry (`Generated/Entries.lean`), that the harness holds
the code there (`rint_contains`, decided on the bytes), and each theorem at that entry.
-/

namespace Builtins.Float

open Sbpf

/-- The entry slot of `rint` in the harness program (`Generated/Entries.lean`). -/
def rintEntry : Nat := (Generated.entry "rint").getD 0

-- The extraction found the entry (otherwise `rintEntry` would be the `getD` default).
#guard (Generated.entry "rint").isSome

/-- The harness holds the code of `rint` at its entry. -/
theorem rint_contains : Contains Generated.program rintEntry Generated.Code.rint :=
  contains_of_chunks _ rfl (by decide) (by decide +kernel)

theorem rint_impl : Satisfies Generated.program rintEntry rintImplSpec :=
  rint_impl_at _ _ rint_contains

/-- `rint` meets `rintSpec`: `rint_impl` and `rintImpl_eq`. -/
theorem rint_verified : Verified Generated.program rintEntry (rintSem.withBound rintSpec.cuBound) :=
  rint_verified_at _ _ rint_contains

/-- Every build of `rint` must meet `rintSem`: this one does (within the harness bound). -/
theorem rint_correct : Correct Generated.program rintEntry rintSem :=
  rint_correct_at _ _ rint_contains

theorem rint_cu_worst : Satisfies Generated.program rintEntry rintCuSpec :=
  rint_cu_worst_at _ _ rint_contains

theorem rint_not_wrong_post :
    ¬ Correct Generated.program rintEntry { rintSem with post := rintPostPlusOne } :=
  rint_not_wrong_post_at _ _ rint_contains

theorem rint_not_cu21 :
    ¬ Satisfies Generated.program rintEntry { rintSpec with cuBound := fun _ => 21 } :=
  rint_not_cu21_at _ _ rint_contains

end Builtins.Float
