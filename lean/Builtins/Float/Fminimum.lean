import Builtins.Float.Fminimum.General
import Builtins.Generated.Entries
import Builtins.LinkHarness

/-!
# `fminimum` in the harness

The link of `fminimum`'s proofs (`Builtins/Float/Fminimum/General.lean`, about any program that holds
its code) to the harness program: its entry (`Generated/Entries.lean`), that the harness holds
the code there (`fminimum_contains`, decided on the bytes), and each theorem at that entry.
-/

namespace Builtins.Float

open Sbpf

/-- The entry slot of `fminimum` in the harness program (`Generated/Entries.lean`). -/
def fminimumEntry : Nat := (Generated.entry "fminimum").getD 0

-- The extraction found the entry (otherwise `fminimumEntry` would be the `getD` default).
#guard (Generated.entry "fminimum").isSome

/-- The harness holds the code of `fminimum` at its entry. -/
theorem fminimum_contains : Contains Generated.program fminimumEntry Generated.Code.fminimum :=
  contains_of_chunks _ rfl (by decide) (by decide +kernel)

theorem fminimum_impl : Satisfies Generated.program fminimumEntry fminimumImplSpec :=
  fminimum_impl_at _ _ fminimum_contains

/-- `fminimum` meets `fminimumSpec`: layer 1 (`fminimum_impl`) and layer 2. -/
theorem fminimum_verified :
    Verified Generated.program fminimumEntry (fminimumSem.withBound fminimumSpec.cuBound) :=
  fminimum_verified_at _ _ fminimum_contains

/-- Every build of `fminimum` must meet `fminimumSem`: this one does (within the harness bound). -/
theorem fminimum_correct : Correct Generated.program fminimumEntry fminimumSem :=
  fminimum_correct_at _ _ fminimum_contains

theorem fminimum_cu_worst : Satisfies Generated.program fminimumEntry fminimumCuSpec :=
  fminimum_cu_worst_at _ _ fminimum_contains

/-- The post with the result plus one fails on the witness (its result is not a NaN). -/
theorem fminimum_not_wrong_post :
    ¬ Correct Generated.program fminimumEntry { fminimumSem with post := fminimumPostPlusOne } :=
  fminimum_not_wrong_post_at _ _ fminimum_contains

theorem fminimum_not_cu14 :
    ¬ Satisfies Generated.program fminimumEntry { fminimumSpec with cuBound := fun _ => 14 } :=
  fminimum_not_cu14_at _ _ fminimum_contains

end Builtins.Float
