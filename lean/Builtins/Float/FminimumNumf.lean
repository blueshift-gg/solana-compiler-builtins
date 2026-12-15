import Builtins.Float.FminimumNumf.General
import Builtins.Generated.Entries
import Builtins.LinkHarness

/-!
# `fminimum_numf` in the harness

The link of `fminimum_numf`'s proofs (`Builtins/Float/FminimumNumf/General.lean`, about any program that holds
its code) to the harness program: its entry (`Generated/Entries.lean`), that the harness holds
the code there (`fminimum_numf_contains`, decided on the bytes), and each theorem at that entry.
-/

namespace Builtins.Float

open Sbpf

/-- The entry slot of `fminimum_numf` in the harness program (`Generated/Entries.lean`). -/
def fminimumNumfEntry : Nat := (Generated.entry "fminimum_numf").getD 0

-- The extraction found the entry (otherwise `fminimumNumfEntry` would be the `getD` default).
#guard (Generated.entry "fminimum_numf").isSome

/-- The harness holds the code of `fminimum_numf` at its entry. -/
theorem fminimum_numf_contains : Contains Generated.program fminimumNumfEntry Generated.Code.fminimum_numf :=
  contains_of_chunks _ rfl (by decide) (by decide +kernel)

theorem fminimum_numf_impl : Satisfies Generated.program fminimumNumfEntry fminimumNumfImplSpec :=
  fminimum_numf_impl_at _ _ fminimum_numf_contains

/-- `fminimum_numf` meets `fminimumNumfSpec`: layer 1 (`fminimum_numf_impl`) and layer 2. -/
theorem fminimum_numf_verified :
    Verified Generated.program fminimumNumfEntry (fminimumNumfSem.withBound fminimumNumfSpec.cuBound) :=
  fminimum_numf_verified_at _ _ fminimum_numf_contains

/-- Every build of `fminimum_numf` must meet `fminimumNumfSem`: this one does (within the harness bound). -/
theorem fminimum_numf_correct : Correct Generated.program fminimumNumfEntry fminimumNumfSem :=
  fminimum_numf_correct_at _ _ fminimum_numf_contains

theorem fminimum_numf_cu_worst : Satisfies Generated.program fminimumNumfEntry fminimumNumfCuSpec :=
  fminimum_numf_cu_worst_at _ _ fminimum_numf_contains

/-- The post with the result plus one fails on the witness (its result is not a NaN). -/
theorem fminimum_numf_not_wrong_post :
    ¬ Correct Generated.program fminimumNumfEntry { fminimumNumfSem with post := fminimumNumfPostPlusOne } :=
  fminimum_numf_not_wrong_post_at _ _ fminimum_numf_contains

theorem fminimum_numf_not_cu16 :
    ¬ Satisfies Generated.program fminimumNumfEntry { fminimumNumfSpec with cuBound := fun _ => 16 } :=
  fminimum_numf_not_cu16_at _ _ fminimum_numf_contains

end Builtins.Float
