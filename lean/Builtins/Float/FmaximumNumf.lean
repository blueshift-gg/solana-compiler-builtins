import Builtins.Float.FmaximumNumf.General
import Builtins.Generated.Entries
import Builtins.LinkHarness

/-!
# `fmaximum_numf` in the harness

The link of `fmaximum_numf`'s proofs (`Builtins/Float/FmaximumNumf/General.lean`, about any program that holds
its code) to the harness program: its entry (`Generated/Entries.lean`), that the harness holds
the code there (`fmaximum_numf_contains`, decided on the bytes), and each theorem at that entry.
-/

namespace Builtins.Float

open Sbpf

/-- The entry slot of `fmaximum_numf` in the harness program (`Generated/Entries.lean`). -/
def fmaximumNumfEntry : Nat := (Generated.entry "fmaximum_numf").getD 0

-- The extraction found the entry (otherwise `fmaximumNumfEntry` would be the `getD` default).
#guard (Generated.entry "fmaximum_numf").isSome

/-- The harness holds the code of `fmaximum_numf` at its entry. -/
theorem fmaximum_numf_contains : Contains Generated.program fmaximumNumfEntry Generated.Code.fmaximum_numf :=
  contains_of_chunks _ rfl (by decide) (by decide +kernel)

theorem fmaximum_numf_impl : Satisfies Generated.program fmaximumNumfEntry fmaximumNumfImplSpec :=
  fmaximum_numf_impl_at _ _ fmaximum_numf_contains

/-- `fmaximum_numf` meets `fmaximumNumfSpec`: layer 1 (`fmaximum_numf_impl`) and layer 2. -/
theorem fmaximum_numf_verified :
    Verified Generated.program fmaximumNumfEntry (fmaximumNumfSem.withBound fmaximumNumfSpec.cuBound) :=
  fmaximum_numf_verified_at _ _ fmaximum_numf_contains

/-- Every build of `fmaximum_numf` must meet `fmaximumNumfSem`: this one does (within the harness bound). -/
theorem fmaximum_numf_correct : Correct Generated.program fmaximumNumfEntry fmaximumNumfSem :=
  fmaximum_numf_correct_at _ _ fmaximum_numf_contains

theorem fmaximum_numf_cu_worst : Satisfies Generated.program fmaximumNumfEntry fmaximumNumfCuSpec :=
  fmaximum_numf_cu_worst_at _ _ fmaximum_numf_contains

/-- The post with the result plus one fails on the witness (its result is not a NaN). -/
theorem fmaximum_numf_not_wrong_post :
    ¬ Correct Generated.program fmaximumNumfEntry { fmaximumNumfSem with post := fmaximumNumfPostPlusOne } :=
  fmaximum_numf_not_wrong_post_at _ _ fmaximum_numf_contains

theorem fmaximum_numf_not_cu16 :
    ¬ Satisfies Generated.program fmaximumNumfEntry { fmaximumNumfSpec with cuBound := fun _ => 16 } :=
  fmaximum_numf_not_cu16_at _ _ fmaximum_numf_contains

end Builtins.Float
