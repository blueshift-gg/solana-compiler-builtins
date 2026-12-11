import Builtins.Float.Fmaximum.General
import Builtins.Generated.Entries
import Builtins.LinkHarness

/-!
# `fmaximum` in the harness

The link of `fmaximum`'s proofs (`Builtins/Float/Fmaximum/General.lean`, about any program that holds
its code) to the harness program: its entry (`Generated/Entries.lean`), that the harness holds
the code there (`fmaximum_contains`, decided on the bytes), and each theorem at that entry.
-/

namespace Builtins.Float

open Sbpf

/-- The entry slot of `fmaximum` in the harness program (`Generated/Entries.lean`). -/
def fmaximumEntry : Nat := (Generated.entry "fmaximum").getD 0

-- The extraction found the entry (otherwise `fmaximumEntry` would be the `getD` default).
#guard (Generated.entry "fmaximum").isSome

/-- The harness holds the code of `fmaximum` at its entry. -/
theorem fmaximum_contains : Contains Generated.program fmaximumEntry Generated.Code.fmaximum :=
  contains_of_chunks _ rfl (by decide) (by decide +kernel)

theorem fmaximum_impl : Satisfies Generated.program fmaximumEntry fmaximumImplSpec :=
  fmaximum_impl_at _ _ fmaximum_contains

/-- `fmaximum` meets `fmaximumSpec`: layer 1 (`fmaximum_impl`) and layer 2. -/
theorem fmaximum_verified :
    Verified Generated.program fmaximumEntry (fmaximumSem.withBound fmaximumSpec.cuBound) :=
  fmaximum_verified_at _ _ fmaximum_contains

/-- Every build of `fmaximum` must meet `fmaximumSem`: this one does (within the harness bound). -/
theorem fmaximum_correct : Correct Generated.program fmaximumEntry fmaximumSem :=
  fmaximum_correct_at _ _ fmaximum_contains

theorem fmaximum_cu_worst : Satisfies Generated.program fmaximumEntry fmaximumCuSpec :=
  fmaximum_cu_worst_at _ _ fmaximum_contains

/-- The post with the result plus one fails on the witness (its result is not a NaN). -/
theorem fmaximum_not_wrong_post :
    ¬ Correct Generated.program fmaximumEntry { fmaximumSem with post := fmaximumPostPlusOne } :=
  fmaximum_not_wrong_post_at _ _ fmaximum_contains

theorem fmaximum_not_cu14 :
    ¬ Satisfies Generated.program fmaximumEntry { fmaximumSpec with cuBound := fun _ => 14 } :=
  fmaximum_not_cu14_at _ _ fmaximum_contains

end Builtins.Float
