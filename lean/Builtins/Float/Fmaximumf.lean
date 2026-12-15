import Builtins.Float.Fmaximumf.General
import Builtins.Generated.Entries
import Builtins.LinkHarness

/-!
# `fmaximumf` in the harness

The link of `fmaximumf`'s proofs (`Builtins/Float/Fmaximumf/General.lean`, about any program that holds
its code) to the harness program: its entry (`Generated/Entries.lean`), that the harness holds
the code there (`fmaximumf_contains`, decided on the bytes), and each theorem at that entry.
-/

namespace Builtins.Float

open Sbpf

/-- The entry slot of `fmaximumf` in the harness program (`Generated/Entries.lean`). -/
def fmaximumfEntry : Nat := (Generated.entry "fmaximumf").getD 0

-- The extraction found the entry (otherwise `fmaximumfEntry` would be the `getD` default).
#guard (Generated.entry "fmaximumf").isSome

/-- The harness holds the code of `fmaximumf` at its entry. -/
theorem fmaximumf_contains : Contains Generated.program fmaximumfEntry Generated.Code.fmaximumf :=
  contains_of_chunks _ rfl (by decide) (by decide +kernel)

theorem fmaximumf_impl : Satisfies Generated.program fmaximumfEntry fmaximumfImplSpec :=
  fmaximumf_impl_at _ _ fmaximumf_contains

/-- `fmaximumf` meets `fmaximumfSpec`: layer 1 (`fmaximumf_impl`) and layer 2. -/
theorem fmaximumf_verified :
    Verified Generated.program fmaximumfEntry (fmaximumfSem.withBound fmaximumfSpec.cuBound) :=
  fmaximumf_verified_at _ _ fmaximumf_contains

/-- Every build of `fmaximumf` must meet `fmaximumfSem`: this one does (within the harness bound). -/
theorem fmaximumf_correct : Correct Generated.program fmaximumfEntry fmaximumfSem :=
  fmaximumf_correct_at _ _ fmaximumf_contains

theorem fmaximumf_cu_worst : Satisfies Generated.program fmaximumfEntry fmaximumfCuSpec :=
  fmaximumf_cu_worst_at _ _ fmaximumf_contains

/-- The post with the result plus one fails on the witness (its result is not a NaN). -/
theorem fmaximumf_not_wrong_post :
    ¬ Correct Generated.program fmaximumfEntry { fmaximumfSem with post := fmaximumfPostPlusOne } :=
  fmaximumf_not_wrong_post_at _ _ fmaximumf_contains

theorem fmaximumf_not_cu16 :
    ¬ Satisfies Generated.program fmaximumfEntry { fmaximumfSpec with cuBound := fun _ => 16 } :=
  fmaximumf_not_cu16_at _ _ fmaximumf_contains

end Builtins.Float
