import Builtins.Float.Fminimumf.General
import Builtins.Generated.Entries
import Builtins.LinkHarness

/-!
# `fminimumf` in the harness

The link of `fminimumf`'s proofs (`Builtins/Float/Fminimumf/General.lean`, about any program that holds
its code) to the harness program: its entry (`Generated/Entries.lean`), that the harness holds
the code there (`fminimumf_contains`, decided on the bytes), and each theorem at that entry.
-/

namespace Builtins.Float

open Sbpf

/-- The entry slot of `fminimumf` in the harness program (`Generated/Entries.lean`). -/
def fminimumfEntry : Nat := (Generated.entry "fminimumf").getD 0

-- The extraction found the entry (otherwise `fminimumfEntry` would be the `getD` default).
#guard (Generated.entry "fminimumf").isSome

/-- The harness holds the code of `fminimumf` at its entry. -/
theorem fminimumf_contains : Contains Generated.program fminimumfEntry Generated.Code.fminimumf :=
  contains_of_chunks _ rfl (by decide) (by decide +kernel)

theorem fminimumf_impl : Satisfies Generated.program fminimumfEntry fminimumfImplSpec :=
  fminimumf_impl_at _ _ fminimumf_contains

/-- `fminimumf` meets `fminimumfSpec`: layer 1 (`fminimumf_impl`) and layer 2. -/
theorem fminimumf_verified :
    Verified Generated.program fminimumfEntry (fminimumfSem.withBound fminimumfSpec.cuBound) :=
  fminimumf_verified_at _ _ fminimumf_contains

/-- Every build of `fminimumf` must meet `fminimumfSem`: this one does (within the harness bound). -/
theorem fminimumf_correct : Correct Generated.program fminimumfEntry fminimumfSem :=
  fminimumf_correct_at _ _ fminimumf_contains

theorem fminimumf_cu_worst : Satisfies Generated.program fminimumfEntry fminimumfCuSpec :=
  fminimumf_cu_worst_at _ _ fminimumf_contains

/-- The post with the result plus one fails on the witness (its result is not a NaN). -/
theorem fminimumf_not_wrong_post :
    ¬ Correct Generated.program fminimumfEntry { fminimumfSem with post := fminimumfPostPlusOne } :=
  fminimumf_not_wrong_post_at _ _ fminimumf_contains

theorem fminimumf_not_cu16 :
    ¬ Satisfies Generated.program fminimumfEntry { fminimumfSpec with cuBound := fun _ => 16 } :=
  fminimumf_not_cu16_at _ _ fminimumf_contains

end Builtins.Float
