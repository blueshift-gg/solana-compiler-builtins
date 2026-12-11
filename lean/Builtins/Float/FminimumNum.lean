import Builtins.Float.FminimumNum.General
import Builtins.Generated.Entries
import Builtins.LinkHarness

/-!
# `fminimum_num` in the harness

The link of `fminimum_num`'s proofs (`Builtins/Float/FminimumNum/General.lean`, about any program that holds
its code) to the harness program: its entry (`Generated/Entries.lean`), that the harness holds
the code there (`fminimum_num_contains`, decided on the bytes), and each theorem at that entry.
-/

namespace Builtins.Float

open Sbpf

/-- The entry slot of `fminimum_num` in the harness program (`Generated/Entries.lean`). -/
def fminimumNumEntry : Nat := (Generated.entry "fminimum_num").getD 0

-- The extraction found the entry (otherwise `fminimumNumEntry` would be the `getD` default).
#guard (Generated.entry "fminimum_num").isSome

/-- The harness holds the code of `fminimum_num` at its entry. -/
theorem fminimum_num_contains : Contains Generated.program fminimumNumEntry Generated.Code.fminimum_num :=
  contains_of_chunks _ rfl (by decide) (by decide +kernel)

theorem fminimum_num_impl : Satisfies Generated.program fminimumNumEntry fminimumNumImplSpec :=
  fminimum_num_impl_at _ _ fminimum_num_contains

/-- `fminimum_num` meets `fminimumNumSpec`: layer 1 (`fminimum_num_impl`) and layer 2. -/
theorem fminimum_num_verified :
    Verified Generated.program fminimumNumEntry (fminimumNumSem.withBound fminimumNumSpec.cuBound) :=
  fminimum_num_verified_at _ _ fminimum_num_contains

/-- Every build of `fminimum_num` must meet `fminimumNumSem`: this one does (within the harness bound). -/
theorem fminimum_num_correct : Correct Generated.program fminimumNumEntry fminimumNumSem :=
  fminimum_num_correct_at _ _ fminimum_num_contains

theorem fminimum_num_cu_worst : Satisfies Generated.program fminimumNumEntry fminimumNumCuSpec :=
  fminimum_num_cu_worst_at _ _ fminimum_num_contains

/-- The post with the result plus one fails on the witness (its result is not a NaN). -/
theorem fminimum_num_not_wrong_post :
    ¬ Correct Generated.program fminimumNumEntry { fminimumNumSem with post := fminimumNumPostPlusOne } :=
  fminimum_num_not_wrong_post_at _ _ fminimum_num_contains

theorem fminimum_num_not_cu14 :
    ¬ Satisfies Generated.program fminimumNumEntry { fminimumNumSpec with cuBound := fun _ => 14 } :=
  fminimum_num_not_cu14_at _ _ fminimum_num_contains

end Builtins.Float
