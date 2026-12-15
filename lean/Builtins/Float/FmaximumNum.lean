import Builtins.Float.FmaximumNum.General
import Builtins.Generated.Entries
import Builtins.LinkHarness

/-!
# `fmaximum_num` in the harness

The link of `fmaximum_num`'s proofs (`Builtins/Float/FmaximumNum/General.lean`, about any program that holds
its code) to the harness program: its entry (`Generated/Entries.lean`), that the harness holds
the code there (`fmaximum_num_contains`, decided on the bytes), and each theorem at that entry.
-/

namespace Builtins.Float

open Sbpf

/-- The entry slot of `fmaximum_num` in the harness program (`Generated/Entries.lean`). -/
def fmaximumNumEntry : Nat := (Generated.entry "fmaximum_num").getD 0

-- The extraction found the entry (otherwise `fmaximumNumEntry` would be the `getD` default).
#guard (Generated.entry "fmaximum_num").isSome

/-- The harness holds the code of `fmaximum_num` at its entry. -/
theorem fmaximum_num_contains : Contains Generated.program fmaximumNumEntry Generated.Code.fmaximum_num :=
  contains_of_chunks _ rfl (by decide) (by decide +kernel)

theorem fmaximum_num_impl : Satisfies Generated.program fmaximumNumEntry fmaximumNumImplSpec :=
  fmaximum_num_impl_at _ _ fmaximum_num_contains

/-- `fmaximum_num` meets `fmaximumNumSpec`: layer 1 (`fmaximum_num_impl`) and layer 2. -/
theorem fmaximum_num_verified :
    Verified Generated.program fmaximumNumEntry (fmaximumNumSem.withBound fmaximumNumSpec.cuBound) :=
  fmaximum_num_verified_at _ _ fmaximum_num_contains

/-- Every build of `fmaximum_num` must meet `fmaximumNumSem`: this one does (within the harness bound). -/
theorem fmaximum_num_correct : Correct Generated.program fmaximumNumEntry fmaximumNumSem :=
  fmaximum_num_correct_at _ _ fmaximum_num_contains

theorem fmaximum_num_cu_worst : Satisfies Generated.program fmaximumNumEntry fmaximumNumCuSpec :=
  fmaximum_num_cu_worst_at _ _ fmaximum_num_contains

/-- The post with the result plus one fails on the witness (its result is not a NaN). -/
theorem fmaximum_num_not_wrong_post :
    ¬ Correct Generated.program fmaximumNumEntry { fmaximumNumSem with post := fmaximumNumPostPlusOne } :=
  fmaximum_num_not_wrong_post_at _ _ fmaximum_num_contains

theorem fmaximum_num_not_cu14 :
    ¬ Satisfies Generated.program fmaximumNumEntry { fmaximumNumSpec with cuBound := fun _ => 14 } :=
  fmaximum_num_not_cu14_at _ _ fmaximum_num_contains

end Builtins.Float
