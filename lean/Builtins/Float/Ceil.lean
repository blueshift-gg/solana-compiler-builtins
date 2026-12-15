import Builtins.Float.Ceil.General
import Builtins.Generated.Entries
import Builtins.LinkHarness

/-!
# `ceil` in the harness

The link of `ceil`'s proofs (`Builtins/Float/Ceil/General.lean`, about any program that holds
its code) to the harness program: its entry (`Generated/Entries.lean`), that the harness holds
the code there (`ceil_contains`, decided on the bytes), and each theorem at that entry.
-/

namespace Builtins.Float

open Sbpf

/-- The entry slot of `ceil` in the harness program (`Generated/Entries.lean`). -/
def ceilEntry : Nat := (Generated.entry "ceil").getD 0

-- The extraction found the entry (otherwise `ceilEntry` would be the `getD` default).
#guard (Generated.entry "ceil").isSome

/-- The harness holds the code of `ceil` at its entry. -/
theorem ceil_contains : Contains Generated.program ceilEntry Generated.Code.ceil :=
  contains_of_chunks _ rfl (by decide) (by decide +kernel)

theorem ceil_impl : Satisfies Generated.program ceilEntry ceilImplSpec :=
  ceil_impl_at _ _ ceil_contains

/-- `ceil` meets `ceilSpec`: `ceil_impl` and `ceilImpl_eq`. -/
theorem ceil_verified : Verified Generated.program ceilEntry (ceilSem.withBound ceilSpec.cuBound) :=
  ceil_verified_at _ _ ceil_contains

/-- Every build of `ceil` must meet `ceilSem`: this one does (within the harness bound). -/
theorem ceil_correct : Correct Generated.program ceilEntry ceilSem :=
  ceil_correct_at _ _ ceil_contains

theorem ceil_cu_worst : Satisfies Generated.program ceilEntry ceilCuSpec :=
  ceil_cu_worst_at _ _ ceil_contains

theorem ceil_not_wrong_post :
    ¬ Correct Generated.program ceilEntry { ceilSem with post := ceilPostPlusOne } :=
  ceil_not_wrong_post_at _ _ ceil_contains

theorem ceil_not_cu15 :
    ¬ Satisfies Generated.program ceilEntry { ceilSpec with cuBound := fun _ => 15 } :=
  ceil_not_cu15_at _ _ ceil_contains

end Builtins.Float
