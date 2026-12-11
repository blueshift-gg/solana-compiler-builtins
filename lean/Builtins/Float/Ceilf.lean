import Builtins.Float.Ceilf.General
import Builtins.Generated.Entries
import Builtins.LinkHarness

/-!
# `ceilf` in the harness

The link of `ceilf`'s proofs (`Builtins/Float/Ceilf/General.lean`, about any program that holds
its code) to the harness program: its entry (`Generated/Entries.lean`), that the harness holds
the code there (`ceilf_contains`, decided on the bytes), and each theorem at that entry.
-/

namespace Builtins.Float

open Sbpf

/-- The entry slot of `ceilf` in the harness program (`Generated/Entries.lean`). -/
def ceilfEntry : Nat := (Generated.entry "ceilf").getD 0

-- The extraction found the entry (otherwise `ceilfEntry` would be the `getD` default).
#guard (Generated.entry "ceilf").isSome

/-- The harness holds the code of `ceilf` at its entry. -/
theorem ceilf_contains : Contains Generated.program ceilfEntry Generated.Code.ceilf :=
  contains_of_chunks _ rfl (by decide) (by decide +kernel)

theorem ceilf_impl : Satisfies Generated.program ceilfEntry ceilfImplSpec :=
  ceilf_impl_at _ _ ceilf_contains

/-- `ceilf` meets `ceilfSpec`: `ceilf_impl` and `ceilfImpl_eq`. -/
theorem ceilf_verified :
    Verified Generated.program ceilfEntry (ceilfSem.withBound ceilfSpec.cuBound) :=
  ceilf_verified_at _ _ ceilf_contains

/-- Every build of `ceilf` must meet `ceilfSem`: this one does (within the harness
bound). -/
theorem ceilf_correct : Correct Generated.program ceilfEntry ceilfSem :=
  ceilf_correct_at _ _ ceilf_contains

theorem ceilf_cu_worst : Satisfies Generated.program ceilfEntry ceilfCuSpec :=
  ceilf_cu_worst_at _ _ ceilf_contains

theorem ceilf_not_wrong_post :
    ¬ Correct Generated.program ceilfEntry { ceilfSem with post := ceilfPostPlusOne } :=
  ceilf_not_wrong_post_at _ _ ceilf_contains

theorem ceilf_not_cu17 :
    ¬ Satisfies Generated.program ceilfEntry { ceilfSpec with cuBound := fun _ => 17 } :=
  ceilf_not_cu17_at _ _ ceilf_contains

end Builtins.Float
