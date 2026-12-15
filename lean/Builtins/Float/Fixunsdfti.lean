import Builtins.Float.Fixunsdfti.General
import Builtins.Generated.Entries
import Builtins.LinkHarness

/-!
# `__fixunsdfti` in the harness

The link of `__fixunsdfti`'s proofs (`Builtins/Float/Fixunsdfti/General.lean`, about any program that holds
its code) to the harness program: its entry (`Generated/Entries.lean`), that the harness holds
the code there (`fixunsdfti_contains`, decided on the bytes), and each theorem at that entry.
-/

namespace Builtins.Float

open Sbpf

/-- The entry slot of `__fixunsdfti` in the harness program (`Generated/Entries.lean`). -/
def fixunsdftiEntry : Nat := (Generated.entry "fixunsdfti").getD 0

-- The extraction found the entry (otherwise `fixunsdftiEntry` would be the `getD` default).
#guard (Generated.entry "fixunsdfti").isSome

/-- The harness holds the code of `__fixunsdfti` at its entry. -/
theorem fixunsdfti_contains : Contains Generated.program fixunsdftiEntry Generated.Code.fixunsdfti :=
  contains_of_chunks _ rfl (by decide) (by decide +kernel)

/-- Layer 1: the bytecode computes the transcription within 18 CUs. -/
theorem fixunsdfti_impl : Satisfies Generated.program fixunsdftiEntry fixunsdftiImplSpec :=
  fixunsdfti_impl_at _ _ fixunsdfti_contains

theorem fixunsdfti_cu_two : Satisfies Generated.program fixunsdftiEntry fixunsdftiCuSpec :=
  fixunsdfti_cu_two_at _ _ fixunsdfti_contains

/-- `__fixunsdfti` meets `fixunsdftiSpec`: `fixunsdfti_impl` and `fixunsdfti_eq`. -/
theorem fixunsdfti_verified :
    Verified Generated.program fixunsdftiEntry (fixunsdftiSem.withBound fixunsdftiSpec.cuBound) :=
  fixunsdfti_verified_at _ _ fixunsdfti_contains

/-- Every build of `__fixunsdfti` must meet `fixunsdftiSem`: this one does (within the
harness bound). -/
theorem fixunsdfti_correct : Correct Generated.program fixunsdftiEntry fixunsdftiSem :=
  fixunsdfti_correct_at _ _ fixunsdfti_contains

theorem fixunsdfti_not_wrong_post :
    ¬ Correct Generated.program fixunsdftiEntry
      { fixunsdftiSem with post := fixunsdftiPostPlusOne } :=
  fixunsdfti_not_wrong_post_at _ _ fixunsdfti_contains

theorem fixunsdfti_not_cu17 :
    ¬ Satisfies Generated.program fixunsdftiEntry { fixunsdftiSpec with cuBound := fun _ => 17 } :=
  fixunsdfti_not_cu17_at _ _ fixunsdfti_contains

end Builtins.Float
