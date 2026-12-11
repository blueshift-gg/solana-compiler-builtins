import Builtins.Float.Fixdfti.General
import Builtins.Generated.Entries
import Builtins.LinkHarness

/-!
# `__fixdfti` in the harness

The link of `__fixdfti`'s proofs (`Builtins/Float/Fixdfti/General.lean`, about any program that holds
its code) to the harness program: its entry (`Generated/Entries.lean`), that the harness holds
the code there (`fixdfti_contains`, decided on the bytes), and each theorem at that entry.
-/

namespace Builtins.Float

open Sbpf

/-- The entry slot of `__fixdfti` in the harness program (`Generated/Entries.lean`). -/
def fixdftiEntry : Nat := (Generated.entry "fixdfti").getD 0

-- The extraction found the entry (otherwise `fixdftiEntry` would be the `getD` default).
#guard (Generated.entry "fixdfti").isSome

/-- The harness holds the code of `__fixdfti` at its entry. -/
theorem fixdfti_contains : Contains Generated.program fixdftiEntry Generated.Code.fixdfti :=
  contains_of_chunks _ rfl (by decide) (by decide +kernel)

/-- Layer 1: the bytecode computes the transcription within 26 CUs. -/
theorem fixdfti_impl : Satisfies Generated.program fixdftiEntry fixdftiImplSpec :=
  fixdfti_impl_at _ _ fixdfti_contains

theorem fixdfti_cu_two : Satisfies Generated.program fixdftiEntry fixdftiCuSpec :=
  fixdfti_cu_two_at _ _ fixdfti_contains

/-- `__fixdfti` meets `fixdftiSpec`: `fixdfti_impl` and `fixdfti_eq`. -/
theorem fixdfti_verified :
    Verified Generated.program fixdftiEntry (fixdftiSem.withBound fixdftiSpec.cuBound) :=
  fixdfti_verified_at _ _ fixdfti_contains

/-- Every build of `__fixdfti` must meet `fixdftiSem`: this one does (within the harness
bound). -/
theorem fixdfti_correct : Correct Generated.program fixdftiEntry fixdftiSem :=
  fixdfti_correct_at _ _ fixdfti_contains

theorem fixdfti_not_wrong_post :
    ¬ Correct Generated.program fixdftiEntry { fixdftiSem with post := fixdftiPostPlusOne } :=
  fixdfti_not_wrong_post_at _ _ fixdfti_contains

theorem fixdfti_not_cu25 :
    ¬ Satisfies Generated.program fixdftiEntry { fixdftiSpec with cuBound := fun _ => 25 } :=
  fixdfti_not_cu25_at _ _ fixdfti_contains

end Builtins.Float
