import Builtins.Float.Fixsfti.General
import Builtins.Generated.Entries
import Builtins.LinkHarness

/-!
# `__fixsfti` in the harness

The link of `__fixsfti`'s proofs (`Builtins/Float/Fixsfti/General.lean`, about any program that holds
its code) to the harness program: its entry (`Generated/Entries.lean`), that the harness holds
the code there (`fixsfti_contains`, decided on the bytes), and each theorem at that entry.
-/

namespace Builtins.Float

open Sbpf

/-- The entry slot of `__fixsfti` in the harness program (`Generated/Entries.lean`). -/
def fixsftiEntry : Nat := (Generated.entry "fixsfti").getD 0

-- The extraction found the entry (otherwise `fixsftiEntry` would be the `getD` default).
#guard (Generated.entry "fixsfti").isSome

/-- The harness holds the code of `__fixsfti` at its entry. -/
theorem fixsfti_contains : Contains Generated.program fixsftiEntry Generated.Code.fixsfti :=
  contains_of_chunks _ rfl (by decide) (by decide +kernel)

/-- Layer 1: the bytecode computes the transcription within 29 CUs. -/
theorem fixsfti_impl : Satisfies Generated.program fixsftiEntry fixsftiImplSpec :=
  fixsfti_impl_at _ _ fixsfti_contains

theorem fixsfti_cu_two : Satisfies Generated.program fixsftiEntry fixsftiCuSpec :=
  fixsfti_cu_two_at _ _ fixsfti_contains

/-- `__fixsfti` meets `fixsftiSpec`: `fixsfti_impl` and `fixsfti_eq`. -/
theorem fixsfti_verified :
    Verified Generated.program fixsftiEntry (fixsftiSem.withBound fixsftiSpec.cuBound) :=
  fixsfti_verified_at _ _ fixsfti_contains

/-- Every build of `__fixsfti` must meet `fixsftiSem`: this one does (within the harness
bound). -/
theorem fixsfti_correct : Correct Generated.program fixsftiEntry fixsftiSem :=
  fixsfti_correct_at _ _ fixsfti_contains

theorem fixsfti_not_wrong_post :
    ¬ Correct Generated.program fixsftiEntry { fixsftiSem with post := fixsftiPostPlusOne } :=
  fixsfti_not_wrong_post_at _ _ fixsfti_contains

theorem fixsfti_not_cu28 :
    ¬ Satisfies Generated.program fixsftiEntry { fixsftiSpec with cuBound := fun _ => 28 } :=
  fixsfti_not_cu28_at _ _ fixsfti_contains

end Builtins.Float
