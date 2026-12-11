import Builtins.Float.Fixunssfti.General
import Builtins.Generated.Entries
import Builtins.LinkHarness

/-!
# `__fixunssfti` in the harness

The link of `__fixunssfti`'s proofs (`Builtins/Float/Fixunssfti/General.lean`, about any program that holds
its code) to the harness program: its entry (`Generated/Entries.lean`), that the harness holds
the code there (`fixunssfti_contains`, decided on the bytes), and each theorem at that entry.
-/

namespace Builtins.Float

open Sbpf

/-- The entry slot of `__fixunssfti` in the harness program (`Generated/Entries.lean`). -/
def fixunssftiEntry : Nat := (Generated.entry "fixunssfti").getD 0

-- The extraction found the entry (otherwise `fixunssftiEntry` would be the `getD` default).
#guard (Generated.entry "fixunssfti").isSome

/-- The harness holds the code of `__fixunssfti` at its entry. -/
theorem fixunssfti_contains : Contains Generated.program fixunssftiEntry Generated.Code.fixunssfti :=
  contains_of_chunks _ rfl (by decide) (by decide +kernel)

/-- Layer 1: the bytecode computes the transcription within 24 CUs. -/
theorem fixunssfti_impl : Satisfies Generated.program fixunssftiEntry fixunssftiImplSpec :=
  fixunssfti_impl_at _ _ fixunssfti_contains

theorem fixunssfti_cu_two : Satisfies Generated.program fixunssftiEntry fixunssftiCuSpec :=
  fixunssfti_cu_two_at _ _ fixunssfti_contains

/-- `__fixunssfti` meets `fixunssftiSpec`: `fixunssfti_impl` and `fixunssfti_eq`. -/
theorem fixunssfti_verified :
    Verified Generated.program fixunssftiEntry (fixunssftiSem.withBound fixunssftiSpec.cuBound) :=
  fixunssfti_verified_at _ _ fixunssfti_contains

/-- Every build of `__fixunssfti` must meet `fixunssftiSem`: this one does (within the
harness bound). -/
theorem fixunssfti_correct : Correct Generated.program fixunssftiEntry fixunssftiSem :=
  fixunssfti_correct_at _ _ fixunssfti_contains

theorem fixunssfti_not_wrong_post :
    ¬ Correct Generated.program fixunssftiEntry
      { fixunssftiSem with post := fixunssftiPostPlusOne } :=
  fixunssfti_not_wrong_post_at _ _ fixunssfti_contains

theorem fixunssfti_not_cu23 :
    ¬ Satisfies Generated.program fixunssftiEntry { fixunssftiSpec with cuBound := fun _ => 23 } :=
  fixunssfti_not_cu23_at _ _ fixunssfti_contains

end Builtins.Float
