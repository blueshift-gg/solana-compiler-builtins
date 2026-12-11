import Builtins.Float.Floorf.General
import Builtins.Generated.Entries
import Builtins.LinkHarness

/-!
# `floorf` in the harness

The link of `floorf`'s proofs (`Builtins/Float/Floorf/General.lean`, about any program that holds
its code) to the harness program: its entry (`Generated/Entries.lean`), that the harness holds
the code there (`floorf_contains`, decided on the bytes), and each theorem at that entry.
-/

namespace Builtins.Float

open Sbpf

/-- The entry slot of `floorf` in the harness program (`Generated/Entries.lean`). -/
def floorfEntry : Nat := (Generated.entry "floorf").getD 0

-- The extraction found the entry (otherwise `floorfEntry` would be the `getD` default).
#guard (Generated.entry "floorf").isSome

/-- The harness holds the code of `floorf` at its entry. -/
theorem floorf_contains : Contains Generated.program floorfEntry Generated.Code.floorf :=
  contains_of_chunks _ rfl (by decide) (by decide +kernel)

theorem floorf_impl : Satisfies Generated.program floorfEntry floorfImplSpec :=
  floorf_impl_at _ _ floorf_contains

/-- `floorf` meets `floorfSpec`: `floorf_impl` and `floorfImpl_eq`. -/
theorem floorf_verified :
    Verified Generated.program floorfEntry (floorfSem.withBound floorfSpec.cuBound) :=
  floorf_verified_at _ _ floorf_contains

/-- Every build of `floorf` must meet `floorfSem`: this one does (within the harness
bound). -/
theorem floorf_correct : Correct Generated.program floorfEntry floorfSem :=
  floorf_correct_at _ _ floorf_contains

theorem floorf_cu_worst : Satisfies Generated.program floorfEntry floorfCuSpec :=
  floorf_cu_worst_at _ _ floorf_contains

theorem floorf_not_wrong_post :
    ¬ Correct Generated.program floorfEntry { floorfSem with post := floorfPostPlusOne } :=
  floorf_not_wrong_post_at _ _ floorf_contains

theorem floorf_not_cu18 :
    ¬ Satisfies Generated.program floorfEntry { floorfSpec with cuBound := fun _ => 18 } :=
  floorf_not_cu18_at _ _ floorf_contains

end Builtins.Float
