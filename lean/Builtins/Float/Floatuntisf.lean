import Builtins.Float.Floatuntisf.General
import Builtins.Generated.Entries
import Builtins.LinkHarness

/-!
# `__floatuntisf` in the harness

The link of `__floatuntisf`'s proofs (`Builtins/Float/Floatuntisf/General.lean`, about any program that holds
its code) to the harness program: its entry (`Generated/Entries.lean`), that the harness holds
the code there (`floatuntisf_contains`, decided on the bytes), and each theorem at that entry.
-/

namespace Builtins.Float

open Sbpf

/-- The entry slot of `__floatuntisf` in the harness program (`Generated/Entries.lean`). -/
def floatuntisfEntry : Nat := (Generated.entry "floatuntisf").getD 0

-- The extraction found the entry (otherwise `floatuntisfEntry` would be the `getD` default).
#guard (Generated.entry "floatuntisf").isSome

/-- The harness holds the code of `__floatuntisf` at its entry. -/
theorem floatuntisf_contains : Contains Generated.program floatuntisfEntry Generated.Code.floatuntisf :=
  contains_of_chunks _ rfl (by decide) (by decide +kernel)

/-- Layer 1: the bytecode computes `ftiImpl` within 48 CUs. -/
theorem floatuntisf_impl : Satisfies Generated.program floatuntisfEntry floatuntisfImplSpec :=
  floatuntisf_impl_at _ _ floatuntisf_contains

theorem floatuntisf_verified :
    Verified Generated.program floatuntisfEntry (floatuntisfSem.withBound floatuntisfSpec.cuBound) :=
  floatuntisf_verified_at _ _ floatuntisf_contains

/-- Every build of `__floatuntisf` must meet `floatuntisfSem`: this one does. -/
theorem floatuntisf_correct : Correct Generated.program floatuntisfEntry floatuntisfSem :=
  floatuntisf_correct_at _ _ floatuntisf_contains

theorem floatuntisf_not_wrong_post :
    ¬ Correct Generated.program floatuntisfEntry
      { floatuntisfSem with post := floatuntisfPostPlusOne } :=
  floatuntisf_not_wrong_post_at _ _ floatuntisf_contains

theorem floatuntisf_not_cu47 :
    ¬ Satisfies Generated.program floatuntisfEntry { floatuntisfSpec with cuBound := fun _ => 47 } :=
  floatuntisf_not_cu47_at _ _ floatuntisf_contains

end Builtins.Float
