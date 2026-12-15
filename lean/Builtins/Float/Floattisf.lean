import Builtins.Float.Floattisf.General
import Builtins.Generated.Entries
import Builtins.LinkHarness

/-!
# `__floattisf` in the harness

The link of `__floattisf`'s proofs (`Builtins/Float/Floattisf/General.lean`, about any program that holds
its code) to the harness program: its entry (`Generated/Entries.lean`), that the harness holds
the code there (`floattisf_contains`, decided on the bytes), and each theorem at that entry.
-/

namespace Builtins.Float

open Sbpf

/-- The entry slot of `__floattisf` in the harness program (`Generated/Entries.lean`). -/
def floattisfEntry : Nat := (Generated.entry "floattisf").getD 0

-- The extraction found the entry (otherwise `floattisfEntry` would be the `getD` default).
#guard (Generated.entry "floattisf").isSome

/-- The harness holds the code of `__floattisf` at its entry. -/
theorem floattisf_contains : Contains Generated.program floattisfEntry Generated.Code.floattisf :=
  contains_of_chunks _ rfl (by decide) (by decide +kernel)

/-- Layer 1: the bytecode computes `ftiSigned32` within 59 CUs. -/
theorem floattisf_impl : Satisfies Generated.program floattisfEntry floattisfImplSpec :=
  floattisf_impl_at _ _ floattisf_contains

theorem floattisf_verified :
    Verified Generated.program floattisfEntry (floattisfSem.withBound floattisfSpec.cuBound) :=
  floattisf_verified_at _ _ floattisf_contains

/-- Every build of `__floattisf` must meet `floattisfSem`: this one does. -/
theorem floattisf_correct : Correct Generated.program floattisfEntry floattisfSem :=
  floattisf_correct_at _ _ floattisf_contains

theorem floattisf_not_wrong_post :
    ¬ Correct Generated.program floattisfEntry
      { floattisfSem with post := floattisfPostPlusOne } :=
  floattisf_not_wrong_post_at _ _ floattisf_contains

theorem floattisf_not_cu58 :
    ¬ Satisfies Generated.program floattisfEntry { floattisfSpec with cuBound := fun _ => 58 } :=
  floattisf_not_cu58_at _ _ floattisf_contains

end Builtins.Float
