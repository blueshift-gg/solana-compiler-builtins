import Builtins.Float.Floatundisf.General
import Builtins.Generated.Entries
import Builtins.LinkHarness

/-!
# `__floatundisf` in the harness

The link of `__floatundisf`'s proofs (`Builtins/Float/Floatundisf/General.lean`, about any program that holds
its code) to the harness program: its entry (`Generated/Entries.lean`), that the harness holds
the code there (`floatundisf_contains`, decided on the bytes), and each theorem at that entry.
-/

namespace Builtins.Float

open Sbpf Ieee754

/-- The entry slot of `__floatundisf` in the harness program (`Generated/Entries.lean`). -/
def floatundisfEntry : Nat := (Generated.entry "floatundisf").getD 0

-- The extraction found the entry (otherwise `floatundisfEntry` would be the `getD` default).
#guard (Generated.entry "floatundisf").isSome

/-- The harness holds the code of `__floatundisf` at its entry. -/
theorem floatundisf_contains : Contains Generated.program floatundisfEntry Generated.Code.floatundisf :=
  contains_of_chunks _ rfl (by decide) (by decide +kernel)

/-- Layer 1: the bytecode computes `undisfImpl` within 34 CUs. -/
theorem floatundisf_impl : Satisfies Generated.program floatundisfEntry floatundisfImplSpec :=
  floatundisf_impl_at _ _ floatundisf_contains

theorem floatundisf_verified :
    Verified Generated.program floatundisfEntry (floatundisfSem.withBound floatundisfSpec.cuBound) :=
  floatundisf_verified_at _ _ floatundisf_contains

/-- Every build of `__floatundisf` must meet `floatundisfSem`: this one does. -/
theorem floatundisf_correct : Correct Generated.program floatundisfEntry floatundisfSem :=
  floatundisf_correct_at _ _ floatundisf_contains

theorem floatundisf_not_wrong_post :
    ¬ Correct Generated.program floatundisfEntry
      { floatundisfSem with post := floatundisfPostPlusOne } :=
  floatundisf_not_wrong_post_at _ _ floatundisf_contains

/-- With 33 CUs the input `2^31` (every step of the upper search shifts) runs out before
it returns. -/
theorem floatundisf_faults :
    (runRet Generated.program 300 (argState floatundisfEntry 33 0x80000000#64 0 0 0)).isFault =
      true :=
  floatundisf_faults_at _ _ floatundisf_contains

theorem floatundisf_not_cu33 :
    ¬ Satisfies Generated.program floatundisfEntry { floatundisfSpec with cuBound := fun _ => 33 } :=
  floatundisf_not_cu33_at _ _ floatundisf_contains

end Builtins.Float
