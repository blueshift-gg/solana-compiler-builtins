import Builtins.Float.Floatdisf.General
import Builtins.Generated.Entries
import Builtins.LinkHarness

/-!
# `__floatdisf` in the harness

The link of `__floatdisf`'s proofs (`Builtins/Float/Floatdisf/General.lean`, about any program that holds
its code) to the harness program: its entry (`Generated/Entries.lean`), that the harness holds
the code there (`floatdisf_contains`, decided on the bytes), and each theorem at that entry.
-/

namespace Builtins.Float

open Sbpf Ieee754

/-- The entry slot of `__floatdisf` in the harness program (`Generated/Entries.lean`). -/
def floatdisfEntry : Nat := (Generated.entry "floatdisf").getD 0

-- The extraction found the entry (otherwise `floatdisfEntry` would be the `getD` default).
#guard (Generated.entry "floatdisf").isSome

/-- The harness holds the code of `__floatdisf` at its entry. -/
theorem floatdisf_contains : Contains Generated.program floatdisfEntry Generated.Code.floatdisf :=
  contains_of_chunks _ rfl (by decide) (by decide +kernel)

/-- Layer 1: the bytecode computes `disfImpl` within 38 CUs. -/
theorem floatdisf_impl : Satisfies Generated.program floatdisfEntry floatdisfImplSpec :=
  floatdisf_impl_at _ _ floatdisf_contains

theorem floatdisf_verified :
    Verified Generated.program floatdisfEntry (floatdisfSem.withBound floatdisfSpec.cuBound) :=
  floatdisf_verified_at _ _ floatdisf_contains

/-- Every build of `__floatdisf` must meet `floatdisfSem`: this one does. -/
theorem floatdisf_correct : Correct Generated.program floatdisfEntry floatdisfSem :=
  floatdisf_correct_at _ _ floatdisf_contains

theorem floatdisf_not_wrong_post :
    ¬ Correct Generated.program floatdisfEntry
      { floatdisfSem with post := floatdisfPostPlusOne } :=
  floatdisf_not_wrong_post_at _ _ floatdisf_contains

/-- With 37 CUs the input `-2^31` (every step of the upper search shifts) runs out before
it returns. -/
theorem floatdisf_faults :
    (runRet Generated.program 300 (argState floatdisfEntry 37 0xffffffff80000000#64 0 0 0)).isFault =
      true :=
  floatdisf_faults_at _ _ floatdisf_contains

theorem floatdisf_not_cu37 :
    ¬ Satisfies Generated.program floatdisfEntry { floatdisfSpec with cuBound := fun _ => 37 } :=
  floatdisf_not_cu37_at _ _ floatdisf_contains

end Builtins.Float
