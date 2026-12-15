import Builtins.Float.Floatsisf.General
import Builtins.Generated.Entries
import Builtins.LinkHarness

/-!
# `__floatsisf` in the harness

The link of `__floatsisf`'s proofs (`Builtins/Float/Floatsisf/General.lean`, about any program that holds
its code) to the harness program: its entry (`Generated/Entries.lean`), that the harness holds
the code there (`floatsisf_contains`, decided on the bytes), and each theorem at that entry.
-/

namespace Builtins.Float

open Sbpf Ieee754

/-- The entry slot of `__floatsisf` in the harness program (`Generated/Entries.lean`). -/
def floatsisfEntry : Nat := (Generated.entry "floatsisf").getD 0

-- The extraction found the entry (otherwise `floatsisfEntry` would be the `getD` default).
#guard (Generated.entry "floatsisf").isSome

/-- The harness holds the code of `__floatsisf` at its entry. -/
theorem floatsisf_contains : Contains Generated.program floatsisfEntry Generated.Code.floatsisf :=
  contains_of_chunks _ rfl (by decide) (by decide +kernel)

/-- Layer 1: the bytecode computes `sisfImpl` within 33 CUs. -/
theorem floatsisf_impl : Satisfies Generated.program floatsisfEntry floatsisfImplSpec :=
  floatsisf_impl_at _ _ floatsisf_contains

theorem floatsisf_verified :
    Verified Generated.program floatsisfEntry (floatsisfSem.withBound floatsisfSpec.cuBound) :=
  floatsisf_verified_at _ _ floatsisf_contains

/-- Every build of `__floatsisf` must meet `floatsisfSem`: this one does. -/
theorem floatsisf_correct : Correct Generated.program floatsisfEntry floatsisfSem :=
  floatsisf_correct_at _ _ floatsisf_contains

theorem floatsisf_not_wrong_post :
    ¬ Correct Generated.program floatsisfEntry
      { floatsisfSem with post := floatsisfPostPlusOne } :=
  floatsisf_not_wrong_post_at _ _ floatsisf_contains

/-- With 32 CUs the input `1` (every step shifts) runs out before it returns. -/
theorem floatsisf_faults :
    (runRet Generated.program 300 (argState floatsisfEntry 32 1#64 0 0 0)).isFault = true :=
  floatsisf_faults_at _ _ floatsisf_contains

theorem floatsisf_not_cu32 :
    ¬ Satisfies Generated.program floatsisfEntry { floatsisfSpec with cuBound := fun _ => 32 } :=
  floatsisf_not_cu32_at _ _ floatsisf_contains

end Builtins.Float
