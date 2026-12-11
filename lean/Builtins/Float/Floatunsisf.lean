import Builtins.Float.Floatunsisf.General
import Builtins.Generated.Entries
import Builtins.LinkHarness

/-!
# `__floatunsisf` in the harness

The link of `__floatunsisf`'s proofs (`Builtins/Float/Floatunsisf/General.lean`, about any program that holds
its code) to the harness program: its entry (`Generated/Entries.lean`), that the harness holds
the code there (`floatunsisf_contains`, decided on the bytes), and each theorem at that entry.
-/

namespace Builtins.Float

open Sbpf Ieee754

/-- The entry slot of `__floatunsisf` in the harness program (`Generated/Entries.lean`). -/
def floatunsisfEntry : Nat := (Generated.entry "floatunsisf").getD 0

-- The extraction found the entry (otherwise `floatunsisfEntry` would be the `getD` default).
#guard (Generated.entry "floatunsisf").isSome

/-- The harness holds the code of `__floatunsisf` at its entry. -/
theorem floatunsisf_contains : Contains Generated.program floatunsisfEntry Generated.Code.floatunsisf :=
  contains_of_chunks _ rfl (by decide) (by decide +kernel)

/-- Layer 1: the bytecode computes `unsisfImpl` within 29 CUs. -/
theorem floatunsisf_impl : Satisfies Generated.program floatunsisfEntry floatunsisfImplSpec :=
  floatunsisf_impl_at _ _ floatunsisf_contains

theorem floatunsisf_verified :
    Verified Generated.program floatunsisfEntry (floatunsisfSem.withBound floatunsisfSpec.cuBound) :=
  floatunsisf_verified_at _ _ floatunsisf_contains

/-- Every build of `__floatunsisf` must meet `floatunsisfSem`: this one does. -/
theorem floatunsisf_correct : Correct Generated.program floatunsisfEntry floatunsisfSem :=
  floatunsisf_correct_at _ _ floatunsisf_contains

theorem floatunsisf_not_wrong_post :
    ¬ Correct Generated.program floatunsisfEntry
      { floatunsisfSem with post := floatunsisfPostPlusOne } :=
  floatunsisf_not_wrong_post_at _ _ floatunsisf_contains

/-- With 28 CUs the input `1` (every step shifts) runs out before it returns. -/
theorem floatunsisf_faults :
    (runRet Generated.program 300 (argState floatunsisfEntry 28 1#64 0 0 0)).isFault = true :=
  floatunsisf_faults_at _ _ floatunsisf_contains

theorem floatunsisf_not_cu28 :
    ¬ Satisfies Generated.program floatunsisfEntry { floatunsisfSpec with cuBound := fun _ => 28 } :=
  floatunsisf_not_cu28_at _ _ floatunsisf_contains

end Builtins.Float
