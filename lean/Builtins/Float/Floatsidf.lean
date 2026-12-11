import Builtins.Float.Floatsidf.General
import Builtins.Generated.Entries
import Builtins.LinkHarness

/-!
# `__floatsidf` in the harness

The link of `__floatsidf`'s proofs (`Builtins/Float/Floatsidf/General.lean`, about any program that holds
its code) to the harness program: its entry (`Generated/Entries.lean`), that the harness holds
the code there (`floatsidf_contains`, decided on the bytes), and each theorem at that entry.
-/

namespace Builtins.Float

open Sbpf Ieee754.Binary64

/-- The entry slot of `__floatsidf` in the harness program (`Generated/Entries.lean`). -/
def floatsidfEntry : Nat := (Generated.entry "floatsidf").getD 0

-- The extraction found the entry (otherwise `floatsidfEntry` would be the `getD` default).
#guard (Generated.entry "floatsidf").isSome

/-- The harness holds the code of `__floatsidf` at its entry. -/
theorem floatsidf_contains : Contains Generated.program floatsidfEntry Generated.Code.floatsidf :=
  contains_of_chunks _ rfl (by decide) (by decide +kernel)

/-- Layer 1: the bytecode computes `sidfImpl` within 29 CUs. -/
theorem floatsidf_impl : Satisfies Generated.program floatsidfEntry floatsidfImplSpec :=
  floatsidf_impl_at _ _ floatsidf_contains

theorem floatsidf_verified :
    Verified Generated.program floatsidfEntry (floatsidfSem.withBound floatsidfSpec.cuBound) :=
  floatsidf_verified_at _ _ floatsidf_contains

/-- Every build of `__floatsidf` must meet `floatsidfSem`: this one does. -/
theorem floatsidf_correct : Correct Generated.program floatsidfEntry floatsidfSem :=
  floatsidf_correct_at _ _ floatsidf_contains

theorem floatsidf_not_wrong_post :
    ¬ Correct Generated.program floatsidfEntry
      { floatsidfSem with post := floatsidfPostPlusOne } :=
  floatsidf_not_wrong_post_at _ _ floatsidf_contains

/-- With 28 CUs the input `1` (positive, every step shifts) runs out before it returns. -/
theorem floatsidf_faults : (runRet Generated.program 300 (argState floatsidfEntry 28 1#64 0 0 0)).isFault = true :=
  floatsidf_faults_at _ _ floatsidf_contains

theorem floatsidf_not_cu28 :
    ¬ Satisfies Generated.program floatsidfEntry { floatsidfSpec with cuBound := fun _ => 28 } :=
  floatsidf_not_cu28_at _ _ floatsidf_contains

end Builtins.Float
