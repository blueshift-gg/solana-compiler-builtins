import Builtins.Float.Floatunsidf.General
import Builtins.Generated.Entries
import Builtins.LinkHarness

/-!
# `__floatunsidf` in the harness

The link of `__floatunsidf`'s proofs (`Builtins/Float/Floatunsidf/General.lean`, about any program that holds
its code) to the harness program: its entry (`Generated/Entries.lean`), that the harness holds
the code there (`floatunsidf_contains`, decided on the bytes), and each theorem at that entry.
-/

namespace Builtins.Float

open Sbpf Ieee754.Binary64

/-- The entry slot of `__floatunsidf` in the harness program (`Generated/Entries.lean`). -/
def floatunsidfEntry : Nat := (Generated.entry "floatunsidf").getD 0

-- The extraction found the entry (otherwise `floatunsidfEntry` would be the `getD` default).
#guard (Generated.entry "floatunsidf").isSome

/-- The harness holds the code of `__floatunsidf` at its entry. -/
theorem floatunsidf_contains : Contains Generated.program floatunsidfEntry Generated.Code.floatunsidf :=
  contains_of_chunks _ rfl (by decide) (by decide +kernel)

/-- Layer 1: the bytecode computes `unsidfImpl` within 25 CUs. -/
theorem floatunsidf_impl : Satisfies Generated.program floatunsidfEntry floatunsidfImplSpec :=
  floatunsidf_impl_at _ _ floatunsidf_contains

theorem floatunsidf_verified :
    Verified Generated.program floatunsidfEntry (floatunsidfSem.withBound floatunsidfSpec.cuBound) :=
  floatunsidf_verified_at _ _ floatunsidf_contains

/-- Every build of `__floatunsidf` must meet `floatunsidfSem`: this one does. -/
theorem floatunsidf_correct : Correct Generated.program floatunsidfEntry floatunsidfSem :=
  floatunsidf_correct_at _ _ floatunsidf_contains

theorem floatunsidf_not_wrong_post :
    ¬ Correct Generated.program floatunsidfEntry
      { floatunsidfSem with post := floatunsidfPostPlusOne } :=
  floatunsidf_not_wrong_post_at _ _ floatunsidf_contains

/-- With 24 CUs the input `1` (every step shifts) runs out before it returns. -/
theorem floatunsidf_faults :
    (runRet Generated.program 300 (argState floatunsidfEntry 24 1#64 0 0 0)).isFault = true :=
  floatunsidf_faults_at _ _ floatunsidf_contains

theorem floatunsidf_not_cu24 :
    ¬ Satisfies Generated.program floatunsidfEntry { floatunsidfSpec with cuBound := fun _ => 24 } :=
  floatunsidf_not_cu24_at _ _ floatunsidf_contains

end Builtins.Float
