import Builtins.Float.Floatdidf.General
import Builtins.Generated.Entries
import Builtins.LinkHarness

/-!
# `__floatdidf` in the harness

The link of `__floatdidf`'s proofs (`Builtins/Float/Floatdidf/General.lean`, about any program that holds
its code) to the harness program: its entry (`Generated/Entries.lean`), that the harness holds
the code there (`floatdidf_contains`, decided on the bytes), and each theorem at that entry.
-/

namespace Builtins.Float

open Sbpf Ieee754.Binary64

/-- The entry slot of `__floatdidf` in the harness program (`Generated/Entries.lean`). -/
def floatdidfEntry : Nat := (Generated.entry "floatdidf").getD 0

-- The extraction found the entry (otherwise `floatdidfEntry` would be the `getD` default).
#guard (Generated.entry "floatdidf").isSome

/-- The harness holds the code of `__floatdidf` at its entry. -/
theorem floatdidf_contains : Contains Generated.program floatdidfEntry Generated.Code.floatdidf :=
  contains_of_chunks _ rfl (by decide) (by decide +kernel)

/-- Layer 1: the bytecode computes `didfImpl` within 39 CUs. -/
theorem floatdidf_impl : Satisfies Generated.program floatdidfEntry floatdidfImplSpec :=
  floatdidf_impl_at _ _ floatdidf_contains

theorem floatdidf_verified :
    Verified Generated.program floatdidfEntry (floatdidfSem.withBound floatdidfSpec.cuBound) :=
  floatdidf_verified_at _ _ floatdidf_contains

/-- Every build of `__floatdidf` must meet `floatdidfSem`: this one does. -/
theorem floatdidf_correct : Correct Generated.program floatdidfEntry floatdidfSem :=
  floatdidf_correct_at _ _ floatdidf_contains

theorem floatdidf_not_wrong_post :
    ¬ Correct Generated.program floatdidfEntry { floatdidfSem with post := floatdidfPostPlusOne } :=
  floatdidf_not_wrong_post_at _ _ floatdidf_contains

/-- With 38 CUs, `-(2^32 + 1)` runs out before it returns. -/
theorem floatdidf_faults :
    (runRet Generated.program 300 (argState floatdidfEntry 38 0xfffffffeffffffff#64 0 0 0)).isFault =
      true :=
  floatdidf_faults_at _ _ floatdidf_contains

theorem floatdidf_not_cu38 :
    ¬ Satisfies Generated.program floatdidfEntry { floatdidfSpec with cuBound := fun _ => 38 } :=
  floatdidf_not_cu38_at _ _ floatdidf_contains

end Builtins.Float
