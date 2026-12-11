import Builtins.Float.Floatundidf.General
import Builtins.Generated.Entries
import Builtins.LinkHarness

/-!
# `__floatundidf` in the harness

The link of `__floatundidf`'s proofs (`Builtins/Float/Floatundidf/General.lean`, about any program that holds
its code) to the harness program: its entry (`Generated/Entries.lean`), that the harness holds
the code there (`floatundidf_contains`, decided on the bytes), and each theorem at that entry.
-/

namespace Builtins.Float

open Sbpf Ieee754.Binary64

/-- The entry slot of `__floatundidf` in the harness program (`Generated/Entries.lean`). -/
def floatundidfEntry : Nat := (Generated.entry "floatundidf").getD 0

-- The extraction found the entry (otherwise `floatundidfEntry` would be the `getD` default).
#guard (Generated.entry "floatundidf").isSome

/-- The harness holds the code of `__floatundidf` at its entry. -/
theorem floatundidf_contains : Contains Generated.program floatundidfEntry Generated.Code.floatundidf :=
  contains_of_chunks _ rfl (by decide) (by decide +kernel)

/-- Layer 1: the bytecode computes `floatundidfImplSpec` (symbolic execution of both paths). -/
theorem floatundidf_impl : Satisfies Generated.program floatundidfEntry floatundidfImplSpec :=
  floatundidf_impl_at _ _ floatundidf_contains

/-- `__floatundidf` meets `floatundidfSpec`. -/
theorem floatundidf_verified : Verified Generated.program floatundidfEntry (floatundidfSem.withBound floatundidfSpec.cuBound) :=
  floatundidf_verified_at _ _ floatundidf_contains

/-- Every build of `__floatundidf` must meet `floatundidfSem`: this one does (within the harness bound). -/
theorem floatundidf_correct : Correct Generated.program floatundidfEntry floatundidfSem :=
  floatundidf_correct_at _ _ floatundidf_contains

/-- Every run costs exactly what `floatundidfCuSpec` says. -/
theorem floatundidf_cu_exact : Satisfies Generated.program floatundidfEntry floatundidfCuSpec :=
  floatundidf_cu_exact_at _ _ floatundidf_contains

/-- The post with the result plus one fails on the input `1`. -/
theorem floatundidf_not_wrong_post :
    ¬ Correct Generated.program floatundidfEntry
      { floatundidfSem with post := floatundidfPostPlusOne } :=
  floatundidf_not_wrong_post_at _ _ floatundidf_contains

/-- The nonzero path takes exactly 58 CUs, so the bound 57 fails. -/
theorem floatundidf_not_cu57 :
    ¬ Satisfies Generated.program floatundidfEntry { floatundidfSpec with cuBound := fun _ => 57 } :=
  floatundidf_not_cu57_at _ _ floatundidf_contains

end Builtins.Float
