import Builtins.Float.Fixsfdi.General
import Builtins.Generated.Entries
import Builtins.LinkHarness

/-!
# `__fixsfdi` in the harness

The link of `__fixsfdi`'s proofs (`Builtins/Float/Fixsfdi/General.lean`, about any program that holds
its code) to the harness program: its entry (`Generated/Entries.lean`), that the harness holds
the code there (`fixsfdi_contains`, decided on the bytes), and each theorem at that entry.
-/

namespace Builtins.Float

open Sbpf Ieee754

/-- The entry slot of `__fixsfdi` in the harness program (`Generated/Entries.lean`). -/
def fixsfdiEntry : Nat := (Generated.entry "fixsfdi").getD 0

-- The extraction found the entry (otherwise `fixsfdiEntry` would be the `getD` default).
#guard (Generated.entry "fixsfdi").isSome

/-- The harness holds the code of `__fixsfdi` at its entry. -/
theorem fixsfdi_contains : Contains Generated.program fixsfdiEntry Generated.Code.fixsfdi :=
  contains_of_chunks _ rfl (by decide) (by decide +kernel)

/-- Layer 1: the bytecode computes `fixs32Impl` within 19 CUs. -/
theorem fixsfdi_impl : Satisfies Generated.program fixsfdiEntry fixsfdiImplSpec :=
  fixsfdi_impl_at _ _ fixsfdi_contains

/-- `__fixsfdi` meets `fixsfdiSpec`: `fixsfdi_impl` and `fixs32Impl_eq`. -/
theorem fixsfdi_verified :
    Verified Generated.program fixsfdiEntry (fixsfdiSem.withBound fixsfdiSpec.cuBound) :=
  fixsfdi_verified_at _ _ fixsfdi_contains

/-- Every build of `__fixsfdi` must meet `fixsfdiSem`: this one does (within the harness
bound). -/
theorem fixsfdi_correct : Correct Generated.program fixsfdiEntry fixsfdiSem :=
  fixsfdi_correct_at _ _ fixsfdi_contains

theorem fixsfdi_cu_conv : Satisfies Generated.program fixsfdiEntry fixsfdiCuSpec :=
  fixsfdi_cu_conv_at _ _ fixsfdi_contains

theorem fixsfdi_not_wrong_post :
    ¬ Correct Generated.program fixsfdiEntry { fixsfdiSem with post := fixsfdiPostPlusOne } :=
  fixsfdi_not_wrong_post_at _ _ fixsfdi_contains

theorem fixsfdi_not_cu18 :
    ¬ Satisfies Generated.program fixsfdiEntry { fixsfdiSpec with cuBound := fun _ => 18 } :=
  fixsfdi_not_cu18_at _ _ fixsfdi_contains

end Builtins.Float
