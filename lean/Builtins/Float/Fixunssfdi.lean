import Builtins.Float.Fixunssfdi.General
import Builtins.Generated.Entries
import Builtins.LinkHarness

/-!
# `__fixunssfdi` in the harness

The link of `__fixunssfdi`'s proofs (`Builtins/Float/Fixunssfdi/General.lean`, about any program that holds
its code) to the harness program: its entry (`Generated/Entries.lean`), that the harness holds
the code there (`fixunssfdi_contains`, decided on the bytes), and each theorem at that entry.
-/

namespace Builtins.Float

open Sbpf Ieee754

/-- The entry slot of `__fixunssfdi` in the harness program (`Generated/Entries.lean`). -/
def fixunssfdiEntry : Nat := (Generated.entry "fixunssfdi").getD 0

-- The extraction found the entry (otherwise `fixunssfdiEntry` would be the `getD` default).
#guard (Generated.entry "fixunssfdi").isSome

/-- The harness holds the code of `__fixunssfdi` at its entry. -/
theorem fixunssfdi_contains : Contains Generated.program fixunssfdiEntry Generated.Code.fixunssfdi :=
  contains_of_chunks _ rfl (by decide) (by decide +kernel)

/-- Layer 1: the bytecode computes `fixu32Impl` within 15 CUs. -/
theorem fixunssfdi_impl : Satisfies Generated.program fixunssfdiEntry fixunssfdiImplSpec :=
  fixunssfdi_impl_at _ _ fixunssfdi_contains

/-- `__fixunssfdi` meets `fixunssfdiSpec`: `fixunssfdi_impl` and `fixu32Impl_eq`. -/
theorem fixunssfdi_verified :
    Verified Generated.program fixunssfdiEntry (fixunssfdiSem.withBound fixunssfdiSpec.cuBound) :=
  fixunssfdi_verified_at _ _ fixunssfdi_contains

/-- Every build of `__fixunssfdi` must meet `fixunssfdiSem`: this one does (within the
harness bound). -/
theorem fixunssfdi_correct : Correct Generated.program fixunssfdiEntry fixunssfdiSem :=
  fixunssfdi_correct_at _ _ fixunssfdi_contains

theorem fixunssfdi_cu_conv : Satisfies Generated.program fixunssfdiEntry fixunssfdiCuSpec :=
  fixunssfdi_cu_conv_at _ _ fixunssfdi_contains

theorem fixunssfdi_not_wrong_post :
    ¬ Correct Generated.program fixunssfdiEntry
      { fixunssfdiSem with post := fixunssfdiPostPlusOne } :=
  fixunssfdi_not_wrong_post_at _ _ fixunssfdi_contains

theorem fixunssfdi_not_cu14 :
    ¬ Satisfies Generated.program fixunssfdiEntry { fixunssfdiSpec with cuBound := fun _ => 14 } :=
  fixunssfdi_not_cu14_at _ _ fixunssfdi_contains

end Builtins.Float
