import Builtins.Float.Fixunsdfdi.General
import Builtins.Generated.Entries
import Builtins.LinkHarness

/-!
# `__fixunsdfdi` in the harness

The link of `__fixunsdfdi`'s proofs (`Builtins/Float/Fixunsdfdi/General.lean`, about any program that holds
its code) to the harness program: its entry (`Generated/Entries.lean`), that the harness holds
the code there (`fixunsdfdi_contains`, decided on the bytes), and each theorem at that entry.
-/

namespace Builtins.Float

open Sbpf Ieee754.Binary64

/-- The entry slot of `__fixunsdfdi` in the harness program (`Generated/Entries.lean`). -/
def fixunsdfdiEntry : Nat := (Generated.entry "fixunsdfdi").getD 0

-- The extraction found the entry (otherwise `fixunsdfdiEntry` would be the `getD` default).
#guard (Generated.entry "fixunsdfdi").isSome

/-- The harness holds the code of `__fixunsdfdi` at its entry. -/
theorem fixunsdfdi_contains : Contains Generated.program fixunsdfdiEntry Generated.Code.fixunsdfdi :=
  contains_of_chunks _ rfl (by decide) (by decide +kernel)

/-- The bytecode computes `fixImpl` within 15 CUs. -/
theorem fixunsdfdi_impl : Satisfies Generated.program fixunsdfdiEntry fixunsdfdiImplSpec :=
  fixunsdfdi_impl_at _ _ fixunsdfdi_contains

/-- `__fixunsdfdi` meets `fixunsdfdiSpec`: `fixunsdfdi_impl` and `fixImpl_eq`. -/
theorem fixunsdfdi_verified : Verified Generated.program fixunsdfdiEntry (fixunsdfdiSem.withBound fixunsdfdiSpec.cuBound) :=
  fixunsdfdi_verified_at _ _ fixunsdfdi_contains

/-- Every build of `__fixunsdfdi` must meet `fixunsdfdiSem`: this one does (within the harness bound). -/
theorem fixunsdfdi_correct : Correct Generated.program fixunsdfdiEntry fixunsdfdiSem :=
  fixunsdfdi_correct_at _ _ fixunsdfdi_contains

theorem fixunsdfdi_cu_conv : Satisfies Generated.program fixunsdfdiEntry fixunsdfdiCuSpec :=
  fixunsdfdi_cu_conv_at _ _ fixunsdfdi_contains

theorem fixunsdfdi_not_wrong_post :
    ¬ Correct Generated.program fixunsdfdiEntry
      { fixunsdfdiSem with post := fixunsdfdiPostPlusOne } :=
  fixunsdfdi_not_wrong_post_at _ _ fixunsdfdi_contains

theorem fixunsdfdi_not_cu14 :
    ¬ Satisfies Generated.program fixunsdfdiEntry { fixunsdfdiSpec with cuBound := fun _ => 14 } :=
  fixunsdfdi_not_cu14_at _ _ fixunsdfdi_contains

end Builtins.Float
