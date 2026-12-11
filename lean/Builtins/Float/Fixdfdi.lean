import Builtins.Float.Fixdfdi.General
import Builtins.Generated.Entries
import Builtins.LinkHarness

/-!
# `__fixdfdi` in the harness

The link of `__fixdfdi`'s proofs (`Builtins/Float/Fixdfdi/General.lean`, about any program that holds
its code) to the harness program: its entry (`Generated/Entries.lean`), that the harness holds
the code there (`fixdfdi_contains`, decided on the bytes), and each theorem at that entry.
-/

namespace Builtins.Float

open Sbpf Ieee754.Binary64

/-- The entry slot of `__fixdfdi` in the harness program (`Generated/Entries.lean`). -/
def fixdfdiEntry : Nat := (Generated.entry "fixdfdi").getD 0

-- The extraction found the entry (otherwise `fixdfdiEntry` would be the `getD` default).
#guard (Generated.entry "fixdfdi").isSome

/-- The harness holds the code of `__fixdfdi` at its entry. -/
theorem fixdfdi_contains : Contains Generated.program fixdfdiEntry Generated.Code.fixdfdi :=
  contains_of_chunks _ rfl (by decide) (by decide +kernel)

/-- Layer 1: the bytecode computes `fixdiImpl` within 19 CUs. -/
theorem fixdfdi_impl : Satisfies Generated.program fixdfdiEntry fixdfdiImplSpec :=
  fixdfdi_impl_at _ _ fixdfdi_contains

theorem fixdfdi_verified :
    Verified Generated.program fixdfdiEntry (fixdfdiSem.withBound fixdfdiSpec.cuBound) :=
  fixdfdi_verified_at _ _ fixdfdi_contains

/-- Every build of `__fixdfdi` must meet `fixdfdiSem`: this one does. -/
theorem fixdfdi_correct : Correct Generated.program fixdfdiEntry fixdfdiSem :=
  fixdfdi_correct_at _ _ fixdfdi_contains

theorem fixdfdi_not_wrong_post :
    ¬ Correct Generated.program fixdfdiEntry { fixdfdiSem with post := fixdfdiPostPlusOne } :=
  fixdfdi_not_wrong_post_at _ _ fixdfdi_contains

/-- With 18 CUs, `-1.0` (the conversion path) runs out before it returns. -/
theorem fixdfdi_faults :
    (runRet Generated.program 300 (argState fixdfdiEntry 18 0xbff0000000000000#64 0 0 0)).isFault =
      true :=
  fixdfdi_faults_at _ _ fixdfdi_contains

theorem fixdfdi_not_cu18 :
    ¬ Satisfies Generated.program fixdfdiEntry { fixdfdiSpec with cuBound := fun _ => 18 } :=
  fixdfdi_not_cu18_at _ _ fixdfdi_contains

end Builtins.Float
