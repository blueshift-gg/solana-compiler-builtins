import Builtins.Float.Floattidf.General
import Builtins.Generated.Entries
import Builtins.LinkHarness

/-!
# `__floattidf` in the harness

The link of `__floattidf`'s proofs (`Builtins/Float/Floattidf/General.lean`, about any program that holds
its code) to the harness program: its entry (`Generated/Entries.lean`), that the harness holds
the code there (`floattidf_contains`, decided on the bytes), and each theorem at that entry.
-/

namespace Builtins.Float

open Sbpf

/-- The entry slot of `__floattidf` in the harness program (`Generated/Entries.lean`). -/
def floattidfEntry : Nat := (Generated.entry "floattidf").getD 0

-- The extraction found the entry (otherwise `floattidfEntry` would be the `getD` default).
#guard (Generated.entry "floattidf").isSome

/-- The harness holds the code of `__floattidf` at its entry. -/
theorem floattidf_contains : Contains Generated.program floattidfEntry Generated.Code.floattidf :=
  contains_of_chunks _ rfl (by decide) (by decide +kernel)

/-- Layer 1: the bytecode computes `ftiSigned64` within 58 CUs. -/
theorem floattidf_impl : Satisfies Generated.program floattidfEntry floattidfImplSpec :=
  floattidf_impl_at _ _ floattidf_contains

theorem floattidf_verified :
    Verified Generated.program floattidfEntry (floattidfSem.withBound floattidfSpec.cuBound) :=
  floattidf_verified_at _ _ floattidf_contains

/-- Every build of `__floattidf` must meet `floattidfSem`: this one does. -/
theorem floattidf_correct : Correct Generated.program floattidfEntry floattidfSem :=
  floattidf_correct_at _ _ floattidf_contains

theorem floattidf_not_wrong_post :
    ¬ Correct Generated.program floattidfEntry
      { floattidfSem with post := floattidfPostPlusOne } :=
  floattidf_not_wrong_post_at _ _ floattidf_contains

theorem floattidf_not_cu57 :
    ¬ Satisfies Generated.program floattidfEntry { floattidfSpec with cuBound := fun _ => 57 } :=
  floattidf_not_cu57_at _ _ floattidf_contains

end Builtins.Float
