import Builtins.Float.Floatuntidf.General
import Builtins.Generated.Entries
import Builtins.LinkHarness

/-!
# `__floatuntidf` in the harness

The link of `__floatuntidf`'s proofs (`Builtins/Float/Floatuntidf/General.lean`, about any program that holds
its code) to the harness program: its entry (`Generated/Entries.lean`), that the harness holds
the code there (`floatuntidf_contains`, decided on the bytes), and each theorem at that entry.
-/

namespace Builtins.Float

open Sbpf

/-- The entry slot of `__floatuntidf` in the harness program (`Generated/Entries.lean`). -/
def floatuntidfEntry : Nat := (Generated.entry "floatuntidf").getD 0

-- The extraction found the entry (otherwise `floatuntidfEntry` would be the `getD` default).
#guard (Generated.entry "floatuntidf").isSome

/-- The harness holds the code of `__floatuntidf` at its entry. -/
theorem floatuntidf_contains : Contains Generated.program floatuntidfEntry Generated.Code.floatuntidf :=
  contains_of_chunks _ rfl (by decide) (by decide +kernel)

/-- Layer 1: the bytecode computes `ftiImpl` within 48 CUs. -/
theorem floatuntidf_impl : Satisfies Generated.program floatuntidfEntry floatuntidfImplSpec :=
  floatuntidf_impl_at _ _ floatuntidf_contains

theorem floatuntidf_verified :
    Verified Generated.program floatuntidfEntry (floatuntidfSem.withBound floatuntidfSpec.cuBound) :=
  floatuntidf_verified_at _ _ floatuntidf_contains

/-- Every build of `__floatuntidf` must meet `floatuntidfSem`: this one does. -/
theorem floatuntidf_correct : Correct Generated.program floatuntidfEntry floatuntidfSem :=
  floatuntidf_correct_at _ _ floatuntidf_contains

theorem floatuntidf_not_wrong_post :
    ¬ Correct Generated.program floatuntidfEntry
      { floatuntidfSem with post := floatuntidfPostPlusOne } :=
  floatuntidf_not_wrong_post_at _ _ floatuntidf_contains

theorem floatuntidf_not_cu47 :
    ¬ Satisfies Generated.program floatuntidfEntry { floatuntidfSpec with cuBound := fun _ => 47 } :=
  floatuntidf_not_cu47_at _ _ floatuntidf_contains

end Builtins.Float
