import Builtins.Float.Gtsf2.General
import Builtins.Generated.Entries
import Builtins.LinkHarness

/-!
# `__gtsf2` in the harness

The link of `__gtsf2`'s proofs (`Builtins/Float/Gtsf2/General.lean`, about any program that holds
its code) to the harness program: its entry (`Generated/Entries.lean`), that the harness holds
the code there (`gtsf2_contains`, decided on the bytes), and each theorem at that entry.
-/

namespace Builtins.Float

open Sbpf Ieee754

/-- The entry slot of `__gtsf2` in the harness program (`Generated/Entries.lean`). -/
def gtsf2Entry : Nat := (Generated.entry "gtsf2").getD 0

-- The extraction found the entry (otherwise `gtsf2Entry` would be the `getD` default).
#guard (Generated.entry "gtsf2").isSome

/-- The harness holds the code of `__gtsf2` at its entry. -/
theorem gtsf2_contains : Contains Generated.program gtsf2Entry Generated.Code.gtsf2 :=
  contains_of_chunks _ rfl (by decide) (by decide +kernel)

/-- `__gtsf2` computes `cmpSfGtGe r1 r2` within 22 CUs, writing no memory. -/
theorem gtsf2_impl : Satisfies Generated.program gtsf2Entry gtsf2ImplSpec :=
  gtsf2_impl_at _ _ gtsf2_contains

/-- `__gtsf2` meets `gtsf2Spec`: layer 1 (`gtsf2_impl`) and layer 2. -/
theorem gtsf2_verified : Verified Generated.program gtsf2Entry (gtsf2Sem.withBound gtsf2Spec.cuBound) :=
  gtsf2_verified_at _ _ gtsf2_contains

/-- Every build of `__gtsf2` must meet `gtsf2Sem`: this one does (within the harness bound). -/
theorem gtsf2_correct : Correct Generated.program gtsf2Entry gtsf2Sem :=
  gtsf2_correct_at _ _ gtsf2_contains

theorem gtsf2_cu_worst : Satisfies Generated.program gtsf2Entry gtsf2CuSpec :=
  gtsf2_cu_worst_at _ _ gtsf2_contains

theorem gtsf2_not_wrong_post :
    ¬ Correct Generated.program gtsf2Entry { gtsf2Sem with post := gtsf2PostPlusOne } :=
  gtsf2_not_wrong_post_at _ _ gtsf2_contains

theorem gtsf2_not_cu21 :
    ¬ Satisfies Generated.program gtsf2Entry { gtsf2Spec with cuBound := fun _ => 21 } :=
  gtsf2_not_cu21_at _ _ gtsf2_contains

end Builtins.Float
