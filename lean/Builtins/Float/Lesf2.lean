import Builtins.Float.Lesf2.General
import Builtins.Generated.Entries
import Builtins.LinkHarness

/-!
# `__lesf2` in the harness

The link of `__lesf2`'s proofs (`Builtins/Float/Lesf2/General.lean`, about any program that holds
its code) to the harness program: its entry (`Generated/Entries.lean`), that the harness holds
the code there (`lesf2_contains`, decided on the bytes), and each theorem at that entry.
-/

namespace Builtins.Float

open Sbpf Ieee754

/-- The entry slot of `__lesf2` in the harness program (`Generated/Entries.lean`). -/
def lesf2Entry : Nat := (Generated.entry "lesf2").getD 0

-- The extraction found the entry (otherwise `lesf2Entry` would be the `getD` default).
#guard (Generated.entry "lesf2").isSome

/-- The harness holds the code of `__lesf2` at its entry. -/
theorem lesf2_contains : Contains Generated.program lesf2Entry Generated.Code.lesf2 :=
  contains_of_chunks _ rfl (by decide) (by decide +kernel)

/-- `__lesf2` computes `cmpSfLe r1 r2` within 22 CUs, writing no memory. -/
theorem lesf2_impl : Satisfies Generated.program lesf2Entry lesf2ImplSpec :=
  lesf2_impl_at _ _ lesf2_contains

/-- `__lesf2` meets `lesf2Spec`: layer 1 (`lesf2_impl`) and layer 2. -/
theorem lesf2_verified : Verified Generated.program lesf2Entry (lesf2Sem.withBound lesf2Spec.cuBound) :=
  lesf2_verified_at _ _ lesf2_contains

/-- Every build of `__lesf2` must meet `lesf2Sem`: this one does (within the harness bound). -/
theorem lesf2_correct : Correct Generated.program lesf2Entry lesf2Sem :=
  lesf2_correct_at _ _ lesf2_contains

theorem lesf2_cu_worst : Satisfies Generated.program lesf2Entry lesf2CuSpec :=
  lesf2_cu_worst_at _ _ lesf2_contains

theorem lesf2_not_wrong_post :
    ¬ Correct Generated.program lesf2Entry { lesf2Sem with post := lesf2PostPlusOne } :=
  lesf2_not_wrong_post_at _ _ lesf2_contains

theorem lesf2_not_cu21 :
    ¬ Satisfies Generated.program lesf2Entry { lesf2Spec with cuBound := fun _ => 21 } :=
  lesf2_not_cu21_at _ _ lesf2_contains

end Builtins.Float
