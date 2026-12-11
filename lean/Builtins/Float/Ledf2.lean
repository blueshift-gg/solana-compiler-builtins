import Builtins.Float.Ledf2.General
import Builtins.Generated.Entries
import Builtins.LinkHarness

/-!
# `__ledf2` in the harness

The link of `__ledf2`'s proofs (`Builtins/Float/Ledf2/General.lean`, about any program that holds
its code) to the harness program: its entry (`Generated/Entries.lean`), that the harness holds
the code there (`ledf2_contains`, decided on the bytes), and each theorem at that entry.
-/

namespace Builtins.Float

open Sbpf Ieee754.Binary64

/-- The entry slot of `__ledf2` in the harness program (`Generated/Entries.lean`). -/
def ledf2Entry : Nat := (Generated.entry "ledf2").getD 0

-- The extraction found the entry (otherwise `ledf2Entry` would be the `getD` default).
#guard (Generated.entry "ledf2").isSome

/-- The harness holds the code of `__ledf2` at its entry. -/
theorem ledf2_contains : Contains Generated.program ledf2Entry Generated.Code.ledf2 :=
  contains_of_chunks _ rfl (by decide) (by decide +kernel)

/-- `__ledf2` computes `cmpLe r1 r2` within 22 CUs, writing no memory. -/
theorem ledf2_impl : Satisfies Generated.program ledf2Entry ledf2ImplSpec :=
  ledf2_impl_at _ _ ledf2_contains

/-- `__ledf2` meets `ledf2Spec`: layer 1 (`ledf2_impl`) and layer 2. -/
theorem ledf2_verified : Verified Generated.program ledf2Entry (ledf2Sem.withBound ledf2Spec.cuBound) :=
  ledf2_verified_at _ _ ledf2_contains

/-- Every build of `__ledf2` must meet `ledf2Sem`: this one does (within the harness bound). -/
theorem ledf2_correct : Correct Generated.program ledf2Entry ledf2Sem :=
  ledf2_correct_at _ _ ledf2_contains

theorem ledf2_cu_worst : Satisfies Generated.program ledf2Entry ledf2CuSpec :=
  ledf2_cu_worst_at _ _ ledf2_contains

theorem ledf2_not_wrong_post :
    ¬ Correct Generated.program ledf2Entry { ledf2Sem with post := ledf2PostPlusOne } :=
  ledf2_not_wrong_post_at _ _ ledf2_contains

theorem ledf2_not_cu21 :
    ¬ Satisfies Generated.program ledf2Entry { ledf2Spec with cuBound := fun _ => 21 } :=
  ledf2_not_cu21_at _ _ ledf2_contains

end Builtins.Float
