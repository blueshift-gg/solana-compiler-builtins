import Builtins.Float.Nedf2.General
import Builtins.Generated.Entries
import Builtins.LinkHarness

/-!
# `__nedf2` in the harness

The link of `__nedf2`'s proofs (`Builtins/Float/Nedf2/General.lean`, about any program that holds
its code) to the harness program: its entry (`Generated/Entries.lean`), that the harness holds
the code there (`nedf2_contains`, decided on the bytes), and each theorem at that entry.
-/

namespace Builtins.Float

open Sbpf Ieee754.Binary64

/-- The entry slot of `__nedf2` in the harness program (`Generated/Entries.lean`). -/
def nedf2Entry : Nat := (Generated.entry "nedf2").getD 0

-- The extraction found the entry (otherwise `nedf2Entry` would be the `getD` default).
#guard (Generated.entry "nedf2").isSome

/-- The harness holds the code of `__nedf2` at its entry. -/
theorem nedf2_contains : Contains Generated.program nedf2Entry Generated.Code.nedf2 :=
  contains_of_chunks _ rfl (by decide) (by decide +kernel)

/-- `__nedf2` computes `cmpLe r1 r2` within 22 CUs, writing no memory. -/
theorem nedf2_impl : Satisfies Generated.program nedf2Entry nedf2ImplSpec :=
  nedf2_impl_at _ _ nedf2_contains

/-- `__nedf2` meets `nedf2Spec`: layer 1 (`nedf2_impl`) and layer 2. -/
theorem nedf2_verified : Verified Generated.program nedf2Entry (nedf2Sem.withBound nedf2Spec.cuBound) :=
  nedf2_verified_at _ _ nedf2_contains

/-- Every build of `__nedf2` must meet `nedf2Sem`: this one does (within the harness bound). -/
theorem nedf2_correct : Correct Generated.program nedf2Entry nedf2Sem :=
  nedf2_correct_at _ _ nedf2_contains

theorem nedf2_cu_worst : Satisfies Generated.program nedf2Entry nedf2CuSpec :=
  nedf2_cu_worst_at _ _ nedf2_contains

theorem nedf2_not_wrong_post :
    ¬ Correct Generated.program nedf2Entry { nedf2Sem with post := nedf2PostPlusOne } :=
  nedf2_not_wrong_post_at _ _ nedf2_contains

theorem nedf2_not_cu21 :
    ¬ Satisfies Generated.program nedf2Entry { nedf2Spec with cuBound := fun _ => 21 } :=
  nedf2_not_cu21_at _ _ nedf2_contains

end Builtins.Float
