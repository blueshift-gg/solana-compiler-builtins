import Builtins.Float.Gedf2.General
import Builtins.Generated.Entries
import Builtins.LinkHarness

/-!
# `__gedf2` in the harness

The link of `__gedf2`'s proofs (`Builtins/Float/Gedf2/General.lean`, about any program that holds
its code) to the harness program: its entry (`Generated/Entries.lean`), that the harness holds
the code there (`gedf2_contains`, decided on the bytes), and each theorem at that entry.
-/

namespace Builtins.Float

open Sbpf Ieee754.Binary64

/-- The entry slot of `__gedf2` in the harness program (`Generated/Entries.lean`). -/
def gedf2Entry : Nat := (Generated.entry "gedf2").getD 0

-- The extraction found the entry (otherwise `gedf2Entry` would be the `getD` default).
#guard (Generated.entry "gedf2").isSome

/-- The harness holds the code of `__gedf2` at its entry. -/
theorem gedf2_contains : Contains Generated.program gedf2Entry Generated.Code.gedf2 :=
  contains_of_chunks _ rfl (by decide) (by decide +kernel)

/-- `__gedf2` computes `cmpGtGe r1 r2` within 22 CUs, writing no memory. -/
theorem gedf2_impl : Satisfies Generated.program gedf2Entry gedf2ImplSpec :=
  gedf2_impl_at _ _ gedf2_contains

/-- `__gedf2` meets `gedf2Spec`: layer 1 (`gedf2_impl`) and layer 2
(`cmpGtGe_range`, `cmpGtGe_ge`). -/
theorem gedf2_verified : Verified Generated.program gedf2Entry (gedf2Sem.withBound gedf2Spec.cuBound) :=
  gedf2_verified_at _ _ gedf2_contains

/-- Every build of `__gedf2` must meet `gedf2Sem`: this one does (within the harness bound). -/
theorem gedf2_correct : Correct Generated.program gedf2Entry gedf2Sem :=
  gedf2_correct_at _ _ gedf2_contains

theorem gedf2_cu_worst : Satisfies Generated.program gedf2Entry gedf2CuSpec :=
  gedf2_cu_worst_at _ _ gedf2_contains

theorem gedf2_not_wrong_post :
    ¬ Correct Generated.program gedf2Entry { gedf2Sem with post := gedf2PostPlusOne } :=
  gedf2_not_wrong_post_at _ _ gedf2_contains

theorem gedf2_not_cu21 :
    ¬ Satisfies Generated.program gedf2Entry { gedf2Spec with cuBound := fun _ => 21 } :=
  gedf2_not_cu21_at _ _ gedf2_contains

end Builtins.Float
