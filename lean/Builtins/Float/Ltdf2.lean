import Builtins.Float.Ltdf2.General
import Builtins.Generated.Entries
import Builtins.LinkHarness

/-!
# `__ltdf2` in the harness

The link of `__ltdf2`'s proofs (`Builtins/Float/Ltdf2/General.lean`, about any program that holds
its code) to the harness program: its entry (`Generated/Entries.lean`), that the harness holds
the code there (`ltdf2_contains`, decided on the bytes), and each theorem at that entry.
-/

namespace Builtins.Float

open Sbpf Ieee754.Binary64

/-- The entry slot of `__ltdf2` in the harness program (`Generated/Entries.lean`). -/
def ltdf2Entry : Nat := (Generated.entry "ltdf2").getD 0

-- The extraction found the entry (otherwise `ltdf2Entry` would be the `getD` default).
#guard (Generated.entry "ltdf2").isSome

/-- The harness holds the code of `__ltdf2` at its entry. -/
theorem ltdf2_contains : Contains Generated.program ltdf2Entry Generated.Code.ltdf2 :=
  contains_of_chunks _ rfl (by decide) (by decide +kernel)

/-- `__ltdf2` computes `cmpLe r1 r2` within 22 CUs, writing no memory. -/
theorem ltdf2_impl : Satisfies Generated.program ltdf2Entry ltdf2ImplSpec :=
  ltdf2_impl_at _ _ ltdf2_contains

/-- `__ltdf2` meets `ltdf2Spec`: layer 1 (`ltdf2_impl`) and layer 2. -/
theorem ltdf2_verified : Verified Generated.program ltdf2Entry (ltdf2Sem.withBound ltdf2Spec.cuBound) :=
  ltdf2_verified_at _ _ ltdf2_contains

/-- Every build of `__ltdf2` must meet `ltdf2Sem`: this one does (within the harness bound). -/
theorem ltdf2_correct : Correct Generated.program ltdf2Entry ltdf2Sem :=
  ltdf2_correct_at _ _ ltdf2_contains

theorem ltdf2_cu_worst : Satisfies Generated.program ltdf2Entry ltdf2CuSpec :=
  ltdf2_cu_worst_at _ _ ltdf2_contains

theorem ltdf2_not_wrong_post :
    ¬ Correct Generated.program ltdf2Entry { ltdf2Sem with post := ltdf2PostPlusOne } :=
  ltdf2_not_wrong_post_at _ _ ltdf2_contains

theorem ltdf2_not_cu21 :
    ¬ Satisfies Generated.program ltdf2Entry { ltdf2Spec with cuBound := fun _ => 21 } :=
  ltdf2_not_cu21_at _ _ ltdf2_contains

end Builtins.Float
