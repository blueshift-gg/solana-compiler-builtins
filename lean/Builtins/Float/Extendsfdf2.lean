import Builtins.Float.Extendsfdf2.General
import Builtins.Generated.Entries
import Builtins.LinkHarness

/-!
# `__extendsfdf2` in the harness

The link of `__extendsfdf2`'s proofs (`Builtins/Float/Extendsfdf2/General.lean`, about any program that holds
its code) to the harness program: its entry (`Generated/Entries.lean`), that the harness holds
the code there (`extendsfdf2_contains`, decided on the bytes), and each theorem at that entry.
-/

namespace Builtins.Float

open Sbpf Ieee754

/-- The entry slot of `__extendsfdf2` in the harness program (`Generated/Entries.lean`). -/
def extendsfdf2Entry : Nat := (Generated.entry "extendsfdf2").getD 0

-- The extraction found the entry (otherwise `extendsfdf2Entry` would be the `getD` default).
#guard (Generated.entry "extendsfdf2").isSome

/-- The harness holds the code of `__extendsfdf2` at its entry. -/
theorem extendsfdf2_contains : Contains Generated.program extendsfdf2Entry Generated.Code.extendsfdf2 :=
  contains_of_chunks _ rfl (by decide) (by decide +kernel)

/-- `__extendsfdf2` computes `extImpl r1` within 30 CUs, writing no memory. -/
theorem extendsfdf2_impl : Satisfies Generated.program extendsfdf2Entry extendsfdf2ImplSpec :=
  extendsfdf2_impl_at _ _ extendsfdf2_contains

/-- `__extendsfdf2` meets `extendsfdf2Spec`: layer 1 (`extendsfdf2_impl`) and layer 2. -/
theorem extendsfdf2_verified : Verified Generated.program extendsfdf2Entry (extendsfdf2Sem.withBound extendsfdf2Spec.cuBound) :=
  extendsfdf2_verified_at _ _ extendsfdf2_contains

/-- Every build of `__extendsfdf2` must meet `extendsfdf2Sem`: this one does (within the harness bound). -/
theorem extendsfdf2_correct : Correct Generated.program extendsfdf2Entry extendsfdf2Sem :=
  extendsfdf2_correct_at _ _ extendsfdf2_contains

theorem extendsfdf2_cu_worst : Satisfies Generated.program extendsfdf2Entry extendsfdf2CuSpec :=
  extendsfdf2_cu_worst_at _ _ extendsfdf2_contains

theorem extendsfdf2_not_wrong_post :
    ¬ Correct Generated.program extendsfdf2Entry { extendsfdf2Sem with post := extendsfdf2PostPlusOne } :=
  extendsfdf2_not_wrong_post_at _ _ extendsfdf2_contains

theorem extendsfdf2_not_cu29 :
    ¬ Satisfies Generated.program extendsfdf2Entry { extendsfdf2Spec with cuBound := fun _ => 29 } :=
  extendsfdf2_not_cu29_at _ _ extendsfdf2_contains

end Builtins.Float
