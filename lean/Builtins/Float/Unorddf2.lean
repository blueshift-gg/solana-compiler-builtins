import Builtins.Float.Unorddf2.General
import Builtins.Generated.Entries
import Builtins.LinkHarness

/-!
# `__unorddf2` in the harness

The link of `__unorddf2`'s proofs (`Builtins/Float/Unorddf2/General.lean`, about any program that holds
its code) to the harness program: its entry (`Generated/Entries.lean`), that the harness holds
the code there (`unorddf2_contains`, decided on the bytes), and each theorem at that entry.
-/

namespace Builtins.Float

open Sbpf Ieee754.Binary64

/-- The entry slot of `__unorddf2` in the harness program (`Generated/Entries.lean`). -/
def unorddf2Entry : Nat := (Generated.entry "unorddf2").getD 0

-- The extraction found the entry (otherwise `unorddf2Entry` would be the `getD` default).
#guard (Generated.entry "unorddf2").isSome

/-- The harness holds the code of `__unorddf2` at its entry. -/
theorem unorddf2_contains : Contains Generated.program unorddf2Entry Generated.Code.unorddf2 :=
  contains_of_chunks _ rfl (by decide) (by decide +kernel)

/-- `__unorddf2` computes `unordBits r1 r2` within 12 CUs, writing no memory. -/
theorem unorddf2_impl : Satisfies Generated.program unorddf2Entry unorddf2ImplSpec :=
  unorddf2_impl_at _ _ unorddf2_contains

/-- `__unorddf2` meets `unorddf2Spec`: layer 1 (`unorddf2_impl`) and layer 2. -/
theorem unorddf2_verified : Verified Generated.program unorddf2Entry (unorddf2Sem.withBound unorddf2Spec.cuBound) :=
  unorddf2_verified_at _ _ unorddf2_contains

/-- Every build of `__unorddf2` must meet `unorddf2Sem`: this one does (within the harness bound). -/
theorem unorddf2_correct : Correct Generated.program unorddf2Entry unorddf2Sem :=
  unorddf2_correct_at _ _ unorddf2_contains

theorem unorddf2_cu_worst : Satisfies Generated.program unorddf2Entry unorddf2CuSpec :=
  unorddf2_cu_worst_at _ _ unorddf2_contains

theorem unorddf2_not_wrong_post :
    ¬ Correct Generated.program unorddf2Entry { unorddf2Sem with post := unorddf2PostPlusOne } :=
  unorddf2_not_wrong_post_at _ _ unorddf2_contains

theorem unorddf2_not_cu11 :
    ¬ Satisfies Generated.program unorddf2Entry { unorddf2Spec with cuBound := fun _ => 11 } :=
  unorddf2_not_cu11_at _ _ unorddf2_contains

end Builtins.Float
