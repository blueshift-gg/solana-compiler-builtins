import Builtins.Float.Eqdf2.General
import Builtins.Generated.Entries
import Builtins.LinkHarness

/-!
# `__eqdf2` in the harness

The link of `__eqdf2`'s proofs (`Builtins/Float/Eqdf2/General.lean`, about any program that holds
its code) to the harness program: its entry (`Generated/Entries.lean`), that the harness holds
the code there (`eqdf2_contains`, decided on the bytes), and each theorem at that entry.
-/

namespace Builtins.Float

open Sbpf Ieee754.Binary64

/-- The entry slot of `__eqdf2` in the harness program (`Generated/Entries.lean`). -/
def eqdf2Entry : Nat := (Generated.entry "eqdf2").getD 0

-- The extraction found the entry (otherwise `eqdf2Entry` would be the `getD` default).
#guard (Generated.entry "eqdf2").isSome

/-- The harness holds the code of `__eqdf2` at its entry. -/
theorem eqdf2_contains : Contains Generated.program eqdf2Entry Generated.Code.eqdf2 :=
  contains_of_chunks _ rfl (by decide) (by decide +kernel)

/-- `__eqdf2` computes `cmpLe r1 r2` within 22 CUs, writing no memory. -/
theorem eqdf2_impl : Satisfies Generated.program eqdf2Entry eqdf2ImplSpec :=
  eqdf2_impl_at _ _ eqdf2_contains

/-- `__eqdf2` meets `eqdf2Spec`: layer 1 (`eqdf2_impl`) and layer 2. -/
theorem eqdf2_verified : Verified Generated.program eqdf2Entry (eqdf2Sem.withBound eqdf2Spec.cuBound) :=
  eqdf2_verified_at _ _ eqdf2_contains

/-- Every build of `__eqdf2` must meet `eqdf2Sem`: this one does (within the harness bound). -/
theorem eqdf2_correct : Correct Generated.program eqdf2Entry eqdf2Sem :=
  eqdf2_correct_at _ _ eqdf2_contains

theorem eqdf2_cu_worst : Satisfies Generated.program eqdf2Entry eqdf2CuSpec :=
  eqdf2_cu_worst_at _ _ eqdf2_contains

theorem eqdf2_not_wrong_post :
    ¬ Correct Generated.program eqdf2Entry { eqdf2Sem with post := eqdf2PostPlusOne } :=
  eqdf2_not_wrong_post_at _ _ eqdf2_contains

theorem eqdf2_not_cu21 :
    ¬ Satisfies Generated.program eqdf2Entry { eqdf2Spec with cuBound := fun _ => 21 } :=
  eqdf2_not_cu21_at _ _ eqdf2_contains

end Builtins.Float
