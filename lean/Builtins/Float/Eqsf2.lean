import Builtins.Float.Eqsf2.General
import Builtins.Generated.Entries
import Builtins.LinkHarness

/-!
# `__eqsf2` in the harness

The link of `__eqsf2`'s proofs (`Builtins/Float/Eqsf2/General.lean`, about any program that holds
its code) to the harness program: its entry (`Generated/Entries.lean`), that the harness holds
the code there (`eqsf2_contains`, decided on the bytes), and each theorem at that entry.
-/

namespace Builtins.Float

open Sbpf Ieee754

/-- The entry slot of `__eqsf2` in the harness program (`Generated/Entries.lean`). -/
def eqsf2Entry : Nat := (Generated.entry "eqsf2").getD 0

-- The extraction found the entry (otherwise `eqsf2Entry` would be the `getD` default).
#guard (Generated.entry "eqsf2").isSome

/-- The harness holds the code of `__eqsf2` at its entry. -/
theorem eqsf2_contains : Contains Generated.program eqsf2Entry Generated.Code.eqsf2 :=
  contains_of_chunks _ rfl (by decide) (by decide +kernel)

/-- `__eqsf2` computes `cmpSfLe r1 r2` within 22 CUs, writing no memory. -/
theorem eqsf2_impl : Satisfies Generated.program eqsf2Entry eqsf2ImplSpec :=
  eqsf2_impl_at _ _ eqsf2_contains

/-- `__eqsf2` meets `eqsf2Spec`: layer 1 (`eqsf2_impl`) and layer 2. -/
theorem eqsf2_verified : Verified Generated.program eqsf2Entry (eqsf2Sem.withBound eqsf2Spec.cuBound) :=
  eqsf2_verified_at _ _ eqsf2_contains

/-- Every build of `__eqsf2` must meet `eqsf2Sem`: this one does (within the harness bound). -/
theorem eqsf2_correct : Correct Generated.program eqsf2Entry eqsf2Sem :=
  eqsf2_correct_at _ _ eqsf2_contains

theorem eqsf2_cu_worst : Satisfies Generated.program eqsf2Entry eqsf2CuSpec :=
  eqsf2_cu_worst_at _ _ eqsf2_contains

theorem eqsf2_not_wrong_post :
    ¬ Correct Generated.program eqsf2Entry { eqsf2Sem with post := eqsf2PostPlusOne } :=
  eqsf2_not_wrong_post_at _ _ eqsf2_contains

theorem eqsf2_not_cu21 :
    ¬ Satisfies Generated.program eqsf2Entry { eqsf2Spec with cuBound := fun _ => 21 } :=
  eqsf2_not_cu21_at _ _ eqsf2_contains

end Builtins.Float
