import Builtins.Float.Nesf2.General
import Builtins.Generated.Entries
import Builtins.LinkHarness

/-!
# `__nesf2` in the harness

The link of `__nesf2`'s proofs (`Builtins/Float/Nesf2/General.lean`, about any program that holds
its code) to the harness program: its entry (`Generated/Entries.lean`), that the harness holds
the code there (`nesf2_contains`, decided on the bytes), and each theorem at that entry.
-/

namespace Builtins.Float

open Sbpf Ieee754

/-- The entry slot of `__nesf2` in the harness program (`Generated/Entries.lean`). -/
def nesf2Entry : Nat := (Generated.entry "nesf2").getD 0

-- The extraction found the entry (otherwise `nesf2Entry` would be the `getD` default).
#guard (Generated.entry "nesf2").isSome

/-- The harness holds the code of `__nesf2` at its entry. -/
theorem nesf2_contains : Contains Generated.program nesf2Entry Generated.Code.nesf2 :=
  contains_of_chunks _ rfl (by decide) (by decide +kernel)

/-- `__nesf2` computes `cmpSfLe r1 r2` within 22 CUs, writing no memory. -/
theorem nesf2_impl : Satisfies Generated.program nesf2Entry nesf2ImplSpec :=
  nesf2_impl_at _ _ nesf2_contains

/-- `__nesf2` meets `nesf2Spec`: layer 1 (`nesf2_impl`) and layer 2. -/
theorem nesf2_verified : Verified Generated.program nesf2Entry (nesf2Sem.withBound nesf2Spec.cuBound) :=
  nesf2_verified_at _ _ nesf2_contains

/-- Every build of `__nesf2` must meet `nesf2Sem`: this one does (within the harness bound). -/
theorem nesf2_correct : Correct Generated.program nesf2Entry nesf2Sem :=
  nesf2_correct_at _ _ nesf2_contains

theorem nesf2_cu_worst : Satisfies Generated.program nesf2Entry nesf2CuSpec :=
  nesf2_cu_worst_at _ _ nesf2_contains

theorem nesf2_not_wrong_post :
    ¬ Correct Generated.program nesf2Entry { nesf2Sem with post := nesf2PostPlusOne } :=
  nesf2_not_wrong_post_at _ _ nesf2_contains

theorem nesf2_not_cu21 :
    ¬ Satisfies Generated.program nesf2Entry { nesf2Spec with cuBound := fun _ => 21 } :=
  nesf2_not_cu21_at _ _ nesf2_contains

end Builtins.Float
