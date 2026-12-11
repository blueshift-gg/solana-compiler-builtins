import Builtins.Float.Ltsf2.General
import Builtins.Generated.Entries
import Builtins.LinkHarness

/-!
# `__ltsf2` in the harness

The link of `__ltsf2`'s proofs (`Builtins/Float/Ltsf2/General.lean`, about any program that holds
its code) to the harness program: its entry (`Generated/Entries.lean`), that the harness holds
the code there (`ltsf2_contains`, decided on the bytes), and each theorem at that entry.
-/

namespace Builtins.Float

open Sbpf Ieee754

/-- The entry slot of `__ltsf2` in the harness program (`Generated/Entries.lean`). -/
def ltsf2Entry : Nat := (Generated.entry "ltsf2").getD 0

-- The extraction found the entry (otherwise `ltsf2Entry` would be the `getD` default).
#guard (Generated.entry "ltsf2").isSome

/-- The harness holds the code of `__ltsf2` at its entry. -/
theorem ltsf2_contains : Contains Generated.program ltsf2Entry Generated.Code.ltsf2 :=
  contains_of_chunks _ rfl (by decide) (by decide +kernel)

/-- `__ltsf2` computes `cmpSfLe r1 r2` within 22 CUs, writing no memory. -/
theorem ltsf2_impl : Satisfies Generated.program ltsf2Entry ltsf2ImplSpec :=
  ltsf2_impl_at _ _ ltsf2_contains

/-- `__ltsf2` meets `ltsf2Spec`: layer 1 (`ltsf2_impl`) and layer 2. -/
theorem ltsf2_verified : Verified Generated.program ltsf2Entry (ltsf2Sem.withBound ltsf2Spec.cuBound) :=
  ltsf2_verified_at _ _ ltsf2_contains

/-- Every build of `__ltsf2` must meet `ltsf2Sem`: this one does (within the harness bound). -/
theorem ltsf2_correct : Correct Generated.program ltsf2Entry ltsf2Sem :=
  ltsf2_correct_at _ _ ltsf2_contains

theorem ltsf2_cu_worst : Satisfies Generated.program ltsf2Entry ltsf2CuSpec :=
  ltsf2_cu_worst_at _ _ ltsf2_contains

theorem ltsf2_not_wrong_post :
    ¬ Correct Generated.program ltsf2Entry { ltsf2Sem with post := ltsf2PostPlusOne } :=
  ltsf2_not_wrong_post_at _ _ ltsf2_contains

theorem ltsf2_not_cu21 :
    ¬ Satisfies Generated.program ltsf2Entry { ltsf2Spec with cuBound := fun _ => 21 } :=
  ltsf2_not_cu21_at _ _ ltsf2_contains

end Builtins.Float
