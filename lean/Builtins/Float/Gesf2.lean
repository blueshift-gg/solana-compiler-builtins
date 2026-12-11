import Builtins.Float.Gesf2.General
import Builtins.Generated.Entries
import Builtins.LinkHarness

/-!
# `__gesf2` in the harness

The link of `__gesf2`'s proofs (`Builtins/Float/Gesf2/General.lean`, about any program that holds
its code) to the harness program: its entry (`Generated/Entries.lean`), that the harness holds
the code there (`gesf2_contains`, decided on the bytes), and each theorem at that entry.
-/

namespace Builtins.Float

open Sbpf Ieee754

/-- The entry slot of `__gesf2` in the harness program (`Generated/Entries.lean`). -/
def gesf2Entry : Nat := (Generated.entry "gesf2").getD 0

-- The extraction found the entry (otherwise `gesf2Entry` would be the `getD` default).
#guard (Generated.entry "gesf2").isSome

/-- The harness holds the code of `__gesf2` at its entry. -/
theorem gesf2_contains : Contains Generated.program gesf2Entry Generated.Code.gesf2 :=
  contains_of_chunks _ rfl (by decide) (by decide +kernel)

/-- `__gesf2` computes `cmpSfGtGe r1 r2` within 22 CUs, writing no memory. -/
theorem gesf2_impl : Satisfies Generated.program gesf2Entry gesf2ImplSpec :=
  gesf2_impl_at _ _ gesf2_contains

/-- `__gesf2` meets `gesf2Spec`: layer 1 (`gesf2_impl`) and layer 2. -/
theorem gesf2_verified : Verified Generated.program gesf2Entry (gesf2Sem.withBound gesf2Spec.cuBound) :=
  gesf2_verified_at _ _ gesf2_contains

/-- Every build of `__gesf2` must meet `gesf2Sem`: this one does (within the harness bound). -/
theorem gesf2_correct : Correct Generated.program gesf2Entry gesf2Sem :=
  gesf2_correct_at _ _ gesf2_contains

theorem gesf2_cu_worst : Satisfies Generated.program gesf2Entry gesf2CuSpec :=
  gesf2_cu_worst_at _ _ gesf2_contains

theorem gesf2_not_wrong_post :
    ¬ Correct Generated.program gesf2Entry { gesf2Sem with post := gesf2PostPlusOne } :=
  gesf2_not_wrong_post_at _ _ gesf2_contains

theorem gesf2_not_cu21 :
    ¬ Satisfies Generated.program gesf2Entry { gesf2Spec with cuBound := fun _ => 21 } :=
  gesf2_not_cu21_at _ _ gesf2_contains

end Builtins.Float
