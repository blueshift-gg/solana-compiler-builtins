import Builtins.Float.Unordsf2.General
import Builtins.Generated.Entries
import Builtins.LinkHarness

/-!
# `__unordsf2` in the harness

The link of `__unordsf2`'s proofs (`Builtins/Float/Unordsf2/General.lean`, about any program that holds
its code) to the harness program: its entry (`Generated/Entries.lean`), that the harness holds
the code there (`unordsf2_contains`, decided on the bytes), and each theorem at that entry.
-/

namespace Builtins.Float

open Sbpf Ieee754

/-- The entry slot of `__unordsf2` in the harness program (`Generated/Entries.lean`). -/
def unordsf2Entry : Nat := (Generated.entry "unordsf2").getD 0

-- The extraction found the entry (otherwise `unordsf2Entry` would be the `getD` default).
#guard (Generated.entry "unordsf2").isSome

/-- The harness holds the code of `__unordsf2` at its entry. -/
theorem unordsf2_contains : Contains Generated.program unordsf2Entry Generated.Code.unordsf2 :=
  contains_of_chunks _ rfl (by decide) (by decide +kernel)

/-- `__unordsf2` computes `unordSfBits r1 r2` within 10 CUs, writing no memory. -/
theorem unordsf2_impl : Satisfies Generated.program unordsf2Entry unordsf2ImplSpec :=
  unordsf2_impl_at _ _ unordsf2_contains

/-- `__unordsf2` meets `unordsf2Spec`: layer 1 (`unordsf2_impl`) and layer 2. -/
theorem unordsf2_verified : Verified Generated.program unordsf2Entry (unordsf2Sem.withBound unordsf2Spec.cuBound) :=
  unordsf2_verified_at _ _ unordsf2_contains

/-- Every build of `__unordsf2` must meet `unordsf2Sem`: this one does (within the harness bound). -/
theorem unordsf2_correct : Correct Generated.program unordsf2Entry unordsf2Sem :=
  unordsf2_correct_at _ _ unordsf2_contains

theorem unordsf2_cu_worst : Satisfies Generated.program unordsf2Entry unordsf2CuSpec :=
  unordsf2_cu_worst_at _ _ unordsf2_contains

theorem unordsf2_not_wrong_post :
    ¬ Correct Generated.program unordsf2Entry { unordsf2Sem with post := unordsf2PostPlusOne } :=
  unordsf2_not_wrong_post_at _ _ unordsf2_contains

theorem unordsf2_not_cu9 :
    ¬ Satisfies Generated.program unordsf2Entry { unordsf2Spec with cuBound := fun _ => 9 } :=
  unordsf2_not_cu9_at _ _ unordsf2_contains

end Builtins.Float
