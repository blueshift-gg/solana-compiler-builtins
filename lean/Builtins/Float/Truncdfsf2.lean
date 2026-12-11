import Builtins.Float.Truncdfsf2.General
import Builtins.Generated.Entries
import Builtins.LinkHarness

/-!
# `__truncdfsf2` in the harness

The link of `__truncdfsf2`'s proofs (`Builtins/Float/Truncdfsf2/General.lean`, about any program that holds
its code) to the harness program: its entry (`Generated/Entries.lean`), that the harness holds
the code there (`truncdfsf2_contains`, decided on the bytes), and each theorem at that entry.
-/

namespace Builtins.Float

open Sbpf Ieee754

/-- The entry slot of `__truncdfsf2` in the harness program (`Generated/Entries.lean`). -/
def truncdfsf2Entry : Nat := (Generated.entry "truncdfsf2").getD 0

-- The extraction found the entry (otherwise `truncdfsf2Entry` would be the `getD` default).
#guard (Generated.entry "truncdfsf2").isSome

/-- The harness holds the code of `__truncdfsf2` at its entry. -/
theorem truncdfsf2_contains : Contains Generated.program truncdfsf2Entry Generated.Code.truncdfsf2 :=
  contains_of_chunks _ rfl (by decide) (by decide +kernel)

/-- `__truncdfsf2` computes `truncdfsf2Impl r1` within 33 CUs, writing no memory. -/
theorem truncdfsf2_impl : Satisfies Generated.program truncdfsf2Entry truncdfsf2ImplSpec :=
  truncdfsf2_impl_at _ _ truncdfsf2_contains

/-- `__truncdfsf2` meets `truncdfsf2Spec`: layer 1 (`truncdfsf2_impl`) and layer 2. -/
theorem truncdfsf2_verified : Verified Generated.program truncdfsf2Entry (truncdfsf2Sem.withBound truncdfsf2Spec.cuBound) :=
  truncdfsf2_verified_at _ _ truncdfsf2_contains

/-- Every build of `__truncdfsf2` must meet `truncdfsf2Sem`: this one does (within the harness bound). -/
theorem truncdfsf2_correct : Correct Generated.program truncdfsf2Entry truncdfsf2Sem :=
  truncdfsf2_correct_at _ _ truncdfsf2_contains

theorem truncdfsf2_cu_worst : Satisfies Generated.program truncdfsf2Entry truncdfsf2CuSpec :=
  truncdfsf2_cu_worst_at _ _ truncdfsf2_contains

theorem truncdfsf2_not_wrong_post :
    ¬ Correct Generated.program truncdfsf2Entry { truncdfsf2Sem with post := truncdfsf2PostPlusOne } :=
  truncdfsf2_not_wrong_post_at _ _ truncdfsf2_contains

theorem truncdfsf2_not_cu32 :
    ¬ Satisfies Generated.program truncdfsf2Entry { truncdfsf2Spec with cuBound := fun _ => 32 } :=
  truncdfsf2_not_cu32_at _ _ truncdfsf2_contains

end Builtins.Float
