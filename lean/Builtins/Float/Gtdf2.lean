import Builtins.Float.Gtdf2.General
import Builtins.Generated.Entries
import Builtins.LinkHarness

/-!
# `__gtdf2` in the harness

The link of `__gtdf2`'s proofs (`Builtins/Float/Gtdf2/General.lean`, about any program that holds
its code) to the harness program: its entry (`Generated/Entries.lean`), that the harness holds
the code there (`gtdf2_contains`, decided on the bytes), and each theorem at that entry.
-/

namespace Builtins.Float

open Sbpf Ieee754.Binary64

/-- The entry slot of `__gtdf2` in the harness program (`Generated/Entries.lean`). -/
def gtdf2Entry : Nat := (Generated.entry "gtdf2").getD 0

-- The extraction found the entry (otherwise `gtdf2Entry` would be the `getD` default).
#guard (Generated.entry "gtdf2").isSome

/-- The harness holds the code of `__gtdf2` at its entry. -/
theorem gtdf2_contains : Contains Generated.program gtdf2Entry Generated.Code.gtdf2 :=
  contains_of_chunks _ rfl (by decide) (by decide +kernel)

/-- `__gtdf2` computes `cmpGtGe r1 r2` within 22 CUs, writing no memory. -/
theorem gtdf2_impl : Satisfies Generated.program gtdf2Entry gtdf2ImplSpec :=
  gtdf2_impl_at _ _ gtdf2_contains

/-- `__gtdf2` meets `gtdf2Spec`: layer 1 (`gtdf2_impl`) and layer 2
(`cmpGtGe_range`, `cmpGtGe_gt`). -/
theorem gtdf2_verified : Verified Generated.program gtdf2Entry (gtdf2Sem.withBound gtdf2Spec.cuBound) :=
  gtdf2_verified_at _ _ gtdf2_contains

/-- Every build of `__gtdf2` must meet `gtdf2Sem`: this one does (within the harness bound). -/
theorem gtdf2_correct : Correct Generated.program gtdf2Entry gtdf2Sem :=
  gtdf2_correct_at _ _ gtdf2_contains

theorem gtdf2_cu_worst : Satisfies Generated.program gtdf2Entry gtdf2CuSpec :=
  gtdf2_cu_worst_at _ _ gtdf2_contains

theorem gtdf2_not_wrong_post :
    ¬ Correct Generated.program gtdf2Entry { gtdf2Sem with post := gtdf2PostPlusOne } :=
  gtdf2_not_wrong_post_at _ _ gtdf2_contains

theorem gtdf2_not_cu21 :
    ¬ Satisfies Generated.program gtdf2Entry { gtdf2Spec with cuBound := fun _ => 21 } :=
  gtdf2_not_cu21_at _ _ gtdf2_contains

end Builtins.Float
