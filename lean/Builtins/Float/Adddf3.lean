import Builtins.Float.Adddf3.General
import Builtins.Float.Adddf3.Swap
import Builtins.Generated.Entries
import Builtins.LinkHarness

/-!
# `__adddf3` in the harness

The link of `__adddf3`'s proofs (`Builtins/Float/Adddf3/General.lean` and the layer 1,
`Adddf3/Layer1.lean`, `Adddf3/Swap.lean`, about any program that holds its code) to the
harness program: its entry (`Generated/Entries.lean`), that the harness holds the code there
(`adddf3_contains`, decided on the bytes), and each theorem at that entry.
-/

namespace Builtins.Float

open Sbpf Ieee754.Binary64

/-- The entry slot of `__adddf3` in the harness program (`Generated/Entries.lean`). -/
def adddf3Entry : Nat := (Generated.entry "adddf3").getD 0

-- The extraction found the entry (otherwise `adddf3Entry` would be the `getD` default).
#guard (Generated.entry "adddf3").isSome

/-- The harness holds the code of `__adddf3` at its entry. -/
theorem adddf3_contains : Contains Generated.program adddf3Entry Generated.Code.adddf3 :=
  contains_of_chunks _ rfl (by decide) (by decide +kernel)

/-- `__adddf3` computes `adddf3Impl r1 r2` into `r0`, writes no memory, and takes at most
236 CUs. -/
theorem Adddf3.adddf3_impl :
    Satisfies Builtins.Generated.program ((Builtins.Generated.entry "adddf3").getD 0)
      Adddf3.adddf3ImplSpec :=
  Adddf3.adddf3_impl_at _ _ adddf3_contains

/-- `__adddf3` computes `adddf3Impl r1 r2` into `r0`, writes no memory, and takes at most
234 CUs if `|r1| < |r2|`, else 236. -/
theorem Adddf3.adddf3_impl_swap :
    Satisfies Builtins.Generated.program ((Builtins.Generated.entry "adddf3").getD 0)
      Adddf3.adddf3SwapSpec :=
  Adddf3.adddf3_impl_swap_at _ _ adddf3_contains

/-- `__adddf3` meets `adddf3Spec`. -/
theorem adddf3_verified :
    Verified Generated.program adddf3Entry (adddf3Sem.withBound adddf3Spec.cuBound) :=
  adddf3_verified_at _ _ adddf3_contains

/-- Every build of `__adddf3` must meet `adddf3Sem`: this one does (within the harness bound). -/
theorem adddf3_correct : Correct Generated.program adddf3Entry adddf3Sem :=
  adddf3_verified.correct

/-- The post with the result plus one fails on `1.0 + 2.0` (the result is not a NaN). -/
theorem adddf3_not_wrong_post :
    ¬ Correct Generated.program adddf3Entry { adddf3Sem with post := adddf3PostPlusOne } :=
  adddf3_not_wrong_post_at _ _ adddf3_contains

/-- No spec bound below 236 holds: the worst feasible input runs out of 235 CUs, so the
spec's bound is tight. -/
theorem adddf3_not_cu235 :
    ¬ Satisfies Generated.program adddf3Entry { adddf3Spec with cuBound := fun _ => 235 } :=
  adddf3_not_cu235_at _ _ adddf3_contains

end Builtins.Float
