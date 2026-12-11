import Builtins.Float.Divsf3.General
import Builtins.Float.Divsf3.Exact
import Builtins.Generated.Entries
import Builtins.LinkHarness

/-!
# `__divsf3` in the harness

The link of `__divsf3`'s proofs (`Builtins/Float/Divsf3/General.lean`, the layer 1
`Divsf3/Layer1.lean` and the exact cost `Divsf3/Exact.lean`, about any program that holds its
code) to the harness program: its entry (`Generated/Entries.lean`), that the harness holds the
code there (`divsf3_contains`, decided on the bytes), and each theorem at that entry.
-/

namespace Builtins.Float

open Sbpf Ieee754

/-- The entry slot of `__divsf3` in the harness program (`Generated/Entries.lean`). -/
def divsf3Entry : Nat := (Generated.entry "divsf3").getD 0

-- The extraction found the entry (otherwise `divsf3Entry` would be the `getD` default).
#guard (Generated.entry "divsf3").isSome

/-- The harness holds the code of `__divsf3` at its entry. -/
theorem divsf3_contains : Contains Generated.program divsf3Entry Generated.Code.divsf3 :=
  contains_of_chunks _ rfl (by decide) (by decide +kernel)

/-- The bytecode of `__divsf3` computes `divsf3Impl (r1) (r2)` in `r0`, within 84 CUs. -/
theorem Divsf3.divsf3_impl :
    Satisfies Builtins.Generated.program ((Builtins.Generated.entry "divsf3").getD 0)
      Divsf3.divsf3ImplSpec :=
  Divsf3.divsf3_impl_at _ _ divsf3_contains

/-- The bytecode of `__divsf3` computes `divsf3Impl (r1) (r2)` in `r0` and uses exactly
`divsf3CostOf (r1) (r2)` CUs. -/
theorem Divsf3.divsf3_cu_exact :
    Satisfies Builtins.Generated.program ((Builtins.Generated.entry "divsf3").getD 0)
      Divsf3.divsf3ExactSpec :=
  Divsf3.divsf3_cu_exact_at _ _ divsf3_contains

/-- `__divsf3` meets `divsf3Spec`. -/
theorem divsf3_verified :
    Verified Generated.program divsf3Entry (divsf3Sem.withBound divsf3Spec.cuBound) :=
  divsf3_verified_at _ _ divsf3_contains

/-- Every build of `__divsf3` must meet `divsf3Sem`: this one does (within the harness bound). -/
theorem divsf3_correct : Correct Generated.program divsf3Entry divsf3Sem :=
  divsf3_verified.correct

/-- The post with the result plus one fails on `1.0 / 3.0`. -/
theorem divsf3_not_wrong_post :
    ¬ Correct Generated.program divsf3Entry { divsf3Sem with post := divsf3PostPlusOne } :=
  divsf3_not_wrong_post_at _ _ divsf3_contains

/-- No spec bound below 84 holds: the worst feasible input runs out of 83 CUs, so the
spec's bound is exact. -/
theorem divsf3_not_cu83 :
    ¬ Satisfies Generated.program divsf3Entry { divsf3Spec with cuBound := fun _ => 83 } :=
  divsf3_not_cu83_at _ _ divsf3_contains

end Builtins.Float
