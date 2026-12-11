import Builtins.Float.Divdf3.General
import Builtins.Float.Divdf3.Exact
import Builtins.Generated.Entries
import Builtins.LinkHarness

/-!
# `__divdf3` in the harness

The link of `__divdf3`'s proofs (`Builtins/Float/Divdf3/General.lean` and the layer 1,
`Divdf3/Layer1.lean`, `Divdf3/Exact.lean`, about any program that holds its code) to the
harness program: its entry (`Generated/Entries.lean`), that the harness holds the code there
(`divdf3_contains`, decided on the bytes), and each theorem at that entry.
-/

namespace Builtins.Float

open Sbpf Ieee754.Binary64

/-- The entry slot of `__divdf3` in the harness program (`Generated/Entries.lean`). -/
def divdf3Entry : Nat := (Generated.entry "divdf3").getD 0

-- The extraction found the entry (otherwise `divdf3Entry` would be the `getD` default).
#guard (Generated.entry "divdf3").isSome

/-- The harness holds the code of `__divdf3` at its entry. -/
theorem divdf3_contains : Contains Generated.program divdf3Entry Generated.Code.divdf3 :=
  contains_of_chunks _ rfl (by decide) (by decide +kernel)

/-- The bytecode of `__divdf3` computes `divdf3Impl (r1) (r2)` in `r0`, within 197 CUs. -/
theorem Divdf3.divdf3_impl :
    Satisfies Builtins.Generated.program ((Builtins.Generated.entry "divdf3").getD 0)
      Divdf3.divdf3ImplSpec :=
  Divdf3.divdf3_impl_at _ _ divdf3_contains

/-- The bytecode of `__divdf3` computes `divdf3Impl (r1) (r2)` in `r0` and uses exactly
`divdf3CostOf (r1) (r2)` CUs. -/
theorem Divdf3.divdf3_cu_exact :
    Satisfies Builtins.Generated.program ((Builtins.Generated.entry "divdf3").getD 0)
      Divdf3.divdf3ExactSpec :=
  Divdf3.divdf3_cu_exact_at _ _ divdf3_contains

/-- `__divdf3` meets `divdf3Spec`. -/
theorem divdf3_verified :
    Verified Generated.program divdf3Entry (divdf3Sem.withBound divdf3Spec.cuBound) :=
  divdf3_verified_at _ _ divdf3_contains

/-- Every build of `__divdf3` must meet `divdf3Sem`: this one does (within the harness bound). -/
theorem divdf3_correct : Correct Generated.program divdf3Entry divdf3Sem :=
  divdf3_verified.correct

/-- The post with the result plus one fails on `1.0 / 3.0` (the result is not a NaN). -/
theorem divdf3_not_wrong_post :
    ¬ Correct Generated.program divdf3Entry { divdf3Sem with post := divdf3PostPlusOne } :=
  divdf3_not_wrong_post_at _ _ divdf3_contains

/-- No spec bound below 197 holds: the worst feasible input runs out of
196 CUs, so the spec's bound is exact. -/
theorem divdf3_not_cu196 :
    ¬ Satisfies Generated.program divdf3Entry { divdf3Spec with cuBound := fun _ => 196 } :=
  divdf3_not_cu196_at _ _ divdf3_contains

end Builtins.Float
