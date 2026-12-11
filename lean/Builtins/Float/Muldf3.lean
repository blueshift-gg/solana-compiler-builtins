import Builtins.Float.Muldf3.General
import Builtins.Float.Muldf3.Exact
import Builtins.Generated.Entries
import Builtins.LinkHarness

/-!
# `__muldf3` in the harness

The link of `__muldf3`'s proofs (`Builtins/Float/Muldf3/General.lean` and the layer 1,
`Muldf3/Layer1.lean`, `Muldf3/Exact.lean`, about any program that holds its code) to the
harness program: its entry (`Generated/Entries.lean`), that the harness holds the code there
(`muldf3_contains`, decided on the bytes), and each theorem at that entry.
-/

namespace Builtins.Float

open Sbpf Ieee754.Binary64

/-- The entry slot of `__muldf3` in the harness program (`Generated/Entries.lean`). -/
def muldf3Entry : Nat := (Generated.entry "muldf3").getD 0

-- The extraction found the entry (otherwise `muldf3Entry` would be the `getD` default).
#guard (Generated.entry "muldf3").isSome

/-- The harness holds the code of `__muldf3` at its entry. -/
theorem muldf3_contains : Contains Generated.program muldf3Entry Generated.Code.muldf3 :=
  contains_of_chunks _ rfl (by decide) (by decide +kernel)

/-- `__muldf3` computes `muldf3Impl` of its operands, within 195 CUs. -/
theorem Muldf3.muldf3_impl :
    Satisfies Builtins.Generated.program ((Builtins.Generated.entry "muldf3").getD 0)
      Muldf3.muldf3ImplSpec :=
  Muldf3.muldf3_impl_at _ _ muldf3_contains

/-- The bytecode of `__muldf3` computes `muldf3Impl (r1) (r2)` in `r0` and uses exactly
`muldf3CostOf (r1) (r2)` CUs. -/
theorem Muldf3.muldf3_cu_exact :
    Satisfies Builtins.Generated.program ((Builtins.Generated.entry "muldf3").getD 0)
      Muldf3.muldf3ExactSpec :=
  Muldf3.muldf3_cu_exact_at _ _ muldf3_contains

/-- `__muldf3` meets `muldf3Spec`. -/
theorem muldf3_verified :
    Verified Generated.program muldf3Entry (muldf3Sem.withBound muldf3Spec.cuBound) :=
  muldf3_verified_at _ _ muldf3_contains

/-- Every build of `__muldf3` must meet `muldf3Sem`: this one does (within the harness bound). -/
theorem muldf3_correct : Correct Generated.program muldf3Entry muldf3Sem :=
  muldf3_verified.correct

/-- The post with the result plus one fails on `0x1 · 0x1` (result `+0`, so `+1` is the
subnormal `0x1`, not a NaN). -/
theorem muldf3_not_wrong_post :
    ¬ Correct Generated.program muldf3Entry { muldf3Sem with post := muldf3PostPlusOne } :=
  muldf3_not_wrong_post_at _ _ muldf3_contains

/-- No spec bound below 195 holds: the worst feasible input runs out of
194 CUs, so the spec's bound is tight. -/
theorem muldf3_not_cu194 :
    ¬ Satisfies Generated.program muldf3Entry { muldf3Spec with cuBound := fun _ => 194 } :=
  muldf3_not_cu194_at _ _ muldf3_contains

end Builtins.Float
