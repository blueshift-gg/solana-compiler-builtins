import Builtins.Float.Subdf3.General
import Builtins.Float.Adddf3
import Builtins.Generated.Entries
import Builtins.LinkHarness

/-!
# `__subdf3` in the harness

The link of `__subdf3`'s proofs (`Builtins/Float/Subdf3/General.lean`, about any program that
holds its code and `__adddf3`'s) to the harness program: its entry (`Generated/Entries.lean`),
that the harness holds the code there (`subdf3_contains`) and its call at slot 3 reaches
`__adddf3`'s entry (`subdf3_calls`; `adddf3_contains` in `Builtins/Float/Adddf3.lean`), and
each theorem at that entry.
-/

namespace Builtins.Float

open Sbpf Ieee754.Binary64

/-- The entry slot of `__subdf3` in the harness program (`Generated/Entries.lean`). -/
def subdf3Entry : Nat := (Generated.entry "subdf3").getD 0

-- The extraction found the entry (otherwise `subdf3Entry` would be the `getD` default).
#guard (Generated.entry "subdf3").isSome

/-- The harness holds the code of `__subdf3` at its entry. -/
theorem subdf3_contains : Contains Generated.program subdf3Entry Generated.Code.subdf3 :=
  contains_of_chunks _ rfl (by decide) (by decide +kernel)

/-- Its call (slot 3) reaches `__adddf3`'s entry. -/
theorem subdf3_calls : CallsTo Generated.program (subdf3Entry + 3) adddf3Entry :=
  callsTo_of_view _ _ _ (by decide +kernel)

/-- `__subdf3` returns `adddf3Impl a (b ^ SIGN_BIT)` within 240 CUs. -/
theorem subdf3_impl : Satisfies Generated.program subdf3Entry subdf3ImplSpec :=
  subdf3_impl_at _ _ _ subdf3_contains subdf3_calls adddf3_contains

/-- `__subdf3` meets `subdf3Spec`. -/
theorem subdf3_verified :
    Verified Generated.program subdf3Entry (subdf3Sem.withBound subdf3Spec.cuBound) :=
  subdf3_verified_at _ _ _ subdf3_contains subdf3_calls adddf3_contains

/-- Every build of `__subdf3` must meet `subdf3Sem`: this one does (within the harness bound). -/
theorem subdf3_correct : Correct Generated.program subdf3Entry subdf3Sem :=
  subdf3_verified.correct

/-- The post with the result plus one fails on `1.0 - 2.0` (the result is not a NaN). -/
theorem subdf3_not_wrong_post :
    ¬ Correct Generated.program subdf3Entry { subdf3Sem with post := subdf3PostPlusOne } :=
  subdf3_not_wrong_post_at _ _ _ subdf3_contains subdf3_calls adddf3_contains

/-- No spec bound below 240 holds: the worst feasible input runs out of 239 CUs, so the
spec's bound is tight. -/
theorem subdf3_not_cu239 :
    ¬ Satisfies Generated.program subdf3Entry { subdf3Spec with cuBound := fun _ => 239 } :=
  subdf3_not_cu239_at _ _ _ subdf3_contains subdf3_calls adddf3_contains

end Builtins.Float
