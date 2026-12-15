import Builtins.Float.Subsf3.General
import Builtins.Float.Addsf3
import Builtins.Generated.Entries
import Builtins.LinkHarness

/-!
# `__subsf3` in the harness

The link of `__subsf3`'s proofs (`Builtins/Float/Subsf3/General.lean`, about any program that
holds its code and `__addsf3`'s) to the harness program: its entry (`Generated/Entries.lean`),
that the harness holds the code there (`subsf3_contains`) and its call at slot 1 reaches
`__addsf3`'s entry (`subsf3_calls`; `addsf3_contains` in `Builtins/Float/Addsf3.lean`), and
each theorem at that entry.
-/

namespace Builtins.Float

open Sbpf Ieee754

/-- The entry slot of `__subsf3` in the harness program (`Generated/Entries.lean`). -/
def subsf3Entry : Nat := (Generated.entry "subsf3").getD 0

-- The extraction found the entry (otherwise `subsf3Entry` would be the `getD` default).
#guard (Generated.entry "subsf3").isSome

/-- The harness holds the code of `__subsf3` at its entry. -/
theorem subsf3_contains : Contains Generated.program subsf3Entry Generated.Code.subsf3 :=
  contains_of_chunks _ rfl (by decide) (by decide +kernel)

/-- Its call (slot 1) reaches `__addsf3`'s entry. -/
theorem subsf3_calls : CallsTo Generated.program (subsf3Entry + 1) addsf3Entry :=
  callsTo_of_view _ _ _ (by decide +kernel)

/-- `__subsf3` returns `addsfImpl a (b ^ 0xffffffff80000000)` within 90 CUs. -/
theorem subsf3_impl : Satisfies Generated.program subsf3Entry subsf3ImplSpec :=
  subsf3_impl_at _ _ _ subsf3_contains subsf3_calls addsf3_contains

/-- `__subsf3` meets `subsf3Spec`. -/
theorem subsf3_verified :
    Verified Generated.program subsf3Entry (subsf3Sem.withBound subsf3Spec.cuBound) :=
  subsf3_verified_at _ _ _ subsf3_contains subsf3_calls addsf3_contains

/-- Every build of `__subsf3` must meet `subsf3Sem`: this one does (within the harness bound). -/
theorem subsf3_correct : Correct Generated.program subsf3Entry subsf3Sem :=
  subsf3_verified.correct

/-- The post with the result plus one fails on `1.0 - 2.0` (the result is not a NaN). -/
theorem subsf3_not_wrong_post :
    ¬ Correct Generated.program subsf3Entry { subsf3Sem with post := subsf3PostPlusOne } :=
  subsf3_not_wrong_post_at _ _ _ subsf3_contains subsf3_calls addsf3_contains

/-- No spec bound below 90 holds: the worst input runs out of 89 CUs, so the spec's bound
is tight. -/
theorem subsf3_not_cu89 :
    ¬ Satisfies Generated.program subsf3Entry { subsf3Spec with cuBound := fun _ => 89 } :=
  subsf3_not_cu89_at _ _ _ subsf3_contains subsf3_calls addsf3_contains

end Builtins.Float
