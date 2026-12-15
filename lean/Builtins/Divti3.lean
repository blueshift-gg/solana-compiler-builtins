import Builtins.Divti3.General
import Builtins.Udivti3
import Builtins.Generated.Entries
import Builtins.LinkHarness

/-!
# `__divti3` in the harness

The link of `__divti3`'s proofs (`Builtins/Divti3/General.lean`, about any program that holds
its code and `__udivti3`'s) to the harness program: its entry (`Generated/Entries.lean`), that
the harness holds the code there (`divti3_contains`) and its call at slot 14 reaches
`__udivti3`'s entry (`divti3_calls`; `udivti3_contains` in `Builtins/Udivti3.lean`), and each
theorem at that entry.
-/

open Sbpf

namespace Builtins.Divti3

/-- The entry slot of `__divti3` in the harness program (`Generated/Entries.lean`). -/
def entry : Nat := (Generated.entry "divti3").getD 0

-- The extraction found the entry (otherwise the proofs would be about slot 0, the
-- `getD` default).
#guard (Builtins.Generated.entry "divti3").isSome

/-- The harness holds the code of `__divti3` at its entry. -/
theorem divti3_contains : Contains Generated.program entry Generated.Code.divti3 :=
  contains_of_chunks _ rfl (by decide) (by decide +kernel)

/-- Its call (slot 14) reaches `__udivti3`'s entry. -/
theorem divti3_calls : CallsTo Generated.program (entry + 14) Udivti3.entry :=
  callsTo_of_view _ _ _ (by decide +kernel)

/-- `__divti3` returns `a.sdiv b` within 259 CUs. -/
theorem impl : Satisfies Generated.program entry implSpec :=
  impl_at _ _ _ divti3_contains divti3_calls Udivti3.udivti3_contains

end Builtins.Divti3

namespace Builtins

open Builtins.Divti3

/-- `__divti3` meets its spec, non-vacuously. -/
theorem divti3_verified :
    Verified Builtins.Generated.program ((Builtins.Generated.entry "divti3").getD 0)
      (divti3Sem.withBound Divti3.spec.cuBound) :=
  divti3_verified_at _ _ _ divti3_contains divti3_calls Udivti3.udivti3_contains

/-- Every build of `__divti3` must meet `divti3Sem`: this one does (within the harness bound). -/
theorem divti3_correct :
    Correct Builtins.Generated.program ((Builtins.Generated.entry "divti3").getD 0) divti3Sem :=
  divti3_verified.correct

theorem divti3_not_wrong_post :
    ¬ Correct Builtins.Generated.program ((Builtins.Generated.entry "divti3").getD 0)
      { divti3Sem with post := divti3PostPlusOne } :=
  divti3_not_wrong_post_at _ _ _ divti3_contains divti3_calls Udivti3.udivti3_contains

/-- The bound is tight: the costliest input (`Builtins/Divti3/Worst.lean`) runs out of 258
CUs, so no bound below 259 holds. -/
theorem divti3_not_cu258 :
    ¬ Satisfies Builtins.Generated.program ((Builtins.Generated.entry "divti3").getD 0)
      { Divti3.spec with cuBound := fun _ => 258 } :=
  divti3_not_cu258_at _ _ _ divti3_contains divti3_calls Udivti3.udivti3_contains

/-- No bound below 258 holds either (`divti3_not_cu258`; the costliest input found before the
bound was tight cost 258). -/
theorem divti3_not_cu257 :
    ¬ Satisfies Builtins.Generated.program ((Builtins.Generated.entry "divti3").getD 0)
      { Divti3.spec with cuBound := fun _ => 257 } :=
  divti3_not_cu257_at _ _ _ divti3_contains divti3_calls Udivti3.udivti3_contains

end Builtins
