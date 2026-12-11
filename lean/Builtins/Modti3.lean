import Builtins.Modti3.General
import Builtins.Umodti3
import Builtins.Generated.Entries
import Builtins.LinkHarness

/-!
# `__modti3` in the harness

The link of `__modti3`'s proofs (`Builtins/Modti3/General.lean`, about any program that holds
its code and `__umodti3`'s) to the harness program: its entry (`Generated/Entries.lean`), that
the harness holds the code there (`modti3_contains`) and its call at slot 14 reaches
`__umodti3`'s entry (`modti3_calls`; `umodti3_contains` in `Builtins/Umodti3.lean`), and each
theorem at that entry.
-/

open Sbpf

namespace Builtins.Modti3

/-- The entry slot of `__modti3` in the harness program (`Generated/Entries.lean`). -/
def entry : Nat := (Generated.entry "modti3").getD 0

-- The extraction found the entry (otherwise the proofs would be about slot 0, the
-- `getD` default).
#guard (Builtins.Generated.entry "modti3").isSome

/-- The harness holds the code of `__modti3` at its entry. -/
theorem modti3_contains : Contains Generated.program entry Generated.Code.modti3 :=
  contains_of_chunks _ rfl (by decide) (by decide +kernel)

/-- Its call (slot 14) reaches `__umodti3`'s entry. -/
theorem modti3_calls : CallsTo Generated.program (entry + 14) Umodti3.entry :=
  callsTo_of_view _ _ _ (by decide +kernel)

/-- `__modti3` returns `a.srem b` within 271 CUs. -/
theorem impl : Satisfies Generated.program entry implSpec :=
  impl_at _ _ _ modti3_contains modti3_calls Umodti3.umodti3_contains

end Builtins.Modti3

namespace Builtins

open Builtins.Modti3

/-- `__modti3` meets its spec, non-vacuously. -/
theorem modti3_verified :
    Verified Builtins.Generated.program ((Builtins.Generated.entry "modti3").getD 0)
      (modti3Sem.withBound Modti3.spec.cuBound) :=
  modti3_verified_at _ _ _ modti3_contains modti3_calls Umodti3.umodti3_contains

/-- Every build of `__modti3` must meet `modti3Sem`: this one does (within the harness bound). -/
theorem modti3_correct :
    Correct Builtins.Generated.program ((Builtins.Generated.entry "modti3").getD 0) modti3Sem :=
  modti3_verified.correct

theorem modti3_not_wrong_post :
    ¬ Correct Builtins.Generated.program ((Builtins.Generated.entry "modti3").getD 0)
      { modti3Sem with post := modti3PostPlusOne } :=
  modti3_not_wrong_post_at _ _ _ modti3_contains modti3_calls Umodti3.umodti3_contains

/-- The bound is tight: the costliest input (`Builtins/Modti3/Worst.lean`) runs out of 270
CUs, so no bound below 271 holds. -/
theorem modti3_not_cu270 :
    ¬ Satisfies Builtins.Generated.program ((Builtins.Generated.entry "modti3").getD 0)
      { Modti3.spec with cuBound := fun _ => 270 } :=
  modti3_not_cu270_at _ _ _ modti3_contains modti3_calls Umodti3.umodti3_contains

/-- No bound below 270 holds either (`modti3_not_cu270`; the costliest input found before the
bound was tight cost 270). -/
theorem modti3_not_cu269 :
    ¬ Satisfies Builtins.Generated.program ((Builtins.Generated.entry "modti3").getD 0)
      { Modti3.spec with cuBound := fun _ => 269 } :=
  modti3_not_cu269_at _ _ _ modti3_contains modti3_calls Umodti3.umodti3_contains

end Builtins
