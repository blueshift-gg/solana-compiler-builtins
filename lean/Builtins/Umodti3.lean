import Builtins.Umodti3.General
import Builtins.Umodti3.Mag
import Builtins.Generated.Entries
import Builtins.LinkHarness

/-!
# `__umodti3` in the harness

The link of `__umodti3`'s proofs (`Builtins/Umodti3/General.lean` and
`Builtins/Umodti3/Mag.lean`, about any program that holds its code) to the harness program:
its entry (`Generated/Entries.lean`), that the harness holds the code there
(`umodti3_contains`, decided on the bytes), and each theorem at that entry. The refutations
are stated in `Builtins/Umodti3Worst.lean`.
-/

open Sbpf

namespace Builtins.Umodti3

/-- The entry slot of `__umodti3` in the harness program (`Generated/Entries.lean`). -/
def entry : Nat := (Generated.entry "umodti3").getD 0

-- The extraction found the entry (otherwise the proofs would be about slot 0, the
-- `getD` default).
#guard (Builtins.Generated.entry "umodti3").isSome

/-- The harness holds the code of `__umodti3` at its entry. -/
theorem umodti3_contains : Contains Generated.program entry Generated.Code.umodti3 :=
  contains_of_chunks _ rfl (by decide) (by decide +kernel)

theorem satisfies :
    Satisfies Builtins.Generated.program ((Builtins.Generated.entry "umodti3").getD 0) spec :=
  satisfies_at _ _ umodti3_contains

/-- `__umodti3` meets `specT`: at most `T37` CUs. -/
theorem satisfiesT :
    Satisfies Builtins.Generated.program ((Builtins.Generated.entry "umodti3").getD 0) specT :=
  satisfiesT_at _ _ umodti3_contains

end Builtins.Umodti3

namespace Builtins

open Builtins.Umodti3

/-- `__umodti3` meets its spec, non-vacuously. -/
theorem umodti3_verified :
    Verified Builtins.Generated.program ((Builtins.Generated.entry "umodti3").getD 0) (umodti3Sem.withBound Umodti3.spec.cuBound) :=
  umodti3_verified_at _ _ umodti3_contains

/-- Every build of `__umodti3` must meet `umodti3Sem`: this one does (within the harness bound). -/
theorem umodti3_correct : Correct Builtins.Generated.program ((Builtins.Generated.entry "umodti3").getD 0) umodti3Sem :=
  umodti3_correct_at _ _ umodti3_contains

end Builtins
