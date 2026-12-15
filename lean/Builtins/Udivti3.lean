import Builtins.Udivti3.General
import Builtins.Udivti3.Mag
import Builtins.Generated.Entries
import Builtins.LinkHarness

/-!
# `__udivti3` in the harness

The link of `__udivti3`'s proofs (`Builtins/Udivti3/General.lean` and
`Builtins/Udivti3/Mag.lean`, about any program that holds its code) to the harness program:
its entry (`Generated/Entries.lean`), that the harness holds the code there
(`udivti3_contains`, decided on the bytes), and each theorem at that entry. The refutations
are stated in `Builtins/Udivti3Worst.lean`.
-/

open Sbpf

namespace Builtins.Udivti3

/-- The entry slot of `__udivti3` in the harness program (`Generated/Entries.lean`). -/
def entry : Nat := (Generated.entry "udivti3").getD 0

-- The extraction found the entry (otherwise the proofs would be about slot 0, the
-- `getD` default).
#guard (Builtins.Generated.entry "udivti3").isSome

/-- The harness holds the code of `__udivti3` at its entry. -/
theorem udivti3_contains : Contains Generated.program entry Generated.Code.udivti3 :=
  contains_of_chunks _ rfl (by decide) (by decide +kernel)

theorem satisfies :
    Satisfies Builtins.Generated.program ((Builtins.Generated.entry "udivti3").getD 0) spec :=
  satisfies_at _ _ udivti3_contains

/-- `__udivti3` meets `specMag`: at most 241 CUs on dividends with `n_hi ≤ 2^63` (240 off the
quotient paths). -/
theorem satisfiesMag :
    Satisfies Builtins.Generated.program ((Builtins.Generated.entry "udivti3").getD 0) specMag :=
  satisfiesMag_at _ _ udivti3_contains

end Builtins.Udivti3

namespace Builtins

open Builtins.Udivti3

/-- `__udivti3` meets its spec, non-vacuously. -/
theorem udivti3_verified :
    Verified Builtins.Generated.program ((Builtins.Generated.entry "udivti3").getD 0) (udivti3Sem.withBound Udivti3.spec.cuBound) :=
  udivti3_verified_at _ _ udivti3_contains

/-- Every build of `__udivti3` must meet `udivti3Sem`: this one does (within the harness bound). -/
theorem udivti3_correct : Correct Builtins.Generated.program ((Builtins.Generated.entry "udivti3").getD 0) udivti3Sem :=
  udivti3_correct_at _ _ udivti3_contains

end Builtins
