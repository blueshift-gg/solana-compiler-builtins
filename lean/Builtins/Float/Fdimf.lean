import Builtins.Float.Fdimf.General
import Builtins.Float.Addsf3
import Builtins.Generated.Entries
import Builtins.LinkHarness

/-!
# `fdimf` in the harness

The link of `fdimf`'s proofs (`Builtins/Float/Fdimf/General.lean`, about any program that
holds its code and `__addsf3`'s) to the harness program: its entry (`Generated/Entries.lean`),
that the harness holds the code there (`fdimf_contains`) and its call at slot 20 reaches
`__addsf3`'s entry (`fdimf_calls`; `addsf3_contains` in `Builtins/Float/Addsf3.lean`), and
each theorem at that entry.
-/

namespace Builtins.Float

open Sbpf Ieee754

/-- The entry slot of `fdimf` in the harness program (`Generated/Entries.lean`). -/
def fdimfEntry : Nat := (Generated.entry "fdimf").getD 0

-- The extraction found the entry (otherwise `fdimfEntry` would be the `getD` default).
#guard (Generated.entry "fdimf").isSome

/-- The harness holds the code of `fdimf` at its entry. -/
theorem fdimf_contains : Contains Generated.program fdimfEntry Generated.Code.fdimf :=
  contains_of_chunks _ rfl (by decide) (by decide +kernel)

/-- Its call (slot 20) reaches `__addsf3`'s entry. -/
theorem fdimf_calls : CallsTo Generated.program (fdimfEntry + 20) addsf3Entry :=
  callsTo_of_view _ _ _ (by decide +kernel)

theorem fdimf_impl : Satisfies Generated.program fdimfEntry fdimfImplSpec :=
  fdimf_impl_at _ _ _ fdimf_contains fdimf_calls addsf3_contains

/-- `fdimf` meets `fdimfSpec`. -/
theorem fdimf_verified :
    Verified Generated.program fdimfEntry (fdimfSem.withBound fdimfSpec.cuBound) :=
  fdimf_verified_at _ _ _ fdimf_contains fdimf_calls addsf3_contains

/-- Every build of `fdimf` must meet `fdimfSem`: this one does (within the harness bound). -/
theorem fdimf_correct : Correct Generated.program fdimfEntry fdimfSem :=
  fdimf_verified.correct

/-- The post with the result plus one fails on `fdimf(3.5, 2.0)` (the result is not a NaN). -/
theorem fdimf_not_wrong_post :
    ¬ Correct Generated.program fdimfEntry { fdimfSem with post := fdimfPostPlusOne } :=
  fdimf_not_wrong_post_at _ _ _ fdimf_contains fdimf_calls addsf3_contains

/-- The worst-case input at the harness entry with `cu` CUs (`Fdimf.Worst.witnessAt`). -/
def Fdimf.Worst.witness (cu : Nat) : State :=
  argState ((Builtins.Generated.entry "fdimf").getD 0) cu 0x01000000#64 0x00ffffff#64 0 0

/-- With 104 CUs the worst input runs out before it returns. -/
theorem Fdimf.Worst.faults :
    (runRet Builtins.Generated.program 300 (Fdimf.Worst.witness 104)).isFault = true :=
  Fdimf.Worst.faults_at _ _ _ fdimf_contains fdimf_calls addsf3_contains

/-- No spec bound below 105 holds: the worst input runs out of 104 CUs, so the spec's bound
is tight. -/
theorem fdimf_not_cu104 :
    ¬ Satisfies Generated.program fdimfEntry { fdimfSpec with cuBound := fun _ => 104 } :=
  fdimf_not_cu104_at _ _ _ fdimf_contains fdimf_calls addsf3_contains

end Builtins.Float
