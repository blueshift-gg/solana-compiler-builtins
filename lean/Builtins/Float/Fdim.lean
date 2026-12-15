import Builtins.Float.Fdim.General
import Builtins.Float.Adddf3
import Builtins.Generated.Entries
import Builtins.LinkHarness

/-!
# `fdim` in the harness

The link of `fdim`'s proofs (`Builtins/Float/Fdim/General.lean`, about any program that holds
its code and `__adddf3`'s) to the harness program: its entry (`Generated/Entries.lean`), that
the harness holds the code there (`fdim_contains`) and its call at slot 21 reaches
`__adddf3`'s entry (`fdim_calls`; `adddf3_contains` in `Builtins/Float/Adddf3.lean`), and each
theorem at that entry.
-/

namespace Builtins.Float

open Sbpf Ieee754.Binary64

/-- The entry slot of `fdim` in the harness program (`Generated/Entries.lean`). -/
def fdimEntry : Nat := (Generated.entry "fdim").getD 0

-- The extraction found the entry (otherwise `fdimEntry` would be the `getD` default).
#guard (Generated.entry "fdim").isSome

/-- The harness holds the code of `fdim` at its entry. -/
theorem fdim_contains : Contains Generated.program fdimEntry Generated.Code.fdim :=
  contains_of_chunks _ rfl (by decide) (by decide +kernel)

/-- Its call (slot 21) reaches `__adddf3`'s entry. -/
theorem fdim_calls : CallsTo Generated.program (fdimEntry + 21) adddf3Entry :=
  callsTo_of_view _ _ _ (by decide +kernel)

theorem fdim_impl : Satisfies Generated.program fdimEntry fdimImplSpec :=
  fdim_impl_at _ _ _ fdim_contains fdim_calls adddf3_contains

/-- `fdim` meets `fdimSpec`. -/
theorem fdim_verified : Verified Generated.program fdimEntry (fdimSem.withBound fdimSpec.cuBound) :=
  fdim_verified_at _ _ _ fdim_contains fdim_calls adddf3_contains

/-- Every build of `fdim` must meet `fdimSem`: this one does (within the harness bound). -/
theorem fdim_correct : Correct Generated.program fdimEntry fdimSem :=
  fdim_verified.correct

/-- The post with the result plus one fails on `fdim(3.5, 2.0)` (the result is not a NaN). -/
theorem fdim_not_wrong_post :
    ¬ Correct Generated.program fdimEntry { fdimSem with post := fdimPostPlusOne } :=
  fdim_not_wrong_post_at _ _ _ fdim_contains fdim_calls adddf3_contains

/-- No spec bound below 251 holds: the worst feasible input runs out of 250 CUs, so the
spec's bound is tight. -/
theorem fdim_not_cu250 :
    ¬ Satisfies Generated.program fdimEntry { fdimSpec with cuBound := fun _ => 250 } :=
  fdim_not_cu250_at _ _ _ fdim_contains fdim_calls adddf3_contains

/-- The worst-case input as a concrete call entry at the harness entry with `cu` CUs. -/
def Fdim.Worst.witness (cu : Nat) : State := Fdim.Worst.witnessAt fdimEntry cu

/-- With 250 CUs the worst input runs out before it returns (`Fdim/Worst.lean`). -/
theorem Fdim.Worst.faults :
    (runRet Builtins.Generated.program 300 (Fdim.Worst.witness 250)).isFault = true :=
  Fdim.Worst.faults_at _ _ _ fdim_contains fdim_calls adddf3_contains

end Builtins.Float
