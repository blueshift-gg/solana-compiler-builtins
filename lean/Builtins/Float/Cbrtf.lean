import Builtins.Float.Cbrtf.General
import Builtins.Generated.Entries
import Builtins.LinkHarness

/-!
# `cbrtf` in the harness

The link of `cbrtf`'s proofs (`Builtins/Float/Cbrtf/General.lean`, about any program that holds
its code) to the harness program: its entry (`Generated/Entries.lean`), that the harness holds
the code there (`cbrtf_contains`, decided on the bytes), and each theorem at that entry.
-/

namespace Builtins.Float

open Sbpf Ieee754

/-- The entry slot of `cbrtf` in the harness program (`Generated/Entries.lean`). -/
def cbrtfEntry : Nat := (Generated.entry "cbrtf").getD 0

-- The extraction found the entry (otherwise `cbrtfEntry` would be the `getD` default).
#guard (Generated.entry "cbrtf").isSome

/-- The harness holds the code of `cbrtf` at its entry. -/
theorem cbrtf_contains : Contains Generated.program cbrtfEntry Generated.Code.cbrtf :=
  contains_of_chunks _ rfl (by decide) (by decide +kernel)

/-- Layer 1: the bytecode computes `cbrtfImpl r1` within 75 CUs. -/
theorem cbrtf_impl : Satisfies Generated.program cbrtfEntry cbrtfImplSpec :=
  cbrtf_impl_at _ _ cbrtf_contains

/-- `cbrtf` meets `cbrtfSpec`: layer 1 (`cbrtf_impl`) and layer 2 (`cbrtfImpl_agrees`). -/
theorem cbrtf_verified :
    Verified Generated.program cbrtfEntry (cbrtfSem.withBound cbrtfSpec.cuBound) :=
  cbrtf_verified_at _ _ cbrtf_contains

/-- Every build of `cbrtf` must meet `cbrtfSem`: this one does (within the harness bound). -/
theorem cbrtf_correct : Correct Generated.program cbrtfEntry cbrtfSem :=
  cbrtf_correct_at _ _ cbrtf_contains

theorem cbrtf_not_wrong_post :
    ¬ Correct Generated.program cbrtfEntry { cbrtfSem with post := cbrtfPostPlusOne } :=
  cbrtf_not_wrong_post_at _ _ cbrtf_contains

/-- With 74 CUs the worst input `0x3` runs out before it returns. -/
theorem cbrtf_faults :
    (runRet Generated.program 300 (argState cbrtfEntry 74 0x3#64 0 0 0)).isFault = true :=
  cbrtf_faults_at _ _ cbrtf_contains

/-- No spec bound below 75 holds: the worst input runs out of 74 CUs, so the spec's bound
is exact. -/
theorem cbrtf_not_cu74 :
    ¬ Satisfies Generated.program cbrtfEntry { cbrtfSpec with cuBound := fun _ => 74 } :=
  cbrtf_not_cu74_at _ _ cbrtf_contains

end Builtins.Float
