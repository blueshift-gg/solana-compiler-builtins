import Builtins.Float.Cbrt.General
import Builtins.Generated.Entries
import Builtins.LinkHarness

/-!
# `cbrt` in the harness

The link of `cbrt`'s proofs (`Builtins/Float/Cbrt/General.lean`, about any program that holds
its code) to the harness program: its entry (`Generated/Entries.lean`), that the harness holds
the code there (`cbrt_contains`, decided on the bytes), and each theorem at that entry.
-/

namespace Builtins.Float

open Sbpf Ieee754

/-- The entry slot of `cbrt` in the harness program (`Generated/Entries.lean`). -/
def cbrtEntry : Nat := (Generated.entry "cbrt").getD 0

-- The extraction found the entry (otherwise `cbrtEntry` would be the `getD` default).
#guard (Generated.entry "cbrt").isSome

/-- The harness holds the code of `cbrt` at its entry. -/
theorem cbrt_contains : Contains Generated.program cbrtEntry Generated.Code.cbrt :=
  contains_of_chunks _ rfl (by decide) (by decide +kernel)

/-- Layer 1: the bytecode computes `cbrtImpl r1` within 142 CUs. -/
theorem cbrt_impl : Satisfies Generated.program cbrtEntry cbrtImplSpec :=
  cbrt_impl_at _ _ cbrt_contains

/-- `cbrt` meets `cbrtSpec`: layer 1 (`cbrt_impl`) and layer 2 (`cbrtImpl_agrees`). -/
theorem cbrt_verified : Verified Generated.program cbrtEntry (cbrtSem.withBound cbrtSpec.cuBound) :=
  cbrt_verified_at _ _ cbrt_contains

/-- Every build of `cbrt` must meet `cbrtSem`: this one does (within the harness bound). -/
theorem cbrt_correct : Correct Generated.program cbrtEntry cbrtSem :=
  cbrt_correct_at _ _ cbrt_contains

theorem cbrt_not_wrong_post :
    ¬ Correct Generated.program cbrtEntry { cbrtSem with post := cbrtPostPlusOne } :=
  cbrt_not_wrong_post_at _ _ cbrt_contains

/-- With 141 CUs the worst input `0x40` runs out before it returns. -/
theorem cbrt_faults :
    (runRet Generated.program 300 (argState cbrtEntry 141 0x40#64 0 0 0)).isFault = true :=
  cbrt_faults_at _ _ cbrt_contains

/-- No spec bound below 142 holds: the worst input runs out of 141 CUs, so the spec's bound
is exact. -/
theorem cbrt_not_cu141 :
    ¬ Satisfies Generated.program cbrtEntry { cbrtSpec with cuBound := fun _ => 141 } :=
  cbrt_not_cu141_at _ _ cbrt_contains

end Builtins.Float
