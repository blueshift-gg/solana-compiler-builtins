import Builtins.Float.Sqrtf.General
import Builtins.Generated.Entries
import Builtins.LinkHarness

/-!
# `sqrtf` in the harness

The link of `sqrtf`'s proofs (`Builtins/Float/Sqrtf/General.lean`, about any program that holds
its code) to the harness program: its entry (`Generated/Entries.lean`), that the harness holds
the code there (`sqrtf_contains`, decided on the bytes), and each theorem at that entry.
-/

namespace Builtins.Float

open Sbpf Ieee754

/-- The entry slot of `sqrtf` in the harness program (`Generated/Entries.lean`). -/
def sqrtfEntry : Nat := (Generated.entry "sqrtf").getD 0

-- The extraction found the entry (otherwise `sqrtfEntry` would be the `getD` default).
#guard (Generated.entry "sqrtf").isSome

/-- The harness holds the code of `sqrtf` at its entry. -/
theorem sqrtf_contains : Contains Generated.program sqrtfEntry Generated.Code.sqrtf :=
  contains_of_chunks _ rfl (by decide) (by decide +kernel)

/-- Layer 1: the bytecode computes `sqrtfImpl r1` within 60 CUs. -/
theorem sqrtf_impl : Satisfies Generated.program sqrtfEntry sqrtfImplSpec :=
  sqrtf_impl_at _ _ sqrtf_contains

/-- `sqrtf` meets `sqrtfSpec`: layer 1 (`sqrtf_impl`) and layer 2 (`sqrtfImpl_agrees`). -/
theorem sqrtf_verified :
    Verified Generated.program sqrtfEntry (sqrtfSem.withBound sqrtfSpec.cuBound) :=
  sqrtf_verified_at _ _ sqrtf_contains

/-- Every build of `sqrtf` must meet `sqrtfSem`: this one does (within the harness bound). -/
theorem sqrtf_correct : Correct Generated.program sqrtfEntry sqrtfSem :=
  sqrtf_correct_at _ _ sqrtf_contains

theorem sqrtf_not_wrong_post :
    ¬ Correct Generated.program sqrtfEntry { sqrtfSem with post := sqrtfPostPlusOne } :=
  sqrtf_not_wrong_post_at _ _ sqrtf_contains

/-- With 59 CUs the worst input `0x2` runs out before it returns. -/
theorem sqrtf_faults :
    (runRet Generated.program 300 (argState sqrtfEntry 59 0x2#64 0 0 0)).isFault = true :=
  sqrtf_faults_at _ _ sqrtf_contains

/-- No spec bound below 60 holds: the worst feasible input runs out of 59 CUs, so the
spec's bound is exact. -/
theorem sqrtf_not_cu59 :
    ¬ Satisfies Generated.program sqrtfEntry { sqrtfSpec with cuBound := fun _ => 59 } :=
  sqrtf_not_cu59_at _ _ sqrtf_contains

end Builtins.Float
