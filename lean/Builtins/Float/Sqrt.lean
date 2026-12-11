import Builtins.Float.Sqrt.General
import Builtins.Generated.Entries
import Builtins.LinkHarness

/-!
# `sqrt` in the harness

The link of `sqrt`'s proofs (`Builtins/Float/Sqrt/General.lean`, about any program that holds
its code) to the harness program: its entry (`Generated/Entries.lean`), that the harness holds
the code there (`sqrt_contains`, decided on the bytes), and each theorem at that entry.
-/

namespace Builtins.Float

open Sbpf Ieee754.Binary64

/-- The entry slot of `sqrt` in the harness program (`Generated/Entries.lean`). -/
def sqrtEntry : Nat := (Generated.entry "sqrt").getD 0

-- The extraction found the entry (otherwise `sqrtEntry` would be the `getD` default).
#guard (Generated.entry "sqrt").isSome

/-- The harness holds the code of `sqrt` at its entry. -/
theorem sqrt_contains : Contains Generated.program sqrtEntry Generated.Code.sqrt :=
  contains_of_chunks _ rfl (by decide) (by decide +kernel)

/-- Layer 1: the bytecode computes `sqrtImpl r1` within 78 CUs. -/
theorem sqrt_impl : Satisfies Generated.program sqrtEntry sqrtImplSpec :=
  sqrt_impl_at _ _ sqrt_contains

/-- `sqrt` meets `sqrtSpec`: layer 1 (`sqrt_impl`) and layer 2 (`sqrtImpl_agrees`). -/
theorem sqrt_verified :
    Verified Generated.program sqrtEntry (sqrtSem.withBound sqrtSpec.cuBound) :=
  sqrt_verified_at _ _ sqrt_contains

/-- Every build of `sqrt` must meet `sqrtSem`: this one does (within the harness bound). -/
theorem sqrt_correct : Correct Generated.program sqrtEntry sqrtSem :=
  sqrt_verified.correct

/-- `√4 = 2` (`0x4010000000000000 ↦ 0x4000000000000000`). -/
def sqrtWitness : State :=
  argState sqrtEntry 78 0x4010000000000000#64 0 0 0

theorem sqrt_not_wrong_post :
    ¬ Correct Generated.program sqrtEntry { sqrtSem with post := sqrtPostPlusOne } :=
  sqrt_not_wrong_post_at _ _ sqrt_contains

/-- With 77 CUs the worst input `0x40` runs out before it returns. -/
theorem sqrt_faults :
    (runRet Generated.program 300 (argState sqrtEntry 77 0x40#64 0 0 0)).isFault = true :=
  sqrt_faults_at _ _ sqrt_contains

/-- No spec bound below 78 holds: the worst feasible input runs out of 77 CUs, so the
spec's bound is exact. -/
theorem sqrt_not_cu77 :
    ¬ Satisfies Generated.program sqrtEntry { sqrtSpec with cuBound := fun _ => 77 } :=
  sqrt_not_cu77_at _ _ sqrt_contains

end Builtins.Float
