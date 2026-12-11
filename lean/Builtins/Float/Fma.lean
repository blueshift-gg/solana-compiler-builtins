import Builtins.Float.Fma.General
import Builtins.Generated.Entries
import Builtins.LinkHarness

/-!
# `fma` in the harness

The link of `fma`'s proofs (`Builtins/Float/Fma/General.lean`, about any program that holds
its code) to the harness program: its entry (`Generated/Entries.lean`), that the harness holds
the code there (`fma_contains`, decided on the bytes), and each theorem at that entry.
-/

namespace Builtins.Float

open Sbpf Ieee754.Binary64 Builtins.Float.Fma

/-- The entry slot of `fma` in the harness program (`Generated/Entries.lean`). -/
def fmaEntry : Nat := (Generated.entry "fma").getD 0

-- The extraction found the entry (otherwise `fmaEntry` would be the `getD` default).
#guard (Generated.entry "fma").isSome

/-- The harness holds the code of `fma` at its entry. -/
theorem fma_contains : Contains Generated.program fmaEntry Generated.Code.fma :=
  contains_of_chunks _ rfl (by decide) (by decide +kernel)

/-- Layer 1: the bytecode computes `fmaImpl r1 r2 r3` within 265 CUs. -/
theorem Fma.fma_impl : Satisfies Builtins.Generated.program fmaEntry fmaImplSpec :=
  fma_impl_at _ _ fma_contains

/-- With 264 CUs the worst input runs out before it returns. -/
theorem fma_faults :
    (runRet Generated.program 400
      (argState fmaEntry 264 0x1f625a23d31fa3df#64 0x1f606d9d380627e1#64
        0x800000012d7de3bf#64 0)).isFault = true :=
  fma_faults_at _ _ fma_contains

/-- `fma` meets `fmaSpec`: layer 1 (`fma_impl`) and layer 2 (`fmaImpl_agrees`). -/
theorem fma_verified : Verified Generated.program fmaEntry (fmaSem.withBound fmaSpec.cuBound) :=
  fma_verified_at _ _ fma_contains

/-- Every build of `fma` must meet `fmaSem`: this one does (within the harness bound). -/
theorem fma_correct : Correct Generated.program fmaEntry fmaSem :=
  fma_correct_at _ _ fma_contains

theorem fma_not_wrong_post :
    ¬ Correct Generated.program fmaEntry { fmaSem with post := fmaPostPlusOne } :=
  fma_not_wrong_post_at _ _ fma_contains

/-- No spec bound below 265 holds: the worst feasible input runs out of 264 CUs, so the
spec's bound is exact. -/
theorem fma_not_cu264 :
    ¬ Satisfies Generated.program fmaEntry { fmaSpec with cuBound := fun _ => 264 } :=
  fma_not_cu264_at _ _ fma_contains

end Builtins.Float
