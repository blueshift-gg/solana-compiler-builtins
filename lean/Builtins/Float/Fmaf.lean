import Builtins.Float.Fmaf.General
import Builtins.Generated.Entries
import Builtins.LinkHarness

/-!
# `fmaf` in the harness

The link of `fmaf`'s proofs (`Builtins/Float/Fmaf/General.lean`, about any program that holds
its code) to the harness program: its entry (`Generated/Entries.lean`), that the harness holds
the code there (`fmaf_contains`, decided on the bytes), and each theorem at that entry.
-/

namespace Builtins.Float

open Sbpf Ieee754 Builtins.Float.Fmaf

/-- The entry slot of `fmaf` in the harness program (`Generated/Entries.lean`). -/
def fmafEntry : Nat := (Generated.entry "fmaf").getD 0

-- The extraction found the entry (otherwise `fmafEntry` would be the `getD` default).
#guard (Generated.entry "fmaf").isSome

/-- The harness holds the code of `fmaf` at its entry. -/
theorem fmaf_contains : Contains Generated.program fmafEntry Generated.Code.fmaf :=
  contains_of_chunks _ rfl (by decide) (by decide +kernel)

/-- Layer 1: the bytecode computes `fmafImpl r1 r2 r3` within 165 CUs. -/
theorem Fmaf.fmaf_impl : Satisfies Builtins.Generated.program fmafEntry fmafImplSpec :=
  fmaf_impl_at _ _ fmaf_contains

/-- With 164 CUs the worst input (`x = 2^-126`, `y = 2^-100`, `z = -0`) runs out before it
returns. -/
theorem fmaf_faults :
    (runRet Generated.program 300
      (argState fmafEntry 164 0x00800000#64 0x0d800000#64 0x80000000#64 0)).isFault = true :=
  fmaf_faults_at _ _ fmaf_contains

/-- `fmaf` meets `fmafSpec`: layer 1 (`fmaf_impl`) and layer 2 (`fmafImpl_agrees`). -/
theorem fmaf_verified : Verified Generated.program fmafEntry (fmafSem.withBound fmafSpec.cuBound) :=
  fmaf_verified_at _ _ fmaf_contains

/-- Every build of `fmaf` must meet `fmafSem`: this one does (within the harness bound). -/
theorem fmaf_correct : Correct Generated.program fmafEntry fmafSem :=
  fmaf_correct_at _ _ fmaf_contains

theorem fmaf_not_wrong_post :
    ¬ Correct Generated.program fmafEntry { fmafSem with post := fmafPostPlusOne } :=
  fmaf_not_wrong_post_at _ _ fmaf_contains

/-- No spec bound below 165 holds: the worst feasible input runs out of 164 CUs, so the
spec's bound is exact. -/
theorem fmaf_not_cu164 :
    ¬ Satisfies Generated.program fmafEntry { fmafSpec with cuBound := fun _ => 164 } :=
  fmaf_not_cu164_at _ _ fmaf_contains

end Builtins.Float
