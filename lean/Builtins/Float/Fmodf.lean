import Builtins.Float.Fmodf.General
import Builtins.Generated.Entries
import Builtins.LinkHarness

/-!
# `fmodf` in the harness

The link of `fmodf`'s proofs (`Builtins/Float/Fmodf/General.lean`, about any program that holds
its code) to the harness program: its entry (`Generated/Entries.lean`), that the harness holds
the code there (`fmodf_contains`, decided on the bytes), and each theorem at that entry.
-/

namespace Builtins.Float

open Sbpf Ieee754

/-- The entry slot of `fmodf` in the harness program (`Generated/Entries.lean`). -/
def fmodfEntry : Nat := (Generated.entry "fmodf").getD 0

-- The extraction found the entry (otherwise `fmodfEntry` would be the `getD` default).
#guard (Generated.entry "fmodf").isSome

/-- The harness holds the code of `fmodf` at its entry. -/
theorem fmodf_contains : Contains Generated.program fmodfEntry Generated.Code.fmodf :=
  contains_of_chunks _ rfl (by decide) (by decide +kernel)

/-- Layer 1: the bytecode computes `fmodfImpl` within `fmodfCost` CUs. -/
theorem fmodf_impl : Satisfies Generated.program fmodfEntry fmodfImplSpec :=
  fmodf_impl_at _ _ fmodf_contains

/-- The witness: `x = 0x7f000100`, `y = 0x007fffff`, with `cu` CUs. -/
def fmodfWitness (cu : Nat) : State :=
  argState fmodfEntry cu 0x7f000100#64 0x007fffff#64 0 0

/-- With 87 CUs the witness runs out before it returns. -/
theorem fmodf_faults : (runRet Generated.program 300 (fmodfWitness 87)).isFault = true :=
  fmodf_faults_at _ _ fmodf_contains

/-- `fmodf` meets `fmodfSpec`: `fmodf_impl` and `fmodfImpl_agrees`. -/
theorem fmodf_verified :
    Verified Generated.program fmodfEntry (fmodfSem.withBound fmodfSpec.cuBound) :=
  fmodf_verified_at _ _ fmodf_contains

/-- Every build of `fmodf` must meet `fmodfSem`: this one does (within the harness bound). -/
theorem fmodf_correct : Correct Generated.program fmodfEntry fmodfSem :=
  fmodf_verified.correct

/-- `7.0 % 3.0 = 1.0` (`f32`): the post with the result plus one is refuted for every build. -/
theorem fmodf_not_wrong_post :
    ¬ Correct Generated.program fmodfEntry { fmodfSem with post := fmodfPostPlusOne } :=
  fmodf_not_wrong_post_at _ _ fmodf_contains

/-- The bound minus one fails on the costliest input. -/
theorem fmodf_not_cu :
    ¬ Satisfies Generated.program fmodfEntry
      { fmodfSpec with cuBound := fun s => fmodfCost (s.regs 1) (s.regs 2) - 1 } :=
  fmodf_not_cu_at _ _ fmodf_contains

end Builtins.Float
