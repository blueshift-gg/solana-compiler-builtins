import Builtins.Float.Fmod.General
import Builtins.Generated.Entries
import Builtins.LinkHarness

/-!
# `fmod` in the harness

The link of `fmod`'s proofs (`Builtins/Float/Fmod/General.lean`, about any program that holds
its code) to the harness program: its entry (`Generated/Entries.lean`), that the harness holds
the code there (`fmod_contains`, decided on the bytes), and each theorem at that entry.
-/

namespace Builtins.Float

open Sbpf Ieee754.Binary64

/-- The entry slot of `fmod` in the harness program (`Generated/Entries.lean`). -/
def fmodEntry : Nat := (Generated.entry "fmod").getD 0

-- The extraction found the entry (otherwise `fmodEntry` would be the `getD` default).
#guard (Generated.entry "fmod").isSome

/-- The harness holds the code of `fmod` at its entry. -/
theorem fmod_contains : Contains Generated.program fmodEntry Generated.Code.fmod :=
  contains_of_chunks _ rfl (by decide) (by decide +kernel)

/-- Layer 1: the bytecode computes `fmodImpl` within `fmodCost` CUs. -/
theorem fmod_impl : Satisfies Generated.program fmodEntry fmodImplSpec :=
  fmod_impl_at _ _ fmod_contains

/-- The witness: `x = 0x03af7c0000000002`, `y = 0x0300000000000001`, with `cu` CUs. -/
def fmodWitness (cu : Nat) : State :=
  argState fmodEntry cu 0x03af7c0000000002#64 0x0300000000000001#64 0 0

/-- With 75 CUs the witness runs out before it returns. -/
theorem fmod_faults : (runRet Generated.program 300 (fmodWitness 75)).isFault = true :=
  fmod_faults_at _ _ fmod_contains

/-- `fmod` meets `fmodSpec`: `fmod_impl` and `fmodImpl_agrees`. -/
theorem fmod_verified :
    Verified Generated.program fmodEntry (fmodSem.withBound fmodSpec.cuBound) :=
  fmod_verified_at _ _ fmod_contains

/-- Every build of `fmod` must meet `fmodSem`: this one does (within the harness bound). -/
theorem fmod_correct : Correct Generated.program fmodEntry fmodSem :=
  fmod_verified.correct

/-- `7.0 % 3.0 = 1.0` (decided): the post with the result plus one is refuted for every build. -/
theorem fmod_not_wrong_post :
    ¬ Correct Generated.program fmodEntry { fmodSem with post := fmodPostPlusOne } :=
  fmod_not_wrong_post_at _ _ fmod_contains

/-- The bound minus one fails on an input that costs exactly the bound. -/
theorem fmod_not_cu :
    ¬ Satisfies Generated.program fmodEntry
      { fmodSpec with cuBound := fun s => fmodCost (s.regs 1) (s.regs 2) - 1 } :=
  fmod_not_cu_at _ _ fmod_contains

end Builtins.Float
