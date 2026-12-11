import Sbpf.NoVacuity
import Builtins.NoVacuity
import Builtins.Float.Fmod.Spec

/-!
# `fmod`: an input that costs the bound, run in the kernel

`x = 0x03af7c0000000002` (biased exponent 58), `y = 0x0300000000000001` (biased exponent
48): the exponent difference 10 skips both loops; the remainder `33` (in `[2^5, 2^6)`)
takes the halving steps by 32, 8, 4, 2 and 1, and the result is normal (`ey = 47`):
`fmodCost x y = 43 + fmodNormMax 47 = 76`, which the run uses exactly. With one CU less
it faults before it returns (`fmod_faults`), which refutes the bound minus one
(`fmod_not_cu` in `Fmod.lean`). The input is short on purpose: the kernel's run of the
costliest input (`x = 0x7feffff7f3f1c002`, `y = 0x0200000000000001`, the bound's maximum
499, `program-test`'s `worst_cu` scenario) needs about 8 GB.
-/

namespace Builtins.Float

open Sbpf

/-- The witness: `x = 0x03af7c0000000002`, `y = 0x0300000000000001`, with `cu` CUs. -/
def fmodWitness (cu : Nat) : State :=
  argState fmodEntry cu 0x03af7c0000000002#64 0x0300000000000001#64 0 0

theorem fmodWitness_cost :
    fmodCost 0x03af7c0000000002#64 0x0300000000000001#64 = 76 := by decide

/-- With 75 CUs the witness runs out before it returns. -/
theorem fmod_faults : (runRet Generated.program 300 (fmodWitness 75)).isFault = true := by
  rw [runRet, runDepth_eq_runDepthV]; decide +kernel

end Builtins.Float
