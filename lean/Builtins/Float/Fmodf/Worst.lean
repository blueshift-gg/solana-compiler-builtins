import Sbpf.NoVacuity
import Builtins.NoVacuity
import Builtins.Float.Fmodf.Spec

/-!
# `fmodf`: the costliest input, run in the kernel

`x = 0x7f000100` (biased exponent 254), `y = 0x007fffff` (the largest subnormal): the
exponent difference 253 takes 6 steps of the loop, and the remainder `257` (in
`[2^8, 2^9)`) the halving steps by 8, 4, 2 and 1 and a subnormal result (`ey = 0`):
`fmodfCost x y = 36 + 2 + 4·6 + fmodfNormMax 0 = 88`, the largest value of the bound
(`program-test`'s `worst_cu` scenario). With one CU less the run faults before it returns
(`fmodf_faults`), which refutes the bound minus one (`fmodf_not_cu` in `Fmodf.lean`).
-/

namespace Builtins.Float

open Sbpf

/-- The witness: `x = 0x7f000100`, `y = 0x007fffff`, with `cu` CUs. -/
def fmodfWitness (cu : Nat) : State :=
  argState fmodfEntry cu 0x7f000100#64 0x007fffff#64 0 0

theorem fmodfWitness_cost : fmodfCost 0x7f000100#64 0x007fffff#64 = 88 := by decide

/-- With 87 CUs the witness runs out before it returns. -/
theorem fmodf_faults : (runRet Generated.program 300 (fmodfWitness 87)).isFault = true := by
  rw [runRet, runDepth_eq_runDepthV]; decide +kernel

end Builtins.Float
