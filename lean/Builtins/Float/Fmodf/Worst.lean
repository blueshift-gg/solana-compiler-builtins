import Sbpf.NoVacuity
import Builtins.Witness
import Builtins.Float.Fmodf.Annot
import Builtins.Float.Fmodf.Spec

/-!
# `fmodf`: the costliest input, run in the kernel

`x = 0x7f000100` (biased exponent 254), `y = 0x007fffff` (the largest subnormal): the
exponent difference 253 takes 6 steps of the loop, and the remainder `257` (in
`[2^8, 2^9)`) the halving steps by 8, 4, 2 and 1 and a subnormal result (`ey = 0`):
`fmodfCost x y = 36 + 2 + 4·6 + fmodfNormMax 0 = 88`, the largest value of the bound
(`program-test`'s `worst_cu` scenario). With one CU less the run faults before it returns
(`fmodf_faults_local`, `fmodf_faults_at`), which refutes the bound minus one (`fmodf_not_cu` in `Fmodf.lean`).
-/

namespace Builtins.Float

open Sbpf

/-- The witness at slot `e`: `x = 0x7f000100`, `y = 0x007fffff`, with `cu` CUs. -/
def fmodfWitnessAt (e cu : Nat) : State :=
  argState e cu 0x7f000100#64 0x007fffff#64 0 0

theorem fmodfWitness_cost : fmodfCost 0x7f000100#64 0x007fffff#64 = 88 := by decide

/-- With 87 CUs the witness runs out before it returns (the code alone, from slot 0). -/
theorem fmodf_faults_local :
    (runRet Generated.Code.fmodf.prog 300 (fmodfWitnessAt 0 87)).faultOf = some .cuExceeded := by
  rw [runRet, runDepth_eq_runDepthV]; decide +kernel

/-- With 87 CUs the witness runs out before it returns, wherever a program holds the code. -/
theorem fmodf_faults_at (p : Program) (e : Nat) (h : Contains p e Generated.Code.fmodf) :
    (runRet p 300 (fmodfWitnessAt e 87)).isFault = true :=
  runRet_at_leaf (s := fmodfWitnessAt 0 87) fmodf_leaf h rfl (argState_frames _ _ _ _ _ _) rfl
    fmodf_faults_local trivial

end Builtins.Float
