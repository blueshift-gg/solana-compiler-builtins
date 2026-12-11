import Sbpf.Triple
import Builtins.Witness
import Builtins.Float.Fmaf.Annot
import Builtins.Float.Fmaf.Spec

/-!
# `fmaf`: the worst input, run in the kernel

`fmaf_faults_local`: `x = 2^-126`, `y = 2^-100`, `z = -0` (the product is the sticky bit
alone: every step of the normalization and the subnormal rounding, 165 CUs) runs out of 164
CUs before it returns, on the code alone (`Builtins.Generated.Code.fmaf.prog`, from slot 0);
`fmaf_faults_at` moves it to any program that holds the code. In a module of its own, to
bound the memory of `Builtins/Float/Fmaf/General.lean`.
-/

namespace Builtins.Float

open Sbpf Builtins.Float.Fmaf

/-- The worst input at slot `e`, with `cu` CUs. -/
def fmafWorstAt (e cu : Nat) : State :=
  argState e cu 0x00800000#64 0x0d800000#64 0x80000000#64 0

/-- With 164 CUs the worst input (`x = 2^-126`, `y = 2^-100`, `z = -0`) runs out before it
returns (the code alone, from slot 0). -/
theorem fmaf_faults_local :
    (runRet Builtins.Generated.Code.fmaf.prog 300 (fmafWorstAt 0 164)).faultOf =
      some .cuExceeded := by
  rw [runRet, runDepth_eq_runDepthV]; decide +kernel

/-- With 164 CUs the worst input runs out before it returns, wherever a program holds the
code. -/
theorem fmaf_faults_at (p : Program) (e : Nat) (h : Contains p e Builtins.Generated.Code.fmaf) :
    (runRet p 300
      (argState e 164 0x00800000#64 0x0d800000#64 0x80000000#64 0)).isFault = true :=
  runRet_at_leaf (s := fmafWorstAt 0 164) fmaf_leaf h rfl (argState_frames _ _ _ _ _ _) rfl
    fmaf_faults_local trivial

end Builtins.Float
