import Sbpf.Triple
import Builtins.Generated.Program
import Builtins.Generated.Entries
import Builtins.NoVacuity
import Builtins.Float.Fmaf.Spec

/-!
# `fmaf`: the worst input, run in the kernel

`fmaf_faults`: `x = 2^-126`, `y = 2^-100`, `z = -0` (the product is the sticky bit alone:
every step of the normalization and the subnormal rounding, 165 CUs) runs out of 164 CUs
before it returns. In a module of its own, to bound the memory of `Builtins/Float/Fmaf.lean`.
-/

namespace Builtins.Float

open Sbpf

/-- With 164 CUs the worst input (`x = 2^-126`, `y = 2^-100`, `z = -0`) runs out before it
returns. -/
theorem fmaf_faults :
    (runRet Generated.program 300
      (argState fmafEntry 164 0x00800000#64 0x0d800000#64 0x80000000#64 0)).isFault = true := by
  rw [runRet, runDepth_eq_runDepthV]; decide +kernel

end Builtins.Float
