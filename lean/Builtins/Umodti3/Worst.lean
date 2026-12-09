import Builtins.Generated.Entries
import Builtins.NoVacuity

/-!
# `__umodti3`: the worst-case input, run concretely

The input of `Builtins/Umodti3Worst.lean` (which explains its choice) as a call entry,
and `faults`: given 252 CUs, one less than the bound, it runs out of them before it
returns. The kernel runs the model on it (`runDepth_eq_runDepthV`, `decide +kernel`).
This module imports no proof, so that the run stays under the memory budget.
-/

open Sbpf

namespace Builtins.Umodti3.Worst

/-- The worst-case input as a concrete call entry with `cu` CUs:
`n = 0xfffffffcbfffffea_2dcb06df307619a0`, `d = 0x0000000040000000_7ffffffd1ca4f0db`. -/
def witness (cu : Nat) : State :=
  argState ((Builtins.Generated.entry "umodti3").getD 0) cu
    0x2dcb06df307619a0#64 0xfffffffcbfffffea#64 0x7ffffffd1ca4f0db#64 0x0000000040000000#64

/-- With 252 CUs the worst input runs out before it returns. -/
theorem faults : (runRet Builtins.Generated.program 300 (witness 252)).isFault = true := by
  rw [runRet, runDepth_eq_runDepthV]; decide +kernel

end Builtins.Umodti3.Worst
