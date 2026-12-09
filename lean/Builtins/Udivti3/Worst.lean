import Builtins.Generated.Entries
import Builtins.NoVacuity

/-!
# `__udivti3`: the worst-case input, run concretely

The input of `Builtins/Udivti3Worst.lean` (which explains its choice) as a call entry,
and `faults`: given 243 CUs, one less than the bound, it runs out of them before it
returns. The kernel runs the model on it (`runDepth_eq_runDepthV`, `decide +kernel`).
This module imports no proof, so that the run stays under the memory budget.
-/

open Sbpf

namespace Builtins.Udivti3.Worst

/-- The worst-case input as a concrete call entry with `cu` CUs:
`n = 0xfffd074dbfa6d798_4e7d786a2af69fbf`, `d = 0x0000000040000007_7ffffffff047f4c1`. -/
def witness (cu : Nat) : State :=
  argState ((Builtins.Generated.entry "udivti3").getD 0) cu
    0x4e7d786a2af69fbf#64 0xfffd074dbfa6d798#64 0x7ffffffff047f4c1#64 0x0000000040000007#64

/-- With 243 CUs the worst input runs out before it returns. -/
theorem faults : (runRet Builtins.Generated.program 300 (witness 243)).isFault = true := by
  rw [runRet, runDepth_eq_runDepthV]; decide +kernel

end Builtins.Udivti3.Worst
