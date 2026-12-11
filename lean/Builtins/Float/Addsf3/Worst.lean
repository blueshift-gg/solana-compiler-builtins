import Builtins.Generated.Entries
import Builtins.NoVacuity

/-!
# `__addsf3`: the worst-case input, run concretely

`addsf3Spec`'s bound, 87, is the longest path through the bytecode, and this module
shows that an input takes it, so the bound is tight. The path: no special case, `y`'s
exponent field `1` (its branch rejoins the main path), a subtraction whose difference
`z = 2^37` is the smallest a cancellation leaves, so that every step of the cancellation
path's normalization shifts (13, 6, 3, 2 and 1 places), and a subnormal result (the
exponent field `2 - 25` is negative), whose exit is the longest.

`faults` shows that the input `a = 0x01000000` (`2^-125`), `b = 0x80ffffff`
(`-(2^24 - 1)·2^-149`), given 86 CUs, runs out of them before it returns (the result is
`0x00000001`, the smallest subnormal): the kernel runs the model on it
(`runDepth_eq_runDepthV`, `decide +kernel`). So `addsf3_not_cu86` (in
`Builtins/Float/Addsf3.lean`) refutes every bound below 87 (`Satisfies.refute_fault`).
`Builtins/Float/Subsf3/Worst.lean` does the same for `__subsf3`.
-/

open Sbpf

namespace Builtins.Float.Addsf3.Worst

/-- The worst-case input as a concrete call entry with `cu` CUs. -/
def witness (cu : Nat) : State :=
  argState ((Builtins.Generated.entry "addsf3").getD 0) cu 0x01000000#64 0x80ffffff#64 0 0

/-- With 86 CUs the worst input runs out before it returns. -/
theorem faults : (runRet Builtins.Generated.program 300 (witness 86)).isFault = true := by
  rw [runRet, runDepth_eq_runDepthV]; decide +kernel

/-- With 87 it returns the smallest subnormal. -/
example : (runRet Builtins.Generated.program 300 (witness 87)).isFault = false := by
  rw [runRet, runDepth_eq_runDepthV]; decide +kernel

end Builtins.Float.Addsf3.Worst
