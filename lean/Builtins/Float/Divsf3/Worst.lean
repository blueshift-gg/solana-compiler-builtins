import Builtins.Generated.Entries
import Builtins.NoVacuity

/-!
# `__divsf3`: the worst-case input, run concretely

`divsf3Spec`'s bound (84) is the cost of the worst feasible path, and this module shows it
is tight. The longest syntactic path normalizes a subnormal divisor and then
rounds a subnormal quotient, which no input does: a subnormal divisor keeps the quotient
at least `2^-23` (`I122`, `I18` and `V18` in `Builtins/Float/Divsf3/Annot.lean`). Its
one other costlier syntactic prefix (through `e + 16` into `a`'s search) needs a normal
`a` to be subnormal. The most expensive feasible path is a subnormal dividend whose search
starts at the 8-bit step and takes every later step (`|a| ∈ [2^8, 2^9)`), a normal divisor
with the larger significand (`n < d`), and an exact subnormal quotient (a zero sticky bit).

`faults` shows that the input `a = 0x104` (`260 · 2^-149`), `b = 0x38500000` (`1.625 · 2^-15`;
the quotient `160 · 2^-149` is exact), given 83 CUs, runs out of them before it returns:
the kernel runs the model on it (`runDepth_eq_runDepthV`, `decide +kernel`). So
`divsf3_not_cu83` (in `Builtins/Float/Divsf3.lean`) refutes every bound below 84.
-/

open Sbpf

namespace Builtins.Float.Divsf3.Worst

/-- The worst-case input as a concrete call entry with `cu` CUs. -/
def witness (cu : Nat) : State :=
  argState ((Builtins.Generated.entry "divsf3").getD 0) cu 0x104#64 0x38500000#64 0 0

/-- With 83 CUs the worst input runs out before it returns. -/
theorem faults : (runRet Builtins.Generated.program 300 (witness 83)).isFault = true := by
  rw [runRet, runDepth_eq_runDepthV]; decide +kernel

end Builtins.Float.Divsf3.Worst
