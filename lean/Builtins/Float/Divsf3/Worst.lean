import Builtins.Witness
import Builtins.Float.Divsf3.Annot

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

`faults_local` shows that the input `a = 0x104` (`260 · 2^-149`), `b = 0x38500000` (`1.625 · 2^-15`;
the quotient `160 · 2^-149` is exact), given 83 CUs, runs out of them before it returns:
the kernel runs the model on it (`runDepth_eq_runDepthV`, `decide +kernel`), on the code alone
(`Code.divsf3.prog`, from slot 0); `faults_at` moves the run to any program that holds the
code. So
`divsf3_not_cu83` (in `Builtins/Float/Divsf3.lean`) refutes every bound below 84.
-/

open Sbpf

namespace Builtins.Float.Divsf3.Worst

/-- The worst-case input as a concrete call entry at slot `e` with `cu` CUs. -/
def witnessAt (e cu : Nat) : State :=
  argState e cu 0x104#64 0x38500000#64 0 0

/-- With 83 CUs the worst input runs out before it returns (the code alone, from slot 0). -/
theorem faults_local :
    (runRet Builtins.Generated.Code.divsf3.prog 300 (witnessAt 0 83)).faultOf =
      some .cuExceeded := by
  rw [runRet, runDepth_eq_runDepthV]; decide +kernel

/-- With 83 CUs the worst input runs out before it returns, wherever a program holds the
code. -/
theorem faults_at (p : Program) (e : Nat) (h : Contains p e Builtins.Generated.Code.divsf3) :
    (runRet p 300 (witnessAt e 83)).isFault = true :=
  runRet_at_leaf (s := witnessAt 0 83) divsf3_leaf h rfl (argState_frames _ _ _ _ _ _) rfl
    faults_local trivial

end Builtins.Float.Divsf3.Worst
