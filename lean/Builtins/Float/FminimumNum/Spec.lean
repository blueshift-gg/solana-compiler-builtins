import Sbpf.Triple
import Ieee754.Binary64.MinMax
import Builtins.Correct

/-!
# `fminimum_num`: spec

The spec of `fminimum_num`, in a module of its own (the proof is `Builtins/Float/FminimumNum/General.lean`,
the entry slot `Builtins/Float/FminimumNum.lean`), so that `lake exe spec-check` can test the spec against the bytecode
without building any proof.
-/

namespace Builtins.Float

open Sbpf Ieee754.Binary64

/-- The spec of `fminimum_num`: inputs in `r1`, `r2` (any bits), result in `r0`: IEEE 754-2019 `minimumNumber`
(`Ieee754/Binary64/MinMax.lean`, `-0 < +0`), bit for bit, or any quiet NaN where it is NaN. -/
def fminimumNumSpec : Spec where
  -- `FrameOk` (`Builtins/Correct.lean`): what any build may assume about its frame, e.g.
  -- to spill a register. The harness build does not touch the stack.
  pre := FrameOk
  post s s' := AgreesQNaN (minimumNumber (s.regs 1) (s.regs 2)) (s'.regs 0)
  writes _ _ := False
  -- The longest path through the body, which is loop-free (every jump is forward),
  -- counting 1 CU per executed instruction (`lddw` is one). `lake exe spec-check`
  -- recomputes this from the bytecode and fails if it differs, and also runs the
  -- bytecode against the bound.
  cuBound _ := 15

end Builtins.Float
