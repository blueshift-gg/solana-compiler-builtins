import Sbpf.Triple
import Ieee754.Binary64.Sqrt
import Ieee754.Binary64.MinMax
import Builtins.Correct

/-!
# `sqrt`: spec

The spec of `sqrt`, in a module of its own (the proof is `Builtins/Float/Sqrt/General.lean`,
the entry slot `Builtins/Float/Sqrt.lean`), so that `lake exe spec-check` can test the spec against the
bytecode without building any proof.
-/

namespace Builtins.Float

open Sbpf Ieee754.Binary64

/-- The spec of `sqrt`: the operand's bits in `r1`, the result's in `r0`: IEEE 754-2019
`squareRoot` (`Ieee754/Binary64/Sqrt.lean`), correctly rounded, bit for bit (`-0 ↦ -0`),
or any quiet NaN where it is NaN (`AgreesQNaN`). -/
def sqrtSpec : Spec where
  -- `FrameOk` (`Builtins/Correct.lean`): what any build may assume about its frame, e.g.
  -- to spill a register. The harness build does not touch the stack.
  pre := FrameOk
  post s s' := AgreesQNaN (sqrt (s.regs 1)) (s'.regs 0)
  writes _ _ := False
  -- The worst feasible path, 1 CU per executed instruction (`lddw` is one): a subnormal
  -- operand of 7 or 8 significant bits (four steps of the normalization, the first
  -- included) with a result that does not round up. The longest syntactic path (80)
  -- takes all five steps, which no operand does. Proved tight by `sqrt_not_cu77`.
  cuBound _ := 78

end Builtins.Float
