import Sbpf.Triple
import Builtins.Generated.Program
import Builtins.Generated.Entries
import Ieee754.Binary64.Sqrt
import Ieee754.Binary64.MinMax
import Builtins.Correct

/-!
# `sqrt`: entry and spec

The entry slot and the spec of `sqrt`, in a module of their own (the proof is
`Builtins/Float/Sqrt.lean`), so that `lake exe spec-check` can test the spec against the
bytecode without building any proof.
-/

namespace Builtins.Float

open Sbpf Ieee754.Binary64

/-- The entry slot of `sqrt` in the harness program (`Generated/Entries.lean`). -/
def sqrtEntry : Nat := (Generated.entry "sqrt").getD 0

-- The extraction found the entry (otherwise `sqrtEntry` would be the `getD` default).
#guard (Generated.entry "sqrt").isSome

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
