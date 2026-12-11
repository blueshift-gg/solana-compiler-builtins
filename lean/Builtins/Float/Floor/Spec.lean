import Sbpf.Triple
import Ieee754.Binary64.RoundToInt
import Builtins.Float.RoundIntSpec
import Builtins.Correct

/-!
# `floor`: spec

The spec of `floor`, in a module of its own (the proof is `Builtins/Float/Floor/General.lean`,
the entry slot `Builtins/Float/Floor.lean`), so that `lake exe spec-check` can test the spec against the
bytecode without building any proof.
-/

namespace Builtins.Float

open Sbpf Ieee754.Binary64

/-- The spec of `floor`: the operand's bits in `r1`, the result's in `r0`: the model's
`floor` (`Ieee754/Binary64/RoundToInt.lean`), a NaN operand unchanged (`keepNaN`). -/
def floorSpec : Spec where
  -- `FrameOk` (`Builtins/Correct.lean`): what any build may assume about its frame, e.g.
  -- to spill a register. The harness build does not touch the stack.
  pre := FrameOk
  post s s' := s'.regs 0 = keepNaN floor (s.regs 1)
  writes _ _ := False
  -- The longest path through the loop-free body, 1 CU per executed instruction (`lddw`
  -- is one). `lake exe spec-check` recomputes it from the bytecode.
  cuBound _ := 16

end Builtins.Float
