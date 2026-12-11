import Sbpf.Triple
import Ieee754.Binary64.RoundToInt
import Builtins.Float.RoundIntSpec
import Builtins.Correct

/-!
# `ceil`: spec

The spec of `ceil`, in a module of its own (the proof is `Builtins/Float/Ceil/General.lean`,
the entry slot `Builtins/Float/Ceil.lean`), so that `lake exe spec-check` can test the spec against the
bytecode without building any proof.
-/

namespace Builtins.Float

open Sbpf Ieee754.Binary64

/-- The spec of `ceil`: the operand's bits in `r1`, the result's in `r0`: the model's
`ceil` (`Ieee754/Binary64/RoundToInt.lean`), a NaN operand unchanged (`keepNaN`). -/
def ceilSpec : Spec where
  -- `FrameOk` (`Builtins/Correct.lean`): what any build may assume about its frame, e.g.
  -- to spill a register. The harness build does not touch the stack.
  pre := FrameOk
  post s s' := s'.regs 0 = keepNaN ceil (s.regs 1)
  writes _ _ := False
  -- The longest path through the loop-free body, 1 CU per executed instruction (`lddw`
  -- is one). `lake exe spec-check` recomputes it from the bytecode.
  cuBound _ := 16

end Builtins.Float
