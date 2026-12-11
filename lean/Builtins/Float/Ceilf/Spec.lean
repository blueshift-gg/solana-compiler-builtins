import Sbpf.Triple
import Ieee754.Binary32.RoundToInt
import Builtins.Float.RoundIntfSpec
import Builtins.Correct

/-!
# `ceilf`: spec

The spec of `ceilf`, in a module of its own (the proof is `Builtins/Float/Ceilf/General.lean`,
the entry slot `Builtins/Float/Ceilf.lean`), so that `lake exe spec-check` can test the spec against the
bytecode without building any proof.
-/

namespace Builtins.Float

open Sbpf Ieee754

/-- The spec of `ceilf`: the f32 operand in the low half of `r1` (`f32Arg`; the high half
may hold anything), the result in `r0`, zero-extended: the model's `Binary32.ceil`
(`Ieee754/Binary32/RoundToInt.lean`), a NaN operand unchanged (`roundfResult`). -/
def ceilfSpec : Spec where
  -- `FrameOk` (`Builtins/Correct.lean`): what any build may assume about its frame, e.g.
  -- to spill a register. The harness build does not touch the stack.
  pre := FrameOk
  post s s' := s'.regs 0 = roundfResult Binary32.ceil (s.regs 1)
  writes _ _ := False
  -- The longest path through the loop-free body, 1 CU per executed instruction (`lddw`
  -- is one). `lake exe spec-check` recomputes it from the bytecode.
  cuBound _ := 18

end Builtins.Float
