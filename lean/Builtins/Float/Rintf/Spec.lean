import Sbpf.Triple
import Builtins.Generated.Program
import Builtins.Generated.Entries
import Ieee754.Binary32.RoundToInt
import Builtins.Float.RoundIntfSpec
import Builtins.Correct

/-!
# `rintf`: entry and spec

The entry slot and the spec of `rintf`, in a module of their own (the proof is
`Builtins/Float/Rintf.lean`), so that `lake exe spec-check` can test the spec against the
bytecode without building any proof.
-/

namespace Builtins.Float

open Sbpf Ieee754

/-- The entry slot of `rintf` in the harness program (`Generated/Entries.lean`). -/
def rintfEntry : Nat := (Generated.entry "rintf").getD 0

-- The extraction found the entry (otherwise `rintfEntry` would be the `getD` default).
#guard (Generated.entry "rintf").isSome

/-- The spec of `rintf`: the f32 operand in the low half of `r1` (`f32Arg`; the high half
may hold anything), the result in `r0`, zero-extended: the model's `Binary32.roundEven`
(`Ieee754/Binary32/RoundToInt.lean`), a NaN operand unchanged (`roundfResult`). -/
def rintfSpec : Spec where
  -- `FrameOk` (`Builtins/Correct.lean`): what any build may assume about its frame, e.g.
  -- to spill a register. The harness build does not touch the stack.
  pre := FrameOk
  post s s' := s'.regs 0 = roundfResult Binary32.roundEven (s.regs 1)
  writes _ _ := False
  -- The longest path through the loop-free body, 1 CU per executed instruction (`lddw`
  -- is one). `lake exe spec-check` recomputes it from the bytecode.
  cuBound _ := 21

end Builtins.Float
