import Sbpf.Triple
import Builtins.Generated.Program
import Builtins.Generated.Entries
import Ieee754.Binary64.RoundToInt
import Builtins.Float.RoundIntSpec
import Builtins.Correct

/-!
# `round`: entry and spec

The entry slot and the spec of `round`, in a module of their own (the proof is
`Builtins/Float/RoundAway.lean`), so that `lake exe spec-check` can test the spec against the
bytecode without building any proof.
-/

namespace Builtins.Float

open Sbpf Ieee754.Binary64

/-- The entry slot of `round` in the harness program (`Generated/Entries.lean`). -/
def roundEntry : Nat := (Generated.entry "round").getD 0

-- The extraction found the entry (otherwise `roundEntry` would be the `getD` default).
#guard (Generated.entry "round").isSome

/-- The spec of `round`: the operand's bits in `r1`, the result's in `r0`: the model's
`round` (`Ieee754/Binary64/RoundToInt.lean`), a NaN operand unchanged (`keepNaN`). -/
def roundSpec : Spec where
  -- `FrameOk` (`Builtins/Correct.lean`): what any build may assume about its frame, e.g.
  -- to spill a register. The harness build does not touch the stack.
  pre := FrameOk
  post s s' := s'.regs 0 = keepNaN round (s.regs 1)
  writes _ _ := False
  -- The longest path through the loop-free body, 1 CU per executed instruction (`lddw`
  -- is one). `lake exe spec-check` recomputes it from the bytecode.
  cuBound _ := 18

end Builtins.Float
