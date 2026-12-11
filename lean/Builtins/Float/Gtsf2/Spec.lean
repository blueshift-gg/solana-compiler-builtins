import Sbpf.Triple
import Builtins.Generated.Program
import Builtins.Generated.Entries
import Ieee754.Binary32
import Builtins.Float.CmpSfSpec
import Builtins.Correct

/-!
# `__gtsf2`: entry and spec

The entry slot and the spec of `__gtsf2`, in a module of their own (the proof is
`Builtins/Float/Gtsf2.lean`), so that `lake exe spec-check` can test the spec against the
bytecode without building any proof.
-/

namespace Builtins.Float

open Sbpf Ieee754

/-- The entry slot of `__gtsf2` in the harness program (`Generated/Entries.lean`). -/
def gtsf2Entry : Nat := (Generated.entry "gtsf2").getD 0

example : (Generated.entry "gtsf2").isSome = true := by decide

/-- The spec of `__gtsf2`: the f32 inputs in the low halves of `r1`, `r2` (`f32Arg`; the
high halves may hold anything), result in `r0`. `r0` is `-1`, `0` or `1`, and `> 0` (as a signed integer) exactly when `a > b` (`Binary32.gt`, false on a NaN operand), so the `i32` of its low half answers the same. -/
def gtsf2Spec : Spec where
  -- `FrameOk` (`Builtins/Correct.lean`): what any build may assume about its frame, e.g.
  -- to spill a register. The harness build does not touch the stack.
  pre := FrameOk
  post s s' := (s'.regs 0 = -1 ∨ s'.regs 0 = 0 ∨ s'.regs 0 = 1) ∧
    (0 < (s'.regs 0).toInt ↔ Binary32.gt (f32Arg (s.regs 1)) (f32Arg (s.regs 2)) = true)
  writes _ _ := False
  -- The longest path through the body, which is loop-free (every jump is forward),
  -- counting 1 CU per executed instruction. `lake exe spec-check` recomputes this from
  -- the bytecode and fails if it differs, and also runs the bytecode against the bound.
  cuBound _ := 22

end Builtins.Float
