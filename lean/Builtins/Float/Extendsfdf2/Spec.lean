import Sbpf.Triple
import Builtins.Generated.Program
import Builtins.Generated.Entries
import Ieee754.Binary32
import Builtins.Float.CmpSfSpec
import Builtins.Correct

/-!
# `__extendsfdf2`: entry and spec

The entry slot and the spec of `__extendsfdf2`, in a module of their own (the proof is
`Builtins/Float/Extendsfdf2.lean`), so that `lake exe spec-check` can test the spec against
the bytecode without building any proof.
-/

namespace Builtins.Float

open Sbpf Ieee754

/-- The entry slot of `__extendsfdf2` in the harness program (`Generated/Entries.lean`). -/
def extendsfdf2Entry : Nat := (Generated.entry "extendsfdf2").getD 0

example : (Generated.entry "extendsfdf2").isSome = true := by decide

/-- The spec of `__extendsfdf2` (f32 → f64, `x as f64`): the f32 input in the low half of
`r1` (`f32Arg`; the high half may hold anything), the binary64 result in `r0`: the exact
value (`Binary32.toBinary64`), any NaN for a NaN (`Binary64.AgreesNaN`). -/
def extendsfdf2Spec : Spec where
  -- `FrameOk` (`Builtins/Correct.lean`): what any build may assume about its frame, e.g.
  -- to spill a register. The harness build does not touch the stack.
  pre := FrameOk
  post s s' := Binary64.AgreesNaN (Binary32.toBinary64 (f32Arg (s.regs 1))) (s'.regs 0)
  writes _ _ := False
  -- The longest path through the body, which is loop-free (every jump is forward): the
  -- smallest subnormal, which takes every normalization step. `lake exe spec-check`
  -- recomputes it from the bytecode and fails if it differs.
  cuBound _ := 30

end Builtins.Float
