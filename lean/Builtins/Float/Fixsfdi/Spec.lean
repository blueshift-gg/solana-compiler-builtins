import Sbpf.Triple
import Ieee754.Binary32.IntConv
import Builtins.Float.CmpSfSpec
import Builtins.Correct

/-!
# `__fixsfdi`: spec

The spec of `__fixsfdi`, in a module of its own (the proof is
`Builtins/Float/Fixsfdi/General.lean`, the entry slot `Builtins/Float/Fixsfdi.lean`), so that `lake exe spec-check` can test the spec against the
bytecode without building any proof.
-/

namespace Builtins.Float

open Sbpf Ieee754

/-- The spec of `__fixsfdi` (f32 → i64, `x as i64`): the f32 input in the low half of
`r1` (`f32Arg`; the high half may hold anything), the i64 result in `r0`: Rust's saturating
`as i64` (`Binary32.toInt64Sat`): truncation toward zero, NaN to 0, magnitudes `≥ 2^63`
(and `±∞`) to `i64::MAX` or `i64::MIN` by the sign. Rust's own `as` guards the call with
`__gesf2`/`__gtsf2`/`__unordsf2`, but the spec pins the saturation. -/
def fixsfdiSpec : Spec where
  -- `FrameOk` (`Builtins/Correct.lean`): what any build may assume about its frame, e.g.
  -- to spill a register. The harness build does not touch the stack.
  pre := FrameOk
  post s s' := s'.regs 0 = Binary32.toInt64Sat (f32Arg (s.regs 1))
  writes _ _ := False
  -- The longest path through the body, which is loop-free (every jump is forward):
  -- The conversion path (`1 ≤ |x| < 2^63`), the longest; every input on it costs the same. `lake exe spec-check`
  -- checks the bytecode against it.
  cuBound _ := 19

end Builtins.Float
