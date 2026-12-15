import Sbpf.Triple
import Ieee754.Binary32.IntConv
import Builtins.Correct

/-!
# `__floatdisf`: spec

The spec of `__floatdisf`, in a module of its own (the proof is
`Builtins/Float/Floatdisf/General.lean`, the entry slot `Builtins/Float/Floatdisf.lean`), so that `lake exe spec-check` can test the spec against the
bytecode without building any proof.
-/

namespace Builtins.Float

open Sbpf Ieee754

/-- The spec of `__floatdisf` (i64 → f32, `x as f32`): the i64 in `r1`, the binary32
result in `r0`, zero-extended (as `__floatundisf`'s): the rounding to nearest, ties to even
(`Binary32.ofInt64`; `0 ↦ +0`). -/
def floatdisfSpec : Spec where
  -- `FrameOk` (`Builtins/Correct.lean`): what any build may assume about its frame, e.g.
  -- to spill a register. The harness build does not touch the stack.
  pre := FrameOk
  post s s' := s'.regs 0 = (Binary32.ofInt64 (s.regs 1)).setWidth 64
  writes _ _ := False
  -- The longest path through the body, which is loop-free (every jump is forward):
  -- A negative input of magnitude in `[2^31, 2^32)` (`i32::MIN`), normalized by every step of
  -- the upper binary search. `lake exe spec-check`
  -- checks the bytecode against it.
  cuBound _ := 38

end Builtins.Float
