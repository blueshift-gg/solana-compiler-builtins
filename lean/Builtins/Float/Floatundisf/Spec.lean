import Sbpf.Triple
import Ieee754.Binary32.IntConv
import Builtins.Correct

/-!
# `__floatundisf`: spec

The spec of `__floatundisf`, in a module of its own (the proof is
`Builtins/Float/Floatundisf/General.lean`, the entry slot `Builtins/Float/Floatundisf.lean`), so that `lake exe spec-check` can test the spec against the
bytecode without building any proof.
-/

namespace Builtins.Float

open Sbpf Ieee754

/-- The spec of `__floatundisf` (u64 → f32, `x as f32`): the u64 in `r1`, the binary32
result in `r0`, zero-extended (LLVM's callers take an `f32` result as zero-extended and use
the register unmasked, as for `__truncdfsf2`): the rounding to nearest, ties to even
(`Binary32.ofNat64`; `0 ↦ +0`, never NaN or infinite). -/
def floatundisfSpec : Spec where
  -- `FrameOk` (`Builtins/Correct.lean`): what any build may assume about its frame, e.g.
  -- to spill a register. The harness build does not touch the stack.
  pre := FrameOk
  post s s' := s'.regs 0 = (Binary32.ofNat64 (s.regs 1)).setWidth 64
  writes _ _ := False
  -- The longest path through the body, which is loop-free (every jump is forward):
  -- An input in `[2^31, 2^32)`, normalized by every step of the upper binary search. `lake exe spec-check`
  -- checks the bytecode against it.
  cuBound _ := 34

end Builtins.Float
