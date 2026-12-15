import Sbpf.Triple
import Ieee754.Binary32.FromInt128
import Builtins.Correct

/-!
# `__floatuntisf`: spec

The spec of `__floatuntisf` (u128 → f32, `x as f32`), in a module of their own (the proof
is `Builtins/Float/Floatuntisf.lean`), so that `lake exe spec-check` can test the spec against the
bytecode without building any proof.
-/

namespace Builtins.Float

open Sbpf Ieee754

/-- The spec of `__floatuntisf`: the u128 `r2:r1` (high:low, as LLVM's callers pass it; any bits), the binary32 result in `r0`, zero-extended (as `__floatundisf`'s): the rounding to nearest, ties to even (`Binary32.ofNat128`; `0 ↦ +0`, `+∞` from `2^128 - 2^103`). -/
def floatuntisfSpec : Spec where
  -- `FrameOk` (`Builtins/Correct.lean`): what any build may assume about its frame, e.g.
  -- to spill a register. The harness build does not touch the stack.
  pre := FrameOk
  post s s' := s'.regs 0 = (Binary32.ofNat128 (s.regs 2 ++ s.regs 1)).setWidth 64
  writes _ _ := False
  -- The longest path through the body, which is loop-free (every jump is forward), taken
  -- by `2^64` (`hi = 1`, `lo = 0`): the high word takes every normalization step and the sticky bit is clear. `lake exe spec-check` checks the bytecode against it.
  cuBound _ := 48

end Builtins.Float
