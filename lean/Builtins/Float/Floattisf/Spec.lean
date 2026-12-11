import Sbpf.Triple
import Builtins.Generated.Program
import Builtins.Generated.Entries
import Ieee754.Binary32.FromInt128
import Builtins.Correct

/-!
# `__floattisf`: entry and spec

The entry slot and the spec of `__floattisf` (i128 → f32, `x as f32`), in a module of their own (the proof
is `Builtins/Float/Floattisf.lean`), so that `lake exe spec-check` can test the spec against the
bytecode without building any proof.
-/

namespace Builtins.Float

open Sbpf Ieee754

/-- The entry slot of `__floattisf` in the harness program (`Generated/Entries.lean`). -/
def floattisfEntry : Nat := (Generated.entry "floattisf").getD 0

example : (Generated.entry "floattisf").isSome = true := by decide

/-- The spec of `__floattisf`: the i128 `r2:r1` (high:low, as LLVM's callers pass it; any bits), the binary32 result in `r0`, zero-extended (as `__floatdisf`'s): the rounding to nearest, ties to even (`Binary32.ofInt128`; `0 ↦ +0`, always finite). -/
def floattisfSpec : Spec where
  -- `FrameOk` (`Builtins/Correct.lean`): what any build may assume about its frame, e.g.
  -- to spill a register. The harness build does not touch the stack.
  pre := FrameOk
  post s s' := s'.regs 0 = (Binary32.ofInt128 (s.regs 2 ++ s.regs 1)).setWidth 64
  writes _ _ := False
  -- The longest path through the body, which is loop-free (every jump is forward), taken
  -- by `-2^64`: the negation with a zero low half, then every normalization step of the high word. `lake exe spec-check` checks the bytecode against it.
  cuBound _ := 59

end Builtins.Float
