import Sbpf.Triple
import Builtins.Generated.Program
import Builtins.Generated.Entries
import Ieee754.Binary32
import Builtins.Float.CmpSfSpec
import Builtins.Correct

/-!
# `__unordsf2`: entry and spec

The entry slot and the spec of `__unordsf2`, in a module of their own (the proof is
`Builtins/Float/Unordsf2.lean`), so that `lake exe spec-check` can test the spec against the
bytecode without building any proof.
-/

namespace Builtins.Float

open Sbpf Ieee754

/-- The entry slot of `__unordsf2` in the harness program (`Generated/Entries.lean`). -/
def unordsf2Entry : Nat := (Generated.entry "unordsf2").getD 0

example : (Generated.entry "unordsf2").isSome = true := by decide

/-- The spec of `__unordsf2`: the f32 inputs in the low halves of `r1`, `r2` (`f32Arg`; the
high halves may hold anything), result in `r0`. The result is compiler-builtins' value (`unordResultSf`: `1` or `0`); the caller tests `≠ 0` (either operand is NaN, `Binary32.unord`), on the whole register or its low 32 bits. -/
def unordsf2Spec : Spec where
  -- `FrameOk` (`Builtins/Correct.lean`): what any build may assume about its frame, e.g.
  -- to spill a register. The harness build does not touch the stack.
  pre := FrameOk
  post s s' := s'.regs 0 = unordResultSf (f32Arg (s.regs 1)) (f32Arg (s.regs 2)) ∧
    (s'.regs 0 ≠ 0 ↔ Binary32.unord (f32Arg (s.regs 1)) (f32Arg (s.regs 2)) = true) ∧
    (lo32 (s'.regs 0) ≠ 0 ↔ Binary32.unord (f32Arg (s.regs 1)) (f32Arg (s.regs 2)) = true)
  writes _ _ := False
  -- The longest path through the body, which is loop-free (every jump is forward),
  -- counting 1 CU per executed instruction. `lake exe spec-check` recomputes this from
  -- the bytecode and fails if it differs, and also runs the bytecode against the bound.
  cuBound _ := 10

end Builtins.Float
