import Sbpf.Triple
import Builtins.Generated.Program
import Builtins.Generated.Entries
import Ieee754.Binary32.IntConv
import Builtins.Correct

/-!
# `__floatsisf`: entry and spec

The entry slot and the spec of `__floatsisf`, in a module of their own (the proof is
`Builtins/Float/Floatsisf.lean`), so that `lake exe spec-check` can test the spec against the
bytecode without building any proof.
-/

namespace Builtins.Float

open Sbpf Ieee754

/-- The entry slot of `__floatsisf` in the harness program (`Generated/Entries.lean`). -/
def floatsisfEntry : Nat := (Generated.entry "floatsisf").getD 0

example : (Generated.entry "floatsisf").isSome = true := by decide

/-- The spec of `__floatsisf` (i32 → f32, `x as f32`): the i32 in the low half of `r1`
(the high half may hold anything: codegen's callers sign-extend, but a Rust call through an
`extern "C" fn(i32)` zero-extends), the binary32 result in `r0`, zero-extended: the rounding
to nearest, ties to even (`Binary32.ofInt32`; `0 ↦ +0`). -/
def floatsisfSpec : Spec where
  -- `FrameOk` (`Builtins/Correct.lean`): what any build may assume about its frame, e.g.
  -- to spill a register. The harness build does not touch the stack.
  pre := FrameOk
  post s s' := s'.regs 0 = (Binary32.ofInt32 ((s.regs 1).setWidth 32)).setWidth 64
  writes _ _ := False
  -- The longest path through the body, which is loop-free (every jump is forward):
  -- The input `1`, normalized by every step of the binary search. `lake exe spec-check`
  -- checks the bytecode against it.
  cuBound _ := 33

end Builtins.Float
