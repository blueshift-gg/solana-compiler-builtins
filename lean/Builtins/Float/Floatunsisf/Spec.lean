import Sbpf.Triple
import Ieee754.Binary32.IntConv
import Builtins.Correct

/-!
# `__floatunsisf`: spec

The spec of `__floatunsisf`, in a module of its own (the proof is
`Builtins/Float/Floatunsisf/General.lean`, the entry slot `Builtins/Float/Floatunsisf.lean`), so that `lake exe spec-check` can test the spec against the
bytecode without building any proof.
-/

namespace Builtins.Float

open Sbpf Ieee754

/-- The spec of `__floatunsisf` (u32 → f32, `x as f32`): the u32 in the low half of `r1`
(the high half may hold anything: codegen's callers zero-extend, but a Rust call through an
`extern "C" fn(u32)` need not), the binary32 result in `r0`, zero-extended: the rounding to
nearest, ties to even (`Binary32.ofNat32`; `0 ↦ +0`). -/
def floatunsisfSpec : Spec where
  -- `FrameOk` (`Builtins/Correct.lean`): what any build may assume about its frame, e.g.
  -- to spill a register. The harness build does not touch the stack.
  pre := FrameOk
  post s s' := s'.regs 0 = (Binary32.ofNat32 ((s.regs 1).setWidth 32)).setWidth 64
  writes _ _ := False
  -- The longest path through the body, which is loop-free (every jump is forward):
  -- The input `1`, normalized by every step of the binary search. `lake exe spec-check`
  -- checks the bytecode against it.
  cuBound _ := 29

end Builtins.Float
