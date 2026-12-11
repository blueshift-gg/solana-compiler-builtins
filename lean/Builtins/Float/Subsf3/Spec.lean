import Sbpf.Triple
import Builtins.Generated.Program
import Builtins.Generated.Entries
import Ieee754.Binary32.QNaN
import Builtins.Float.CmpSfSpec
import Builtins.Correct

/-!
# `__subsf3`: entry and spec

The entry slot and the spec of `__subsf3`, in a module of their own (the proof is
`Builtins/Float/Subsf3.lean`), so that `lake exe spec-check` can test the spec against the
bytecode without building any proof.
-/

namespace Builtins.Float

open Sbpf Ieee754

/-- The entry slot of `__subsf3` in the harness program (`Generated/Entries.lean`). -/
def subsf3Entry : Nat := (Generated.entry "subsf3").getD 0

example : (Generated.entry "subsf3").isSome = true := by decide

/-- The spec of `__subsf3` (f32 `a - b`): as `__addsf3`'s, with `Binary32.sub` (`a + (-b)`):
the f32 operands in the low halves of `r1`, `r2` (the high halves may hold anything), the
result in `r0`, zero-extended, bit for bit including the sign of zero, or any quiet NaN
where the model's result is NaN. -/
def subsf3Spec : Spec where
  -- The headroom for the nested call of `__addsf3`, and `FrameOk` (`Builtins/Correct.lean`):
  -- what any build may assume about its frame.
  pre s := s.frames.length + 1 < maxCallDepth ∧ (s.regs 10).toNat + stackFrameSize < 2 ^ 64 ∧
    FrameOk s
  post s s' := (s'.regs 0).toNat < 2 ^ 32 ∧
    Binary32.AgreesQNaN (Binary32.sub (f32Arg (s.regs 1)) (f32Arg (s.regs 2))) (f32Arg (s'.regs 0))
  writes _ _ := False
  -- `xor64`, `call` and `exit` (3 CUs) plus the nested `__addsf3` (87, its tight bound).
  -- Proved tight by `subsf3_not_cu89`, witnessed in `Subsf3/Worst.lean`.
  cuBound _ := 90

end Builtins.Float
