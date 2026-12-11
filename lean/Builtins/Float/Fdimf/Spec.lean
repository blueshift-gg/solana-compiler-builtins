import Sbpf.Triple
import Builtins.Generated.Program
import Builtins.Generated.Entries
import Ieee754.Binary32.QNaN
import Ieee754.Binary32.Fdim
import Builtins.Float.CmpSfSpec
import Builtins.Correct

/-!
# `fdimf`: entry and spec

The entry slot and the spec of `fdimf`, in a module of their own (the proof is
`Builtins/Float/Fdimf.lean`), so that `lake exe spec-check` can test the spec against the
bytecode without building any proof.
-/

namespace Builtins.Float

open Sbpf Ieee754

/-- The entry slot of `fdimf` in the harness program (`Generated/Entries.lean`). -/
def fdimfEntry : Nat := (Generated.entry "fdimf").getD 0

example : (Generated.entry "fdimf").isSome = true := by decide

/-- The spec of `fdimf` (f32 positive difference): the f32 operands in the low halves of
`r1`, `r2` (`f32Arg`; the high halves may hold anything), the f32 result in `r0`,
zero-extended. The low half is `Binary32.fdim` (`Ieee754/Binary32/Fdim.lean`): `a - b`
rounded to nearest, ties to even, if `a > b`, `+0` if `a ≤ b`, bit for bit; any quiet NaN
if either operand is NaN (`Binary32.AgreesQNaN`; the model's `fdim` is NaN only then). -/
def fdimfSpec : Spec where
  -- The headroom for the nested call of `__addsf3`, and `FrameOk` (`Builtins/Correct.lean`):
  -- what any build may assume about its frame.
  pre s := s.frames.length + 1 < maxCallDepth ∧ (s.regs 10).toNat + stackFrameSize < 2 ^ 64 ∧
    FrameOk s
  post s s' := (s'.regs 0).toNat < 2 ^ 32 ∧
    Binary32.AgreesQNaN (Binary32.fdim (f32Arg (s.regs 1)) (f32Arg (s.regs 2))) (f32Arg (s'.regs 0))
  writes _ _ := False
  -- The 17 instructions of `fdimf` to its `call` (the NaN tests, the shifts, the sign test
  -- and one comparison, `xor64`, `call`; the same count on both paths to the call), the
  -- nested `__addsf3` (87, its tight bound) and the `exit`. Proved tight by
  -- `fdimf_not_cu104`, witnessed in `Fdimf/Worst.lean`.
  cuBound _ := 105

end Builtins.Float
