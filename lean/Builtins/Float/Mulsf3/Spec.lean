import Sbpf.Triple
import Builtins.Generated.Program
import Builtins.Generated.Entries
import Ieee754.Binary32
import Ieee754.Binary32.QNaN
import Builtins.Float.CmpSfSpec
import Builtins.Correct

/-!
# `__mulsf3`: entry and spec

The entry slot and the spec of `__mulsf3`, in a module of their own (the proof is
`Builtins/Float/Mulsf3.lean`), so that `lake exe spec-check` can test the spec against the
bytecode without building any proof.
-/

namespace Builtins.Float

open Sbpf Ieee754

/-- The entry slot of `__mulsf3` in the harness program (`Generated/Entries.lean`). -/
def mulsf3Entry : Nat := (Generated.entry "mulsf3").getD 0

-- The extraction found the entry (otherwise `mulsf3Entry` would be the `getD` default).
#guard (Generated.entry "mulsf3").isSome

/-- The spec of `__mulsf3`: the `f32` operands in the low halves of `r1` and `r2`
(`f32Arg`; the high halves may hold anything), the result in `r0`, zero-extended:
`Binary32.mul`, rounded to nearest, ties to even, bit for bit (the sign of a zero result
included), or any quiet NaN where it is NaN (`Binary32.AgreesQNaN`). -/
def mulsf3Spec : Spec where
  -- `FrameOk` (`Builtins/Correct.lean`): what any build may assume about its frame, e.g.
  -- to spill a register. The harness build does not touch the stack.
  pre := FrameOk
  post s s' := (s'.regs 0).toNat < 2 ^ 32 ∧
    Binary32.AgreesQNaN (Binary32.mul (f32Arg (s.regs 1)) (f32Arg (s.regs 2)))
      (f32Arg (s'.regs 0))
  writes _ _ := False
  -- The worst feasible path, 1 CU per executed instruction (`lddw` is one): a normal
  -- operand times a subnormal second operand of one significant bit (four steps of the
  -- normalization), with a subnormal result whose shifted-out bits are zero. The longest
  -- syntactic path (91) takes all five steps, which no operand does
  -- (`Builtins/Float/Mulsf3/Annot.lean`). Proved tight by `mulsf3_not_cu88`.
  cuBound _ := 89

end Builtins.Float
