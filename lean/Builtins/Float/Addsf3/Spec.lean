import Sbpf.Triple
import Builtins.Generated.Program
import Builtins.Generated.Entries
import Ieee754.Binary32.QNaN
import Builtins.Float.CmpSfSpec
import Builtins.Correct

/-!
# `__addsf3`: entry and spec

The entry slot and the spec of `__addsf3`, in a module of their own (the proof is
`Builtins/Float/Addsf3.lean`), so that `lake exe spec-check` can test the spec against the
bytecode without building any proof.
-/

namespace Builtins.Float

open Sbpf Ieee754

/-- The entry slot of `__addsf3` in the harness program (`Generated/Entries.lean`). -/
def addsf3Entry : Nat := (Generated.entry "addsf3").getD 0

example : (Generated.entry "addsf3").isSome = true := by decide

/-- The spec of `__addsf3` (f32 `a + b`): the f32 operands in the low halves of `r1`, `r2`
(`f32Arg`; the high halves may hold anything), the f32 result in `r0`, zero-extended
(LLVM's callers take a softened `float` libcall result as `zeroext` and use the register
unmasked). The low half is `Binary32.add`, rounded to nearest, ties to even, bit for bit
including the sign of zero (`x + -x = +0`), or any quiet NaN where the model's result is
NaN (`Binary32.AgreesQNaN`). -/
def addsf3Spec : Spec where
  -- `FrameOk` (`Builtins/Correct.lean`): what any build may assume about its frame, e.g.
  -- to spill a register. The harness build does not touch the stack.
  pre := FrameOk
  post s s' := (s'.regs 0).toNat < 2 ^ 32 ∧
    Binary32.AgreesQNaN (Binary32.add (f32Arg (s.regs 1)) (f32Arg (s.regs 2))) (f32Arg (s'.regs 0))
  writes _ _ := False
  -- The longest path through the body, which is loop-free (every jump is forward),
  -- counting 1 CU per executed instruction (`lddw` is one): a cancellation down to
  -- `2^37` (every step of the normalization shifts) with a subnormal result. Proved tight
  -- by `addsf3_not_cu86`, witnessed in `Addsf3/Worst.lean`.
  cuBound _ := 87

end Builtins.Float
