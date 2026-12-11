import Sbpf.Triple
import Builtins.Generated.Program
import Builtins.Generated.Entries
import Ieee754.Binary32.Powi
import Ieee754.Binary32.QNaN
import Builtins.Float.CmpSfSpec
import Builtins.Float.Powisf2.Cost
import Builtins.Correct

/-!
# `__powisf2`: entry and spec

The entry slot and the spec of `__powisf2`, in a module of their own (the proof is
`Builtins/Float/Powisf2.lean`), so that `lake exe spec-check` can test the spec against the
bytecode without building any proof.

## The CU bound

The exact cost of the harness build on each input, `Powisf2.powisf2CostOf a b`
(`Builtins/Float/Powisf2/Cost.lean`): its own instructions, which depend only on the bits of
`|b|`, plus each call of `__mulsf3` and `__divsf3` at the exact cost of the callee on the
operands it gets (`Mulsf3.mulsf3CostOf`, `Divsf3.divsf3CostOf`), along the products the
loops compute. Every run costs exactly the bound (`Powisf2.powisf2_cu_exact`).
-/

namespace Builtins.Float

open Sbpf Ieee754

/-- The entry slot of `__powisf2` in the harness program (`Generated/Entries.lean`). -/
def powisf2Entry : Nat := (Generated.entry "powisf2").getD 0

example : (Generated.entry "powisf2").isSome = true := by decide

/-- The spec of `__powisf2`: the `f32` base in the low half of `r1` (`f32Arg`; the high half
may hold anything), the `i32` exponent `b` in the low half of `r2` (the high half is
anything: codegen's caller loads it zero-extended), the result in `r0`, zero-extended:
compiler-rt's square and multiply with correctly rounded `mul` and `div`
(`Binary32.powi`, `Ieee754/Binary32/Powi.lean`), bit for bit, or any quiet NaN where it is
a NaN (`Binary32.AgreesQNaN`). -/
def powisf2Spec : Spec where
  -- The headroom for the nested calls of `__mulsf3` and `__divsf3`, and `FrameOk`
  -- (`Builtins/Correct.lean`): what any build may assume about its frame.
  pre s := s.frames.length + 1 < maxCallDepth ∧ (s.regs 10).toNat + stackFrameSize < 2 ^ 64 ∧
    FrameOk s
  post s s' := (s'.regs 0).toNat < 2 ^ 32 ∧
    Binary32.AgreesQNaN (Binary32.powi (f32Arg (s.regs 1)) ((s.regs 2).setWidth 32))
      (f32Arg (s'.regs 0))
  writes _ _ := False
  cuBound s := Powisf2.powisf2CostOf (s.regs 1) ((s.regs 2).setWidth 32)

end Builtins.Float
