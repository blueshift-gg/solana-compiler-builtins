import Sbpf.Triple
import Builtins.Generated.Program
import Builtins.Generated.Entries
import Ieee754.Binary32.Sqrt
import Builtins.Float.CmpSfSpec
import Builtins.Correct

/-!
# `sqrtf`: entry and spec

The entry slot and the spec of `sqrtf`, in a module of their own (the proof is
`Builtins/Float/Sqrtf.lean`), so that `lake exe spec-check` can test the spec against the
bytecode without building any proof.
-/

namespace Builtins.Float

open Sbpf Ieee754

/-- The entry slot of `sqrtf` in the harness program (`Generated/Entries.lean`). -/
def sqrtfEntry : Nat := (Generated.entry "sqrtf").getD 0

-- The extraction found the entry (otherwise `sqrtfEntry` would be the `getD` default).
#guard (Generated.entry "sqrtf").isSome

/-- The spec of `sqrtf`: the `f32` in the low half of `r1` (`f32Arg`; the high half may
hold anything), the result in `r0`, zero-extended: IEEE 754-2019 `squareRoot`
(`Ieee754/Binary32/Sqrt.lean`), correctly rounded, bit for bit (`-0 ↦ -0`), or any quiet
NaN where it is NaN (`Binary32.AgreesQNaN`). -/
def sqrtfSpec : Spec where
  -- `FrameOk` (`Builtins/Correct.lean`): what any build may assume about its frame, e.g.
  -- to spill a register. The harness build does not touch the stack.
  pre := FrameOk
  post s s' := (s'.regs 0).toNat < 2 ^ 32 ∧
    Binary32.AgreesQNaN (Binary32.sqrt (f32Arg (s.regs 1))) (f32Arg (s'.regs 0))
  writes _ _ := False
  -- The worst feasible path, 1 CU per executed instruction (`lddw` is one): a subnormal
  -- operand of 2 or 3 significant bits (three steps of the normalization). The longest
  -- syntactic path (62) takes all four steps, which no operand does. Proved tight by
  -- `sqrtf_not_cu59`.
  cuBound _ := 60

end Builtins.Float
