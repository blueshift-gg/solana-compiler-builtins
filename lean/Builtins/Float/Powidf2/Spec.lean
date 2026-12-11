import Sbpf.Triple
import Builtins.Generated.Program
import Builtins.Generated.Entries
import Ieee754.Binary64.Powi
import Builtins.Float.Powidf2.Cost
import Builtins.Correct

/-!
# `__powidf2`: entry and spec

The entry slot and the spec of `__powidf2`, in a module of their own (the proof is
`Builtins/Float/Powidf2.lean`), so that `lake exe spec-check` can test the spec against the
bytecode without building any proof.

## The CU bound

The exact cost of the harness build on each input, `Powidf2.powidf2CostOf a b`
(`Builtins/Float/Powidf2/Cost.lean`): its own instructions, which depend only on the bits of
`|b|`, plus each call of `__muldf3` and `__divdf3` at the exact cost of the callee on the
operands it gets (`Muldf3.muldf3CostOf`, `Divdf3.divdf3CostOf`), along the products the
loops compute. Every run costs exactly the bound (`Powidf2.powidf2_cu_exact`).
-/

namespace Builtins.Float

open Sbpf Ieee754.Binary64

/-- The entry slot of `__powidf2` in the harness program (`Generated/Entries.lean`). -/
def powidf2Entry : Nat := (Generated.entry "powidf2").getD 0

example : (Generated.entry "powidf2").isSome = true := by decide

/-- The spec of `__powidf2`: the base `a` in `r1` (any bits), the exponent `b` in the low
32 bits of `r2` (an `i32`; the high half is anything: codegen's caller loads it
zero-extended), the result in `r0`: compiler-rt's square and multiply with correctly
rounded `mul` and `div` (`Binary64.powi`, `Ieee754/Binary64/Powi.lean`), bit for bit, any
NaN where it is a NaN. -/
def powidf2Spec : Spec where
  -- The headroom for the nested calls of `__muldf3` and `__divdf3`, and `FrameOk`
  -- (`Builtins/Correct.lean`): what any build may assume about its frame.
  pre s := s.frames.length + 1 < maxCallDepth ∧ (s.regs 10).toNat + stackFrameSize < 2 ^ 64 ∧
    FrameOk s
  post s s' := AgreesNaN (powi (s.regs 1) ((s.regs 2).setWidth 32)) (s'.regs 0)
  writes _ _ := False
  cuBound s := Powidf2.powidf2CostOf (s.regs 1) ((s.regs 2).setWidth 32)

end Builtins.Float
