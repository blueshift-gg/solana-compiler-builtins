import Sbpf.Triple
import Builtins.Generated.Program
import Builtins.Generated.Entries
import Ieee754.Binary32.MinMax
import Builtins.Float.CmpSfSpec
import Builtins.Correct

/-!
# `fmaximum_numf`: entry and spec

The entry slot and the spec of `fmaximum_numf`, in a module of their own (the proof is
`Builtins/Float/FmaximumNumf.lean`), so that `lake exe spec-check` can test the spec against the bytecode
without building any proof.
-/

namespace Builtins.Float

open Sbpf Ieee754

/-- The entry slot of `fmaximum_numf` in the harness program (`Generated/Entries.lean`). -/
def fmaximumNumfEntry : Nat := (Generated.entry "fmaximum_numf").getD 0

example : (Generated.entry "fmaximum_numf").isSome = true := by decide

/-- The spec of `fmaximum_numf`: the f32 inputs in the low halves of `r1`, `r2` (`f32Arg`; the high
halves may hold anything), the f32 result in `r0`, zero-extended (LLVM's callers use a
softened `float` libcall result as `zeroext`, unmasked). The low half is IEEE 754-2019
`maximumNumber` (`Ieee754/Binary32/MinMax.lean`: the greater operand, a NaN operand ignored unless both are NaN, `-0 < +0`), bit for bit, or any
quiet NaN where it is NaN (`Binary32.AgreesQNaN`). -/
def fmaximumNumfSpec : Spec where
  -- `FrameOk` (`Builtins/Correct.lean`): what any build may assume about its frame, e.g.
  -- to spill a register. The harness build does not touch the stack.
  pre := FrameOk
  post s s' := (s'.regs 0).toNat < 2 ^ 32 ∧
    Binary32.AgreesQNaN (Binary32.maximumNumber (f32Arg (s.regs 1)) (f32Arg (s.regs 2))) (f32Arg (s'.regs 0))
  writes _ _ := False
  -- The longest path through the body, which is loop-free (every jump is forward),
  -- counting 1 CU per executed instruction (`lddw` is one). `lake exe spec-check`
  -- recomputes this from the bytecode and fails if it differs, and also runs the
  -- bytecode against the bound.
  cuBound _ := 17

end Builtins.Float
