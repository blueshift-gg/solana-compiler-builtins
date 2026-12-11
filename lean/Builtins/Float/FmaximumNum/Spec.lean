import Sbpf.Triple
import Builtins.Generated.Program
import Builtins.Generated.Entries
import Ieee754.Binary64.MinMax
import Builtins.Correct

/-!
# `fmaximum_num`: entry and spec

The entry slot and the spec of `fmaximum_num`, in a module of their own (the proof is
`Builtins/Float/FmaximumNum.lean`), so that `lake exe spec-check` can test the spec against the bytecode
without building any proof.
-/

namespace Builtins.Float

open Sbpf Ieee754.Binary64

/-- The entry slot of `fmaximum_num` in the harness program (`Generated/Entries.lean`). -/
def fmaximumNumEntry : Nat := (Generated.entry "fmaximum_num").getD 0

example : (Generated.entry "fmaximum_num").isSome = true := by decide

/-- The spec of `fmaximum_num`: inputs in `r1`, `r2` (any bits), result in `r0`: IEEE 754-2019 `maximumNumber`
(`Ieee754/Binary64/MinMax.lean`, `-0 < +0`), bit for bit, or any quiet NaN where it is NaN. -/
def fmaximumNumSpec : Spec where
  -- `FrameOk` (`Builtins/Correct.lean`): what any build may assume about its frame, e.g.
  -- to spill a register. The harness build does not touch the stack.
  pre := FrameOk
  post s s' := AgreesQNaN (maximumNumber (s.regs 1) (s.regs 2)) (s'.regs 0)
  writes _ _ := False
  -- The longest path through the body, which is loop-free (every jump is forward),
  -- counting 1 CU per executed instruction (`lddw` is one). `lake exe spec-check`
  -- recomputes this from the bytecode and fails if it differs, and also runs the
  -- bytecode against the bound.
  cuBound _ := 15

end Builtins.Float
