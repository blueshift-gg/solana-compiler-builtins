import Sbpf.Triple
import Builtins.Generated.Program
import Builtins.Generated.Entries
import Ieee754.Binary64
import Builtins.Correct

/-!
# `__muldf3`: entry and spec

The entry slot and the spec of `__muldf3`, in a module of their own (the proof is
`Builtins/Float/Muldf3.lean`), so that `lake exe spec-check` can test the spec against the bytecode
without building any proof.
-/

namespace Builtins.Float

open Sbpf Ieee754.Binary64

/-- The entry slot of `__muldf3` in the harness program (`Generated/Entries.lean`). -/
def muldf3Entry : Nat := (Generated.entry "muldf3").getD 0

example : (Generated.entry "muldf3").isSome = true := by decide

/-- The spec of `__muldf3`: inputs in `r1`, `r2` (any bits), result in `r0`. -/
def muldf3Spec : Spec where
  -- `FrameOk` (`Builtins/Correct.lean`): what any build may assume about its frame, e.g.
  -- to spill a register. The harness build does not touch the stack.
  pre := FrameOk
  post s s' := AgreesNaN (mul (s.regs 1) (s.regs 2)) (s'.regs 0)
  writes _ _ := False
  -- The worst feasible path, counting 1 CU per executed instruction (`lddw` is one):
  -- two subnormal operands, both `leading_zeros`, and the flush to `±0`. Proved tight:
  -- `muldf3_not_cu194` refutes 194 with the witness of `Muldf3/Worst.lean`. The longest
  -- syntactic path (221) combines both normalizations with a rounded result, which no
  -- input reaches (`Muldf3/Annot.lean`: the variants split on two subnormal operands).
  cuBound _ := 195

end Builtins.Float
