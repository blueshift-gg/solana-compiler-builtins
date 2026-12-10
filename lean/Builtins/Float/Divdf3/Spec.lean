import Sbpf.Triple
import Builtins.Generated.Program
import Builtins.Generated.Entries
import Ieee754.Binary64
import Builtins.Correct

/-!
# `__divdf3`: entry and spec

The entry slot and the spec of `__divdf3`, in a module of their own (the proof is
`Builtins/Float/Divdf3.lean`), so that `lake exe spec-check` can test the spec against the bytecode
without building any proof.
-/

namespace Builtins.Float

open Sbpf Ieee754.Binary64

/-- The entry slot of `__divdf3` in the harness program (`Generated/Entries.lean`). -/
def divdf3Entry : Nat := (Generated.entry "divdf3").getD 0

example : (Generated.entry "divdf3").isSome = true := by decide

/-- The spec of `__divdf3`: inputs in `r1`, `r2` (any bits), result in `r0`. -/
def divdf3Spec : Spec where
  -- `FrameOk` (`Builtins/Correct.lean`): what any build may assume about its frame, e.g.
  -- to spill a register. The harness build does not touch the stack.
  pre := FrameOk
  post s s' := AgreesNaN (div (s.regs 1) (s.regs 2)) (s'.regs 0)
  writes _ _ := False
  -- The worst feasible path, counting 1 CU per executed instruction (`lddw` is one):
  -- two subnormal operands, a normal result and no exact tie, 11 CUs below the longest
  -- syntactic path (208), which no input can take. Proved tight by `divdf3_not_cu196`,
  -- with the witness input in `Divdf3/Worst.lean`.
  cuBound _ := 197

end Builtins.Float
