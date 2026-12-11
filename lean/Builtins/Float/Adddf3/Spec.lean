import Sbpf.Triple
import Ieee754.Binary64
import Builtins.Correct

/-!
# `__adddf3`: spec

The spec of `__adddf3`, in a module of its own (the proof is `Builtins/Float/Adddf3/General.lean`,
the entry slot `Builtins/Float/Adddf3.lean`), so that `lake exe spec-check` can test the spec against the bytecode
without building any proof.
-/

namespace Builtins.Float

open Sbpf Ieee754.Binary64

/-- The spec of `__adddf3`: inputs in `r1`, `r2` (any bits), result in `r0`. -/
def adddf3Spec : Spec where
  -- `FrameOk` (`Builtins/Correct.lean`): what any build may assume about its frame, e.g.
  -- to spill a register. The harness build does not touch the stack.
  pre := FrameOk
  post s s' := AgreesNaN (add (s.regs 1) (s.regs 2)) (s'.regs 0)
  writes _ _ := False
  -- The most expensive feasible path through the body, which is loop-free (every jump
  -- is forward), counting 1 CU per executed instruction (`lddw` is one): 14 below the
  -- longest syntactic path (250), which no input takes. Proved tight by
  -- `adddf3_not_cu235`, witnessed in `Adddf3/Worst.lean`.
  cuBound _ := 236

end Builtins.Float
