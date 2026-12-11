import Sbpf.Triple
import Builtins.Generated.Program
import Builtins.Generated.Entries
import Ieee754.Binary64.IntConv
import Builtins.Correct

/-!
# `__floatdidf`: entry and spec

The entry slot and the spec of `__floatdidf`, in a module of their own (the proof is
`Builtins/Float/Floatdidf.lean`), so that `lake exe spec-check` can test the spec against the
bytecode without building any proof.
-/

namespace Builtins.Float

open Sbpf Ieee754.Binary64

/-- The entry slot of `__floatdidf` in the harness program (`Generated/Entries.lean`). -/
def floatdidfEntry : Nat := (Generated.entry "floatdidf").getD 0

example : (Generated.entry "floatdidf").isSome = true := by decide

/-- The spec of `__floatdidf`: the i64 in `r1` (any bits), the result's bits in `r0`. -/
def floatdidfSpec : Spec where
  -- `FrameOk` (`Builtins/Correct.lean`): what any build may assume about its frame, e.g.
  -- to spill a register. The harness build does not touch the stack.
  pre := FrameOk
  post s s' := s'.regs 0 = ofInt64 (s.regs 1)
  writes _ _ := False
  -- The longest feasible path through the body, which is loop-free (every jump is
  -- forward), counting 1 CU per executed instruction (`lddw` is one). `lake exe
  -- spec-check` checks the bytecode against it.
  cuBound _ := 39

end Builtins.Float
