import Sbpf.Triple
import Builtins.Generated.Program
import Builtins.Generated.Entries
import Ieee754.Binary64
import Builtins.Correct

/-!
# `__floatundidf`: entry and spec

The entry slot and the spec of `__floatundidf`, in a module of their own (the proof is
`Builtins/Float/Floatundidf.lean`), so that `lake exe spec-check` can test the spec against the bytecode
without building any proof.
-/

namespace Builtins.Float

open Sbpf Ieee754.Binary64

/-- The entry slot of `__floatundidf` in the harness program (`Generated/Entries.lean`). -/
def floatundidfEntry : Nat := (Generated.entry "floatundidf").getD 0

example : (Generated.entry "floatundidf").isSome = true := by decide

/-- The spec of `__floatundidf`: inputs in `r1` (any bits), result in `r0`. -/
def floatundidfSpec : Spec where
  -- `FrameOk` (`Builtins/Correct.lean`): what any build may assume about its frame, e.g.
  -- to spill a register. The harness build does not touch the stack.
  pre := FrameOk
  post s s' := s'.regs 0 = ofNat64 (s.regs 1)
  writes _ _ := False
  -- The longest path through the body, which is loop-free (every jump is forward),
  -- counting 1 CU per executed instruction (`lddw` is one). `lake exe spec-check`
  -- recomputes this from the bytecode and fails if it differs, and also runs the
  -- bytecode against the bound.
  cuBound _ := 58

end Builtins.Float
