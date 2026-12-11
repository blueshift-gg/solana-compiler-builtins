import Sbpf.Triple
import Ieee754.Binary64
import Builtins.Correct

/-!
# `__negdf2`: spec

The spec of `__negdf2`, in a module of its own (the proof is `Builtins/Float/Negdf2/General.lean`,
the entry slot `Builtins/Float/Negdf2.lean`), so that `lake exe spec-check` can test the spec against the bytecode
without building any proof.
-/

namespace Builtins.Float

open Sbpf

/-- The spec of `__negdf2`: input in `r1` (any bits), result in `r0`. -/
def negdf2Spec : Spec where
  -- `FrameOk` (`Builtins/Correct.lean`): what any build may assume about its frame, e.g.
  -- to spill a register. The harness build does not touch the stack.
  pre := FrameOk
  post s s' := s'.regs 0 = s.regs 1 ^^^ 0x8000000000000000#64
  writes _ _ := False
  cuBound _ := 4

end Builtins.Float
