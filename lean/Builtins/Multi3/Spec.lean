import Sbpf.Triple
import Builtins.Correct

/-!
# `__multi3`: spec

The spec of `__multi3`, in a module of its own (the proof is `Builtins/Multi3/General.lean`, the entry
slot `Builtins/Multi3.lean`), so that `lake exe spec-check` can test the spec against the bytecode
without building any proof.
-/

namespace Builtins

open Sbpf

/-- The spec of `__multi3`: `a = r2:r1`, `b = r4:r3`, result `r2:r0 = (a * b) mod 2^128`. -/
def multi3Spec : Spec where
  -- `FrameOk` (`Builtins/Correct.lean`): what any build may assume about its frame, e.g.
  -- to spill a register. The harness build does not touch the stack.
  pre := FrameOk
  post s s' := s'.regs 2 ++ s'.regs 0 = (s.regs 2 ++ s.regs 1) * (s.regs 4 ++ s.regs 3)
  writes _ _ := False
  cuBound _ := 36

end Builtins
