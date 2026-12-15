import Sbpf.Triple
import Ieee754.Binary64.FromInt128
import Builtins.Correct

/-!
# `__floattidf`: spec

The spec of `__floattidf` (i128 → f64, `x as f64`), in a module of their own (the proof
is `Builtins/Float/Floattidf.lean`), so that `lake exe spec-check` can test the spec against the
bytecode without building any proof.
-/

namespace Builtins.Float

open Sbpf Ieee754.Binary64

/-- The spec of `__floattidf`: the i128 `r2:r1` (high:low, as LLVM's callers pass it; any bits), the result's bits in `r0`: the rounding to nearest, ties to even (`ofInt128`; `0 ↦ +0`, always finite). -/
def floattidfSpec : Spec where
  -- `FrameOk` (`Builtins/Correct.lean`): what any build may assume about its frame, e.g.
  -- to spill a register. The harness build does not touch the stack.
  pre := FrameOk
  post s s' := s'.regs 0 = ofInt128 (s.regs 2 ++ s.regs 1)
  writes _ _ := False
  -- The longest path through the body, which is loop-free (every jump is forward), taken
  -- by `-2^64`: the negation with a zero low half, then every normalization step of the high word. `lake exe spec-check` checks the bytecode against it.
  cuBound _ := 58

end Builtins.Float
