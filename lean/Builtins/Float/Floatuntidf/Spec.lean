import Sbpf.Triple
import Builtins.Generated.Program
import Builtins.Generated.Entries
import Ieee754.Binary64.FromInt128
import Builtins.Correct

/-!
# `__floatuntidf`: entry and spec

The entry slot and the spec of `__floatuntidf` (u128 → f64, `x as f64`), in a module of their own (the proof
is `Builtins/Float/Floatuntidf.lean`), so that `lake exe spec-check` can test the spec against the
bytecode without building any proof.
-/

namespace Builtins.Float

open Sbpf Ieee754.Binary64

/-- The entry slot of `__floatuntidf` in the harness program (`Generated/Entries.lean`). -/
def floatuntidfEntry : Nat := (Generated.entry "floatuntidf").getD 0

example : (Generated.entry "floatuntidf").isSome = true := by decide

/-- The spec of `__floatuntidf`: the u128 `r2:r1` (high:low, as LLVM's callers pass it; any bits), the result's bits in `r0`: the rounding to nearest, ties to even (`ofNat128`; `0 ↦ +0`, always finite). -/
def floatuntidfSpec : Spec where
  -- `FrameOk` (`Builtins/Correct.lean`): what any build may assume about its frame, e.g.
  -- to spill a register. The harness build does not touch the stack.
  pre := FrameOk
  post s s' := s'.regs 0 = ofNat128 (s.regs 2 ++ s.regs 1)
  writes _ _ := False
  -- The longest path through the body, which is loop-free (every jump is forward), taken
  -- by `2^64` (`hi = 1`, `lo = 0`): the high word takes every normalization step and the sticky bit is clear. `lake exe spec-check` checks the bytecode against it.
  cuBound _ := 48

end Builtins.Float
