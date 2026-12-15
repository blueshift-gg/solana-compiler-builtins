import Sbpf.Triple
import Ieee754.Binary64.Fma
import Ieee754.Binary64.MinMax
import Builtins.Correct

/-!
# `fma`: spec

The spec of `fma`, in a module of its own (the proof is `Builtins/Float/Fma/General.lean`,
the entry slot `Builtins/Float/Fma.lean`), so that `lake exe spec-check` can test the spec against the
bytecode without building any proof.
-/

namespace Builtins.Float

open Sbpf Ieee754.Binary64

/-- The spec of `fma` (`f64::mul_add`): the `f64`s `x`, `y`, `z` in `r1`, `r2`, `r3`, the
result in `r0`: IEEE 754-2019 `fusedMultiplyAdd` (`Binary64.fma`,
`Ieee754/Binary64/Fma.lean`), `x · y + z` rounded once to nearest, ties to even, bit for
bit (signed zeros included), or any quiet NaN where it is NaN (`AgreesQNaN`,
`Ieee754/Binary64/MinMax.lean`). -/
def fmaSpec : Spec where
  -- `FrameOk` (`Builtins/Correct.lean`): what any build may assume about its frame, e.g.
  -- to spill a register. The harness build spills to its frame.
  pre := FrameOk
  post s s' := AgreesQNaN (fma (s.regs 1) (s.regs 2) (s.regs 3)) (s'.regs 0)
  writes _ _ := False
  -- The longest path through the body, which is loop-free (every jump is forward but the
  -- `goto`s back to the joins): a subnormal `z`, a product just below `-z` (cancelling
  -- to its last bit, `2^-1146`), every step of the normalization and the subnormal
  -- rounding. It is feasible (`fma_not_cu248`), so the bound is exact.
  cuBound _ := 249

end Builtins.Float
