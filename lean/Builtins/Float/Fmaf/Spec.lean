import Sbpf.Triple
import Ieee754.Binary32.Fma
import Builtins.Float.CmpSfSpec
import Builtins.Correct

/-!
# `fmaf`: spec

The spec of `fmaf`, in a module of its own (the proof is `Builtins/Float/Fmaf/General.lean`,
the entry slot `Builtins/Float/Fmaf.lean`), so that `lake exe spec-check` can test the spec against the
bytecode without building any proof.
-/

namespace Builtins.Float

open Sbpf Ieee754

/-- The spec of `fmaf` (`f32::mul_add`): the `f32`s `x`, `y`, `z` in the low halves of `r1`,
`r2`, `r3` (`f32Arg`; the high halves may hold anything), the result in `r0`,
zero-extended: IEEE 754-2019 `fusedMultiplyAdd` (`Binary32.fma`,
`Ieee754/Binary32/Fma.lean`), `x · y + z` rounded once to nearest, ties to even, bit for
bit (signed zeros included), or any quiet NaN where it is NaN (`Binary32.AgreesQNaN`). -/
def fmafSpec : Spec where
  -- `FrameOk` (`Builtins/Correct.lean`): what any build may assume about its frame, e.g.
  -- to spill a register. The harness build spills to its frame on the special-operand
  -- path.
  pre := FrameOk
  post s s' := (s'.regs 0).toNat < 2 ^ 32 ∧
    Binary32.AgreesQNaN (Binary32.fma (f32Arg (s.regs 1)) (f32Arg (s.regs 2)) (f32Arg (s.regs 3)))
      (f32Arg (s'.regs 0))
  writes _ _ := False
  -- The longest path through the body, which is loop-free (every jump is forward but the
  -- `goto`s back to the joins): a special `z` (`-0`), a product so far below it that it is
  -- the sticky bit alone, every step of the normalization and the subnormal rounding.
  -- It is feasible (`fmaf_not_cu164`), so the bound is exact.
  cuBound _ := 165

end Builtins.Float
