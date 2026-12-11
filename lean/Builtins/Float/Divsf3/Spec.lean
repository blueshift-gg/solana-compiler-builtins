import Sbpf.Triple
import Ieee754.Binary32
import Builtins.Float.CmpSfSpec
import Builtins.Correct

/-!
# `__divsf3`: spec

The spec of `__divsf3`, in a module of its own (the proof is `Builtins/Float/Divsf3/General.lean`,
the entry slot `Builtins/Float/Divsf3.lean`), so that `lake exe spec-check` can test the spec against the
bytecode without building any proof.
-/

namespace Builtins.Float

open Sbpf Ieee754

/-- The spec of `__divsf3` (f32 `a / b`): the f32 inputs in the low halves of `r1`, `r2`
(`f32Arg`; the high halves may hold anything), the binary32 result in `r0`, zero-extended
(LLVM's callers take an `f32` result as zero-extended and use the register unmasked, as
for `__truncdfsf2`). The result is the model's quotient bit for bit (`Binary32.div`:
rounded to nearest, ties to even, with subnormal results, overflow to `±∞`, signed zeros
and `x / ±0 = ±∞`), including its NaN: every NaN result is the quiet NaN `0x7fc00000`
(`Binary32.nanBits`), whatever the operands' payloads and signs. -/
def divsf3Spec : Spec where
  -- `FrameOk` (`Builtins/Correct.lean`): what any build may assume about its frame, e.g.
  -- to spill a register. The harness build does not touch the stack.
  pre := FrameOk
  post s s' := s'.regs 0 = (Binary32.div (f32Arg (s.regs 1)) (f32Arg (s.regs 2))).setWidth 64
  writes _ _ := False
  -- The worst feasible path, counting 1 CU per executed instruction (`lddw` is one): a
  -- subnormal dividend normalized by every step of the binary search from its 8-bit
  -- shift on, a normal divisor with the larger significand, and an exact subnormal
  -- quotient, below the longest syntactic path, which needs a subnormal divisor and a
  -- subnormal quotient together. Proved tight by `divsf3_not_cu83`, with the witness
  -- input in `Divsf3/Worst.lean`.
  cuBound _ := 84

end Builtins.Float
