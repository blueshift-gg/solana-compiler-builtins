import Sbpf.Triple
import Builtins.Generated.Program
import Builtins.Generated.Entries
import Ieee754.Binary32.Fmod
import Builtins.Float.CmpSfSpec
import Builtins.Correct

/-!
# `fmodf`: entry and spec

The entry slot and the spec of `fmodf`, in a module of their own (the proof is
`Builtins/Float/Fmodf.lean`), so that `lake exe spec-check` can test the spec against the
bytecode without building any proof.

The CU bound depends on the operands: the reduction loop runs over the exponent difference
`d` of `x` and `y`, at 4 CUs per 40 bits (`fmodfCost`).
-/

namespace Builtins.Float

open Sbpf Ieee754

/-- The entry slot of `fmodf` in the harness program (`Generated/Entries.lean`). -/
def fmodfEntry : Nat := (Generated.entry "fmodf").getD 0

example : (Generated.entry "fmodf").isSome = true := by decide

/-- `r` is the binary32 result `expected`, except that where `expected` is a NaN, `r` is
any quiet NaN (all exponent bits and the quiet bit, bit 22, set; any sign and payload). -/
def fmodfAgrees (expected r : Binary32.Bits) : Prop :=
  if Binary32.isNaN expected then 0x7fc00000 ≤ r.toNat % 2 ^ 31 else r = expected

instance (expected r : Binary32.Bits) : Decidable (fmodfAgrees expected r) := by
  unfold fmodfAgrees; infer_instance

/-- The CUs from the last reduction step on, at most, for the exponent `ey` (`y`'s biased
exponent less one, `0` for a subnormal `y`): the last step and the zero test (4), the
halving steps that shift the remainder `r` by `s = 23 - log₂ r` (`7` for `8 ≤ s < 16`, `5`
for `s ≥ 16`, `4` below, then `3 + 2·(1-bits of s mod 8)`), and `7` for a normal result
(`s ≤ ey`) or `6` for a subnormal one. The maximum: `s = 15`, normal (`27`) for `ey ≥ 15`,
subnormal (`26`) below. -/
def fmodfNormMax (ey : Nat) : Nat := if 15 ≤ ey then 27 else 26

/-- The CU bound of `fmodf x y`, from the operands' biased exponents `E` (of `x`) and `F`
(of `y`): with `ex = E - 1`, `ey = F - 1` (`0` for a subnormal) and the exponent
difference `d = ex - ey`, the reduction costs `4` per 40 bits of `d`, around 36 CUs of
tests and unpacking (2 more for each subnormal operand) and at most `fmodfNormMax ey`. The
early exits (a NaN, `|x| < |y|`) cost at most 21, below the bound on every input. -/
def fmodfCost (x y : BitVec 64) : Nat :=
  let E := Binary32.biasedExp (f32Arg x)
  let F := Binary32.biasedExp (f32Arg y)
  let d := (E - 1) - (F - 1)
  36 + (if F = 0 then 2 else 0) + (if E = 0 then 2 else 0) + 4 * (d / 40) + fmodfNormMax (F - 1)

/-- The spec of `fmodf`: the f32 inputs in the low halves of `r1`, `r2` (`f32Arg`; the high
halves may hold anything), the binary32 result in `r0`, zero-extended (LLVM's callers take
an `f32` libcall result as zero-extended): `x - trunc(x / y) · y`, exact, with the sign of
`x` (`Binary32.fmod`, `Ieee754/Binary32/Fmod.lean`), bit for bit; a quiet NaN (any payload)
where the model gives a NaN: a NaN operand, `x = ±∞` or `y = ±0`. -/
def fmodfSpec : Spec where
  -- `FrameOk` (`Builtins/Correct.lean`): what any build may assume about its frame, e.g.
  -- to spill a register. The harness build does not touch the stack.
  pre := FrameOk
  post s s' := (s'.regs 0).toNat < 2 ^ 32 ∧
    fmodfAgrees (Binary32.fmod (f32Arg (s.regs 1)) (f32Arg (s.regs 2))) (f32Arg (s'.regs 0))
  writes _ _ := False
  -- Tight: `fmodf_not_cu` refutes the bound minus one at an input that costs it.
  cuBound s := fmodfCost (s.regs 1) (s.regs 2)

end Builtins.Float
