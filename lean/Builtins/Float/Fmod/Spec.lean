import Sbpf.Triple
import Builtins.Generated.Program
import Builtins.Generated.Entries
import Ieee754.Binary64.Fmod
import Ieee754.Binary64.MinMax
import Builtins.Correct

/-!
# `fmod`: entry and spec

The entry slot and the spec of `fmod`, in a module of their own (the proof is
`Builtins/Float/Fmod.lean`), so that `lake exe spec-check` can test the spec against the
bytecode without building any proof.

The CU bound depends on the operands: the reduction loop runs over the exponent difference
`d` of `x` and `y`, at 18 CUs per 88 bits and 4 CUs per 11 bits of the rest
(`fmodCost`).
-/

namespace Builtins.Float

open Sbpf Ieee754.Binary64

/-- The entry slot of `fmod` in the harness program (`Generated/Entries.lean`). -/
def fmodEntry : Nat := (Generated.entry "fmod").getD 0

example : (Generated.entry "fmod").isSome = true := by decide

/-- The CUs of the normalization and packing of a nonzero remainder, at most, for the
exponent `ey` (`y`'s biased exponent less one, `0` for a subnormal `y`): the halving steps
that shift the remainder `r` by `s = 52 - log₂ r` cost `15 + 3·[s ≥ 32] + 2·(1-bits of
s mod 32)`, then `7` for a normal result (`s ≤ ey`) or `3` for a subnormal one. The
maximum over `s ≤ 52`: `s = 47` (`33`) for `ey ≥ 47`, `s = 31` (`32`), `s = 15` (`30`),
else `s = 47` subnormal (`29`). -/
def fmodNormMax (ey : Nat) : Nat :=
  if 47 ≤ ey then 33 else if 31 ≤ ey then 32 else if 15 ≤ ey then 30 else 29

/-- The CU bound of `fmod x y`, from the operands' biased exponents `E` (of `x`) and `F`
(of `y`): with `ey = F - 1` (`0` for a subnormal `y`) and the exponent difference
`d = E - 1 - ey`, the reduction costs `18` per round of 88 bits and `4` per 11 bits of the
rest, around 43 CUs of tests, unpacking and the last step (2 more for a subnormal `y`),
and the normalization at most `fmodNormMax ey`. The early exits (a NaN, `|x| < |y|`, two
subnormals) cost at most 24, below the bound on every input. -/
def fmodCost (x y : BitVec 64) : Nat :=
  let ey := biasedExp y - 1
  let d := biasedExp x - 1 - ey
  43 + (if biasedExp y = 0 then 2 else 0) + 18 * (d / 88) + 4 * (d % 88 / 11) + fmodNormMax ey

/-- The spec of `fmod`: inputs in `r1`, `r2` (any bits), result in `r0`: `x - trunc(x / y)
· y`, exact, with the sign of `x` (`Binary64.fmod`, `Ieee754/Binary64/Fmod.lean`), bit for
bit; a quiet NaN (any payload) where the model gives a NaN: a NaN operand, `x = ±∞` or
`y = ±0`. -/
def fmodSpec : Spec where
  -- `FrameOk` (`Builtins/Correct.lean`): what any build may assume about its frame, e.g.
  -- to spill a register. The harness build does not touch the stack.
  pre := FrameOk
  post s s' := AgreesQNaN (fmod (s.regs 1) (s.regs 2)) (s'.regs 0)
  writes _ _ := False
  -- Tight: `fmod_not_cu` refutes the bound minus one at a costliest input.
  cuBound s := fmodCost (s.regs 1) (s.regs 2)

end Builtins.Float
