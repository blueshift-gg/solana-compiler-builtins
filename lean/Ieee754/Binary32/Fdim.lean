import Ieee754.Binary32

/-!
# IEEE-754 binary32: `fdim`

C's `fdimf` (Rust's deprecated `f32::abs_sub`) on top of the binary32 model
(`Ieee754.Binary32`): `a - b` (`sub`, rounded to nearest, ties to even) if `a > b`, `+0`
if `a ≤ b`, NaN if either operand is NaN. The binary32 twin of `Binary64.fdim`
(`Ieee754/Binary64/MinMax.lean`). `lake exe ieee-check` compares it with the host's
`Float32` (`fdim32`).
-/

namespace Ieee754.Binary32

/-- C's `fdimf`: `a - b` if `a > b`, `+0` if `a ≤ b`, NaN if either operand is NaN. -/
def fdim (a b : Bits) : Bits :=
  if isNaN a || isNaN b then nanBits
  else if gt a b then sub a b else zeroBits false

end Ieee754.Binary32
