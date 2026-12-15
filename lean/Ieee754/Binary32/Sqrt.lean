import Ieee754.Binary32
import Ieee754.Binary32.QNaN
import Ieee754.Binary64.Sqrt

/-!
# IEEE-754 binary32: square root

`sqrt`, IEEE 754-2019 §5.4.1 `squareRoot` (C's `sqrtf`, LLVM's `llvm.sqrt.f32`), on top
of the reference model (`Ieee754.Binary32`), as `Ieee754.Binary64.Sqrt` states the
binary64 one: `±0` and `+∞` unchanged, NaN for a NaN, `-∞` or a negative finite number,
and for a positive finite `m · 2^e` the integer root `r = ⌊√(m · 2^k)⌋` (`Nat.sqrt`,
`e - k` even, `k` = `sqrtExtra` or one more, so `r ≥ 2^55`) with a sticky bit, rounded
to nearest, ties to even (`roundNearestEven`, exact as `r` has more than two bits beyond
the 24 kept). The result is always normal and finite.

The builtin's spec compares with `sqrt` up to quiet NaNs, by `AgreesQNaN`
(`Ieee754/Binary32/QNaN.lean`; a NaN result may be any quiet NaN, bit 22 set).

`lake exe ieee-check` compares `sqrt` with the host's `sqrtf`.
-/

namespace Ieee754.Binary32

open Ieee754.Binary64 (sqrtExtra)

/-- IEEE 754-2019 `squareRoot` (`sqrtf`): correctly rounded (nearest, ties to even); `±0`
and `+∞` unchanged; NaN for a NaN, `-∞` or any negative finite number. -/
def sqrt (a : Bits) : Bits :=
  match decode a with
  | .nan => nanBits
  | .inf s => if s then nanBits else infBits false
  | .zero s => zeroBits s
  | .finite s m e =>
    if s then nanBits
    else
      let k := if e % 2 = 0 then sqrtExtra else sqrtExtra + 1
      let n := m * 2 ^ k
      let r := Nat.sqrt n
      roundNearestEven false r ((e - k) / 2) (r * r ≠ n)

end Ieee754.Binary32
