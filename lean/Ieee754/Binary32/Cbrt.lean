import Ieee754.Binary32
import Ieee754.Binary32.QNaN
import Ieee754.Binary64.Cbrt

/-!
# IEEE-754 binary32: cube root

`cbrt` (C's `cbrtf`), on top of the reference model (`Ieee754.Binary32`), as
`Ieee754.Binary64.Cbrt` states the binary64 one: correctly rounded (nearest, ties to
even; libm's `cbrtf` need not be), `cbrt(-x) = -cbrt(x)`, `±0` and `±∞` unchanged, NaN
for a NaN. A finite `(-1)^s · m · 2^e` gives the integer root `r = ⌊∛(m · 2^k)⌋`
(`icbrt`, `3 ∣ e - k`, `k` = `cbrtExtra` plus `(e - cbrtExtra) mod 3`, so `r ≥ 2^55`)
with a sticky bit, rounded to nearest, ties to even (`roundNearestEven`, exact as `r` has
more than two bits beyond the 24 kept). The result is always normal and finite.

`cbrtf`'s spec compares with `AgreesQNaN` (`Ieee754/Binary32/QNaN.lean`): a NaN result may
be any quiet NaN, bit 22 set.

`lake exe ieee-check` checks `cbrt` against the definition of correct rounding, exactly,
and counts how often the host's libm `cbrtf` differs.
-/

namespace Ieee754.Binary32

open Ieee754.Binary64 (icbrt cbrtExtra)

/-- The cube root (`cbrtf`), correctly rounded (nearest, ties to even); `±0` and `±∞`
unchanged; NaN for a NaN. -/
def cbrt (a : Bits) : Bits :=
  match decode a with
  | .nan => nanBits
  | .inf s => infBits s
  | .zero s => zeroBits s
  | .finite s m e =>
    let k := cbrtExtra + ((e - cbrtExtra) % 3).toNat
    let n := m * 2 ^ k
    let r := icbrt n
    roundNearestEven s r ((e - k) / 3) (r * r * r ≠ n)

end Ieee754.Binary32
