import Ieee754.Binary32

/-!
# IEEE-754 binary32: C's `fmodf`

`fmod x y` (C `fmodf`, Rust's `%` on `f32`), the binary32 twin of
`Ieee754.Binary64.fmod` (`Ieee754/Binary64/Fmod.lean`): `x - trunc(x / y) · y` computed
exactly from the decoded operands, scaled to their common exponent `e = min ex ey`
(`Int.tdiv` truncates toward zero), and encoded with `roundExact`, which is exact here.
The result has the sign of `x`, also when it is zero; `x = ±0` (with `y` neither zero nor
NaN) and finite `x` with `y = ±∞` give `x`; a NaN operand, `x = ±∞` or `y = ±0` give the
canonical quiet NaN `nanBits`.

`lake exe ieee-check` compares it with the host's libm `fmodf`.
-/

namespace Ieee754.Binary32

open Ieee754.Binary64 (Value signed)

/-- C's `fmodf`: `x - trunc(x / y) · y`, exact, with the sign of `x`; NaN for a NaN
operand, `x = ±∞` or `y = ±0`. -/
def fmod (x y : Bits) : Bits :=
  match decode x, decode y with
  | .nan, _ => nanBits
  | _, .nan => nanBits
  | .inf _, _ => nanBits
  | _, .zero _ => nanBits
  | .zero _, _ => x
  | .finite _ _ _, .inf _ => x
  | .finite s mx ex, .finite sy my ey =>
    let e := min ex ey
    let a : Int := signed s (mx * 2 ^ (ex - e).toNat)
    let b : Int := signed sy (my * 2 ^ (ey - e).toNat)
    roundExact s (a - a.tdiv b * b).natAbs e

end Ieee754.Binary32
