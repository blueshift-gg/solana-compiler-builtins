import Ieee754.Binary64

/-!
# IEEE-754 binary64: C's `fmod`

`fmod x y` (C `fmod`, Rust's `%` on `f64`) is `x - trunc(x / y) · y` computed exactly,
in the style of the rest of the model: decode both operands to exact numbers
`(-1)^s · m · 2^e`, scale them to the common exponent `e = min ex ey` (integers `a`, `b`
in units of `2^e`), take the exact integer remainder `a - tdiv(a, b) · b` (`Int.tdiv`
truncates toward zero, so this is `x - trunc(x / y) · y` in units of `2^e`), and encode
it (`roundExact`, exact here: the remainder is a multiple of `2^e` with `e` at least the
smaller operand's exponent, and smaller in magnitude than `y`).

* The result has the sign of `x`, also when it is zero (`fmod(-6, 3) = -0`): the
  remainder is `0` or has the sign of `a`, and `roundExact` gives a zero the sign `s`.
* `x = ±0` with `y` neither zero nor NaN gives `x`; finite `x` with `y = ±∞` gives `x`.
* NaN for a NaN operand, `x = ±∞` or `y = ±0` (IEEE 754-2019 §7.2; C's `fmod` in its
  Annex F), the canonical quiet NaN `nanBits` (the builtin specs say what their NaN
  result is).

`lake exe ieee-check` compares it with the host's libm `fmod`.
-/

namespace Ieee754.Binary64

/-- C's `fmod`: `x - trunc(x / y) · y`, exact, with the sign of `x`; NaN for a NaN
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

end Ieee754.Binary64
