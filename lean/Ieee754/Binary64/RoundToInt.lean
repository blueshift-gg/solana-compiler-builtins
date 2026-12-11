import Ieee754.Binary64

/-!
# IEEE-754 binary64: rounding to an integral value

IEEE 754-2019 §5.9 `roundToIntegral` in five rounding directions, in the style of the
rest of the model: decode the operand to the exact number `(-1)^s · m · 2^e`, compute
the exact integer it rounds to, and encode that integer (`roundExact`, exact here:
the integer is below `2^53`).

* For `e ≥ 0` the value is already an integer: the result is the operand.
* For `e < 0`, `|x| = q + r / 2^(-e)` with `q = m / 2^(-e)` and `0 ≤ r < 2^(-e)`. The
  magnitude rounds to `q` or `q + 1` as the direction says (`roundUp`), and the result
  keeps the sign of `x`, also when it is zero (`floor(-0.5) = -1`, `ceil(-0.5) = -0`,
  `trunc(-0.5) = -0`, `round(-0.4) = -0`).
* `±0` and `±∞` are their own rounding; a NaN gives the canonical quiet NaN `nanBits`
  (the builtin specs say what their NaN result is).

The directions, and the libm function each one is:

| direction | `RoundDir` | libm | Rust |
| --- | --- | --- | --- |
| toward `-∞` | `down` | `floor` | `f64::floor` |
| toward `+∞` | `up` | `ceil` | `f64::ceil` |
| toward zero | `towardZero` | `trunc` | `f64::trunc` |
| nearest, ties away from zero | `nearestAway` | `round` | `f64::round` |
| nearest, ties to even | `nearestEven` | `rint`, `roundeven`* | `f64::round_ties_even` |

(*`rint` in the default rounding mode, which is the only one sBPF has.)

`lake exe ieee-check` compares each with the host's libm, and
`Ieee754/Binary64/RoundToIntTest.lean` has kernel-checked examples.
-/

namespace Ieee754.Binary64

/-- A rounding direction of `roundToIntegral`. -/
inductive RoundDir where
  | down
  | up
  | towardZero
  | nearestAway
  | nearestEven
  deriving Repr, DecidableEq

/-- Whether a value of sign `s` and magnitude `q + r / d` (`0 ≤ r < d`, `d` a power of two
at least 2) rounds to the magnitude `q + 1` (else to `q`). -/
def roundUp : RoundDir → Bool → Nat → Nat → Nat → Bool
  | .down, s, _, r, _ => s && r != 0
  | .up, s, _, r, _ => !s && r != 0
  | .towardZero, _, _, _, _ => false
  | .nearestAway, _, _, r, d => decide (d ≤ 2 * r)
  | .nearestEven, _, q, r, d => decide (d < 2 * r) || (decide (2 * r = d) && q % 2 == 1)

/-- IEEE 754 `roundToIntegral` in direction `dir` (§5.9), exact semantics: the integer
nearest the operand in that direction, with the operand's sign. -/
def roundToIntegral (dir : RoundDir) (x : Bits) : Bits :=
  match decode x with
  | .nan => nanBits
  | .inf s => infBits s
  | .zero s => zeroBits s
  | .finite s m e =>
    if 0 ≤ e then x
    else
      let d := 2 ^ (-e).toNat
      let q := m / d
      let r := m % d
      roundExact s (q + if roundUp dir s q r d then 1 else 0) 0

/-- `floor`: toward `-∞`. -/
def floor : Bits → Bits := roundToIntegral .down

/-- `ceil`: toward `+∞`. -/
def ceil : Bits → Bits := roundToIntegral .up

/-- `trunc`: toward zero. -/
def trunc : Bits → Bits := roundToIntegral .towardZero

/-- `round`: to nearest, ties away from zero. -/
def round : Bits → Bits := roundToIntegral .nearestAway

/-- `rint` / `roundeven`: to nearest, ties to even. -/
def roundEven : Bits → Bits := roundToIntegral .nearestEven

end Ieee754.Binary64
