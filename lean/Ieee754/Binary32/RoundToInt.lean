import Ieee754.Binary32
import Ieee754.Binary64.RoundToInt

/-!
# IEEE-754 binary32: rounding to an integral value

The binary32 twin of `Ieee754/Binary64/RoundToInt.lean`: IEEE 754-2019 §5.9
`roundToIntegral` in five rounding directions, defined from exact values. Decode the
operand to the exact number `(-1)^s · m · 2^e`, compute the exact integer it rounds to,
and encode that integer (`roundExact`, exact here: the integer is below `2^24`).

* For `e ≥ 0` the value is already an integer: the result is the operand.
* For `e < 0`, `|x| = q + r / 2^(-e)` with `q = m / 2^(-e)` and `0 ≤ r < 2^(-e)`. The
  magnitude rounds to `q` or `q + 1` as the direction says (`Binary64.roundUp`, which
  is format-free), and the result keeps the sign of `x`, also when it is zero
  (`floor(-0.5) = -1`, `ceil(-0.5) = -0`, `trunc(-0.5) = -0`, `round(-0.4) = -0`).
* `±0` and `±∞` are their own rounding; a NaN gives the canonical quiet NaN `nanBits`
  (the builtin specs say what their NaN result is).

The directions (`Binary64.RoundDir`), and the libm function each one is:

| direction | `RoundDir` | libm | Rust |
| --- | --- | --- | --- |
| toward `-∞` | `down` | `floorf` | `f32::floor` |
| toward `+∞` | `up` | `ceilf` | `f32::ceil` |
| toward zero | `towardZero` | `truncf` | `f32::trunc` |
| nearest, ties away from zero | `nearestAway` | `roundf` | `f32::round` |
| nearest, ties to even | `nearestEven` | `rintf`, `roundevenf`* | `f32::round_ties_even` |

(*`rintf` in the default rounding mode, which is the only one sBPF has.)

`lake exe ieee-check` compares each with the host's libm, and
`Ieee754/Binary32/RoundToIntTest.lean` has kernel-checked examples.
-/

namespace Ieee754.Binary32

open Ieee754.Binary64 (RoundDir roundUp)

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

/-- `floorf`: toward `-∞`. -/
def floor : Bits → Bits := roundToIntegral .down

/-- `ceilf`: toward `+∞`. -/
def ceil : Bits → Bits := roundToIntegral .up

/-- `truncf`: toward zero. -/
def trunc : Bits → Bits := roundToIntegral .towardZero

/-- `roundf`: to nearest, ties away from zero. -/
def round : Bits → Bits := roundToIntegral .nearestAway

/-- `rintf` / `roundevenf`: to nearest, ties to even. -/
def roundEven : Bits → Bits := roundToIntegral .nearestEven

end Ieee754.Binary32
