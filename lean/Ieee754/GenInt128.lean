import Ieee754.Gen
import Ieee754.Gen32

/-!
# Random operands of the conversions to and from the 128-bit integers

The generators of `lake exe ieee-check` and `lake exe spec-check` for
`Ieee754.Binary64.Int128Conv` and `Ieee754.Binary32.Int128Conv`: binary64 and binary32
values of either sign around the integer and saturation edges of `as u128` / `as i128`
(`1.0`, `2^64`, where the conversion's result needs a second word, `2^127` and `2^128`).

The generators of `lake exe ieee-check` for `Ieee754.Binary64.FromInt128` and
`Ieee754.Binary32.FromInt128`: raw 128-bit patterns, halves from the 64-bit edges, and
integers aimed at the rounding points of a `p`-bit format (`p` kept bits, then a midpoint,
one off it, zero, random bits, or a midpoint broken by one far bit: the sticky bit that a
64-bit window of the value must keep).
-/

open Ieee754.Gen

namespace Ieee754.GenInt128

/-- A random `f64` for `toNat128Sat`/`toInt128Sat`: `Gen.f64`, a value of either sign with
a biased exponent in `1021..=1155` (`|x|` from `1/4` to `2^133`), or one within a few ulps
of `±2^k` for `k` in `{0, 63, 64, 127, 128}`. -/
def fixArg : Gen Ieee754.Binary64.Bits := do
  match ← below 4 with
  | 0 => f64
  | 1 =>
    let E := [1023, 1086, 1087, 1150, 1151][← below 5]!
    let d : Int := (← below 9 : Nat) - 4
    let x := ((E * 2 ^ 52 : Nat) + d).toNat
    return BitVec.ofNat 64 (x + if ← bool then 2 ^ 63 else 0)
  | _ => return mk (← bool) (1021 + (← below 135)) (← frac)

/-- A random `f32` for `toNat128Sat`/`toInt128Sat`: `Gen32.f32`, a value of either sign with
a biased exponent in `125..=255` (`|x|` from `1/4` to `∞` and NaN), or one within a few
ulps of `±2^k` for `k` in `{0, 63, 64, 126, 127}`. -/
def fixArg32 : Gen Ieee754.Binary32.Bits := do
  match ← below 4 with
  | 0 => Ieee754.Gen32.f32
  | 1 =>
    let E := [127, 190, 191, 253, 254][← below 5]!
    let d : Int := (← below 9 : Nat) - 4
    let x := ((E * 2 ^ 23 : Nat) + d).toNat
    return BitVec.ofNat 32 (x + if ← bool then 2 ^ 31 else 0)
  | _ => return Ieee754.Gen32.mk (← bool) (125 + (← below 131)) (← Ieee754.Gen32.frac)

/-- A random natural below `2^n` (`n ≤ 128`). -/
def bits128 (n : Nat) : Gen Nat := do
  let lo ← u64
  let hi ← u64
  return (hi.toNat * 2 ^ 64 + lo.toNat) % 2 ^ n

/-- A random integer below `2^128` near the rounding points of a `p`-bit format. -/
def near (p : Nat) : Gen Nat := do
  let n := 1 + (← below 128)
  if n ≤ p then return 2 ^ (n - 1) + (← bits128 (n - 1))
  let d := n - p
  let kept ← if ← bool then pure (2 ^ p - 1) else pure (2 ^ (p - 1) + (← bits128 (p - 1)))
  let half := 2 ^ (d - 1)
  let far := 2 ^ (← below (min d 64))
  let low ← match ← below 6 with
    | 0 => pure half
    | 1 => pure (half + 1)
    | 2 => pure (half - 1)
    | 3 => pure 0
    | 4 => bits128 d
    | _ => pure (half ||| far)
  return kept * 2 ^ d + low

/-- A 64-bit half: an edge (`0`, `1`, `2^63 - 1`, `2^63`, `2^64 - 1`) or random bits. -/
def half : Gen Nat := do
  match ← below 6 with
  | 0 => pure 0
  | 1 => pure 1
  | 2 => pure (2 ^ 63 - 1)
  | 3 => pure (2 ^ 63)
  | 4 => pure (2 ^ 64 - 1)
  | _ => return (← u64).toNat

/-- A random `u128`: raw, from edge halves, or near the binary64 or binary32 rounding
points. -/
def u128Arg : Gen (BitVec 128) := do
  match ← below 4 with
  | 0 => return BitVec.ofNat 128 (← bits128 128)
  | 1 => return BitVec.ofNat 128 ((← half) * 2 ^ 64 + (← half))
  | 2 => return BitVec.ofNat 128 (← near 53)
  | _ => return BitVec.ofNat 128 (← near 24)

end Ieee754.GenInt128
