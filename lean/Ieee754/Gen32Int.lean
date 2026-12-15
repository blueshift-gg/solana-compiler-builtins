import Ieee754.Gen
import Ieee754.Gen32

/-!
# Random operands of the binary32 integer conversions

The generators of `lake exe ieee-check` (and `lake exe spec-check`) for
`Ieee754.Binary32.IntConv`: integers aimed at binary32's rounding points (a 24-bit
significand followed by a midpoint, one off it, zero, random bits or a single bit), and
binary32 values around the integer and saturation edges of `as u64` / `as i64`.
-/

open Ieee754.Gen

namespace Ieee754.Gen32Int

/-- A random integer below `2^n` (`25 ≤ n ≤ 64`) near binary32's rounding points, or any
integer below `2^25` one time in eight. -/
def intNear (n : Nat) : Gen Nat := do
  if (← below 8) == 0 then return ← bits 25
  let lead := 24 + (← below (n - 24))
  let drop := lead - 23
  let sig := 2 ^ 23 + (← bits 23)
  let half := 2 ^ (drop - 1)
  let low ← match ← below 6 with
    | 0 => pure half
    | 1 => pure (half + 1)
    | 2 => pure (half - 1)
    | 3 => pure 0
    | 4 => bits drop
    | _ => pure (2 ^ (← below drop))
  return sig * 2 ^ drop + low

/-- A random `u64`: `Gen.u64Arg`, or one near binary32's rounding points. -/
def u64Arg : Gen (BitVec 64) := do
  if ← bool then Ieee754.Gen.u64Arg else return BitVec.ofNat 64 (← intNear 64)

/-- A random `u32`: raw bits, or one near binary32's rounding points. -/
def u32Arg : Gen (BitVec 32) := do
  if ← bool then return BitVec.ofNat 32 (← u64).toNat
  else return BitVec.ofNat 32 (← intNear 32)

/-- A random `f32` for `toNat64Sat`/`toInt64Sat`: `Gen32.f32`, or a value within a few
ulps of `±2^k` for `k` in `-2..=65` (`1.0`, `2^63`, `2^64` among them). -/
def fixArg : Gen Ieee754.Binary32.Bits := do
  if ← bool then Ieee754.Gen32.f32
  else
    let E := 125 + (← below 68)
    let d : Int := (← below 9 : Nat) - 4
    let x := ((E * 2 ^ 23 : Nat) + d).toNat
    return BitVec.ofNat 32 (x + if ← bool then 2 ^ 31 else 0)

end Ieee754.Gen32Int
