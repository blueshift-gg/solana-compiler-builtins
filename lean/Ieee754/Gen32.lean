import Ieee754.Gen
import Ieee754.Binary32

/-!
# Random binary32 operands

The binary32 operand generators of `lake exe ieee-check` and `lake exe spec-check`, on
`Ieee754.Gen`'s `Rng`: draws biased toward specials, subnormals, binade edges and sparse
significands, operand pairs for the arithmetic and comparisons, and binary64 operands of
`ofBinary64` (f64 → f32) aimed at its rounding midpoints, its overflow threshold and its
subnormal results.
-/

open Ieee754.Gen

namespace Ieee754.Gen32

open Ieee754.Binary32 (Bits)

def mk (s : Bool) (E f : Nat) : Bits :=
  BitVec.ofNat 32 (Binary32.signBit s + E % 256 * 2 ^ 23 + f % 2 ^ 23)

/-- A random 23-bit fraction: uniform, sparse (top `k` bits), runs of ones, or one bit. -/
def frac : Gen Nat := do
  match ← below 6 with
  | 0 | 1 => bits 23
  | 2 => let k ← below 24; return (← bits k) * 2 ^ (23 - k)
  | 3 => let k ← below 24; return 2 ^ 23 - 2 ^ k
  | 4 => let k ← below 24; return 2 ^ k - 1
  | _ => let k ← below 23; return 2 ^ k + (← below 2)

/-- Special and edge values. -/
def specials : Array Nat := #[
  0x00000000, 0x80000000,     -- ±0
  0x7f800000, 0xff800000,     -- ±∞
  0x7fc00000, 0xffc00000,     -- quiet NaN
  0x7f800001, 0x7fa00000,     -- signaling NaN
  0x7fffffff, 0xffffffff,     -- NaN, all ones
  0x00000001, 0x007fffff,     -- min / max subnormal
  0x00800000, 0x00800001,     -- min normal
  0x7f7fffff, 0x7f000000,     -- max finite, 2^127
  0x3f800000, 0x40000000,     -- 1, 2
  0x3f000000, 0x3f800001,     -- 0.5, 1 + ulp
  0x3f7fffff, 0x4b800000,     -- 1 - ulp/2, 2^24
  0x00400000, 0x33800000]     -- half min normal, 2^-24

/-- A random binary32 bit pattern, biased toward interesting values. -/
def f32 : Gen Bits := do
  let s ← bool
  match ← below 10 with
  | 0 | 1 => return BitVec.ofNat 32 (← u64).toNat
  | 2 =>
    let x := specials[← below specials.size]!
    let d := (← below 5 : Nat)
    let x := if ← bool then x + d else x + 2 ^ 32 - d
    return BitVec.ofNat 32 (x ^^^ if ← bool then 2 ^ 31 else 0)
  | 3 => return mk s 0 (← frac)
  | 4 => return mk s [1, 2, 3, 252, 253, 254][← below 6]! (← frac)
  | 5 | 6 => return mk s (127 - 30 + (← below 60)) (← frac)
  | _ => return mk s (← below 255) (← frac)

/-- A random pair for a binary operation or comparison. -/
def pair : Gen (Bits × Bits) := do
  let a ← f32
  match ← below 7 with
  | 0 | 1 | 2 => return (a, ← f32)
  | 3 =>  -- nearby exponents
    let d : Int := (← below 61 : Nat) - 30
    let E := ((Binary32.biasedExp a : Int) + d).toNat % 255
    return (a, mk (← bool) E (← frac))
  | 4 =>  -- cancellation
    let k := (← below 9 : Nat)
    let b := Binary32.neg a + BitVec.ofNat 32 k - BitVec.ofNat 32 (← below 9)
    return (a, if ← bool then Binary32.neg b else b)
  | 5 =>  -- equal values, ±0, the same bits
    match ← below 3 with
    | 0 => return (a, a)
    | 1 => return (a, Binary32.neg a)
    | _ => return (mk (← bool) 0 0, mk (← bool) 0 0)
  | _ =>  -- product/quotient exponents near the subnormal range or overflow
    let Ea := (← below 255)
    let hi ← below 30
    let any ← below 300
    let target := if ← bool then 127 + hi else any
    let Eb := ((target : Int) - Ea + 127).toNat % 255
    return (mk (← bool) Ea (← frac), mk (← bool) Eb (← frac))

/-- A random binary64 operand of `ofBinary64`: mostly in or near binary32's range, with
the 29 bits that rounding drops set to a midpoint, one off it, zero, or random. -/
def f64ForF32 : Gen Binary64.Bits := do
  match ← below 4 with
  | 0 => Ieee754.Gen.f64
  | _ =>
    -- Binary32's exponents (subnormal results down to -150 and below, overflow above).
    let E := 1023 - 160 + (← below 300)
    let hi ← bits 23
    let lo : Nat ← match ← below 6 with
      | 0 => pure (2 ^ 28)                          -- tie
      | 1 => pure (2 ^ 28 + 1)                      -- just above
      | 2 => pure (2 ^ 28 - 1)                      -- just below
      | 3 => pure 0                                 -- exact
      | 4 => bits 29
      | _ => pure (2 ^ (← below 29))                -- one bit
    return Ieee754.Gen.mk (← bool) E (hi * 2 ^ 29 + lo)

/-- `x` as `0x` and 8 hex digits. -/
def hex32 (x : BitVec 32) : String :=
  let s := String.ofList (Nat.toDigits 16 x.toNat)
  "0x" ++ "".pushn '0' (8 - s.length) ++ s

end Ieee754.Gen32
