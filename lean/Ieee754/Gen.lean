import Ieee754.Binary64

/-!
# Random binary64 operands

The operand generators shared by `lake exe ieee-check` (the model against the host's
`Float`) and `lake exe spec-check` (the builtin bytecode against its spec): a
splitmix64 `Rng` and draws biased toward specials, subnormals, binade edges, sparse
significands (exact results and rounding ties), cancellation, subnormal and
overflowing results, and exact subnormal division ties.
-/

open Ieee754.Binary64

namespace Ieee754.Gen

/-! ## splitmix64 -/

structure Rng where
  s : UInt64

def Rng.next (g : Rng) : UInt64 × Rng :=
  let s := g.s + 0x9e3779b97f4a7c15
  let z := s
  let z := (z ^^^ (z >>> 30)) * 0xbf58476d1ce4e5b9
  let z := (z ^^^ (z >>> 27)) * 0x94d049bb133111eb
  (z ^^^ (z >>> 31), ⟨s⟩)

abbrev Gen := StateM Rng

def u64 : Gen UInt64 := modifyGet Rng.next

/-- Uniform in `[0, n)` (`n > 0`; slight bias is irrelevant here). -/
def below (n : Nat) : Gen Nat := return (← u64).toNat % n

def bool : Gen Bool := return (← u64) % 2 == 1

/-- `n` random low bits. -/
def bits (n : Nat) : Gen Nat := return (← u64).toNat % 2 ^ n

def mk (s : Bool) (E f : Nat) : Bits :=
  BitVec.ofNat 64 (signBit s + E % 2048 * 2 ^ 52 + f % 2 ^ 52)

/-- A random 52-bit fraction of one of several shapes: uniform, only the top `k` bits
random (sparse, so results are often exact or ties), runs of ones/zeros, or one bit. -/
def frac : Gen Nat := do
  match ← below 6 with
  | 0 | 1 => bits 52
  | 2 => let k ← below 53; return (← bits k) * 2 ^ (52 - k)
  | 3 => let k ← below 53; return 2 ^ 52 - 2 ^ k           -- ones above bit k
  | 4 => let k ← below 53; return 2 ^ k - 1                -- ones below bit k
  | _ => let k ← below 52; return 2 ^ k + (← below 2)       -- one bit (+1)

/-- Special and edge values. -/
def specials : Array Nat := #[
  0x0000000000000000, 0x8000000000000000,           -- ±0
  0x7ff0000000000000, 0xfff0000000000000,           -- ±∞
  0x7ff8000000000000, 0xfff8000000000000,           -- quiet NaN
  0x7ff0000000000001, 0x7ff4000000000000,           -- signaling NaN
  0x7fffffffffffffff, 0xffffffffffffffff,           -- NaN, all ones
  0x0000000000000001, 0x000fffffffffffff,           -- min / max subnormal
  0x0010000000000000, 0x0010000000000001,           -- min normal
  0x7fefffffffffffff, 0x7fe0000000000000,           -- max finite, 2^1023
  0x3ff0000000000000, 0x4000000000000000,           -- 1, 2
  0x3fe0000000000000, 0x3ff0000000000001,           -- 0.5, 1 + ulp
  0x3fefffffffffffff, 0x4340000000000000,           -- 1 - ulp/2, 2^53
  0x43e0000000000000, 0x43f0000000000000,           -- 2^63, 2^64
  0x43efffffffffffff, 0x433fffffffffffff,           -- below 2^64, below 2^53
  0x0008000000000000, 0x3ca0000000000000]           -- half min normal, 2^-53

/-- A random binary64 bit pattern, biased toward interesting values. -/
def f64 : Gen Bits := do
  let s ← bool
  match ← below 10 with
  | 0 | 1 => return BitVec.ofNat 64 (← u64).toNat
  | 2 =>
    let x := specials[← below specials.size]!
    let d := (← below 5 : Nat)
    let x := if ← bool then x + d else x + 2 ^ 64 - d
    return BitVec.ofNat 64 (x ^^^ if ← bool then 2 ^ 63 else 0)
  | 3 => return mk s 0 (← frac)                                     -- subnormal / zero
  | 4 => return mk s [1, 2, 3, 2044, 2045, 2046][← below 6]! (← frac) -- binade edges
  | 5 | 6 => return mk s (1023 - 70 + (← below 140)) (← frac)       -- around 1
  | _ => return mk s (← below 2047) (← frac)                        -- any finite

/-- A random pair for a binary operation, biased toward rounding-heavy cases. -/
def pair : Gen (Bits × Bits) := do
  let a ← f64
  match ← below 9 with
  | 0 | 1 | 2 => return (a, ← f64)
  | 3 =>  -- nearby exponents: alignment shifts around the precision, ties
    let d : Int := (← below 121 : Nat) - 60
    let E := ((biasedExp a : Int) + d).toNat % 2047
    return (a, mk (← bool) E (← frac))
  | 4 =>  -- cancellation: -a perturbed in the low bits
    let k := (← below 9 : Nat)
    let b := neg a + BitVec.ofNat 64 k - BitVec.ofNat 64 (← below 9)
    return (a, if ← bool then neg b else b)
  | 5 =>  -- equal values, ±0, the same bits
    match ← below 3 with
    | 0 => return (a, a)
    | 1 => return (a, neg a)
    | _ => return (mk (← bool) 0 0, mk (← bool) 0 0)
  | 6 =>  -- product/quotient exponents near the subnormal range or overflow
    let Ea := (← below 2047)
    let hi ← below 60
    let any ← below 2100
    let target := if ← bool then 1023 + hi else any
    let Eb := ((target : Int) - Ea + 1023).toNat % 2047
    return (mk (← bool) Ea (← frac), mk (← bool) Eb (← frac))
  | 8 =>  -- quotients at (or one ulp of `a` off) a subnormal tie: a / b = m · 2^-1075,
          -- m odd; the only exact division ties. `roundExact` is exact here.
    let mq := 2 * (← bits 25) + 1
    let mb := 2 * (← bits 26) + 1
    let eb : Int := 1 + (← below 1000 : Nat)
    let b := roundExact (← bool) mb eb
    let a := roundExact (← bool) (mq * mb) (eb - 1075)
    let d ← below 3
    return (a + BitVec.ofNat 64 d - 1, b)
  | _ =>  -- sparse significands: products with about 53..56 significant bits
    let k1 ← below 53
    let k2 := (55 - k1 + (← below 5)) % 53
    let fa := (← bits k1) * 2 ^ (52 - k1)
    let fb := (← bits k2) * 2 ^ (52 - k2)
    let Ea := 1 + (← below 2046)
    let r ← below 2046
    let Eb := if ← bool then 1 + r else (2046 + 1023 - Ea) % 2046 + 1
    return (mk (← bool) Ea fa, mk (← bool) Eb fb)

/-- A random `u64` for `ofNat64`: random bit length, random trailing zeros, and
halfway patterns `(2^54 · j + 2^k)` around the 53-bit precision. -/
def u64Arg : Gen (BitVec 64) := do
  match ← below 5 with
  | 0 => return BitVec.ofNat 64 (← u64).toNat
  | 1 => let n ← below 65; return BitVec.ofNat 64 (← bits n)
  | 2 => let n ← below 65; let z ← below 65; return BitVec.ofNat 64 ((← bits n) * 2 ^ z)
  | 3 =>  -- ties and near-ties: a 54-bit odd-ended number, shifted
    let m := 2 ^ 53 + (← bits 53) / 2 * 2 + 1
    let k ← below 11
    let d : Int := (← below 3 : Nat) - 1
    return BitVec.ofNat 64 (((m * 2 ^ k : Nat) : Int) + d).toNat
  | _ => return BitVec.ofNat 64 [0, 1, 2 ^ 53, 2 ^ 53 + 1, 2 ^ 63, 2 ^ 64 - 1,
      2 ^ 64 - 1024, 2 ^ 64 - 1025, 2 ^ 63 + 1024][← below 9]!

/-- A random `f64` for `toNat64Sat`: mostly in or around `[0.5, 2^65)`. -/
def fixArg : Gen Bits := do
  match ← below 3 with
  | 0 => f64
  | _ => return mk ((← below 4) == 0) (1021 + (← below 68)) (← frac)

/-- `x` as `0x` and 16 hex digits. -/
def hex (x : BitVec 64) : String :=
  let s := String.ofList (Nat.toDigits 16 x.toNat)
  "0x" ++ "".pushn '0' (16 - s.length) ++ s

end Ieee754.Gen
