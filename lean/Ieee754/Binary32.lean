import Ieee754.Binary64

/-!
# IEEE-754 binary32: a reference model

The binary32 twin of `Ieee754.Binary64`, written the same way (`Nat`, `Int` and `BitVec`
only, no host `Float32`): every operation computes the exact result and rounds once.

* `decode` turns 32 bits into a `Value` (the format-free type of `Binary64`): `nan`,
  `inf s`, `zero s`, or `finite s m e`, the number `(-1)^s · m · 2^e` with
  `0 < m < 2^24` and `-149 ≤ e ≤ 104`. `isNaN`, `isInf`, `isZero`, `isSubnormal`,
  `isNormal`, `isFinite` classify a pattern.
* `roundExact s m e` rounds the exact number `(-1)^s · m · 2^e` (any `m : Nat`, any
  `e : Int`) to the nearest binary32, ties to even, with overflow to infinity and gradual
  underflow (a result that rounds to zero keeps the sign `s`). `roundNearestEven`
  rounds a number known up to a sticky bit, as in `Binary64`; `roundRat s n d e` rounds
  the rational `(-1)^s · n / d · 2^e` (`d > 0`).
* `add`, `sub`, `mul`, `div`: IEEE 754-2019 §6, §7.2; a NaN result is the canonical
  quiet NaN `nanBits`, and the specs accept any NaN where the model gives one
  (`AgreesNaN`).
* `le`, `lt`, `ge`, `gt`, `eq`, `unord`: the IEEE comparisons, via `scaled`, an exact
  integer image of every non-NaN value.
* `toBinary64` (f32 → f64, exact) and `ofBinary64` (f64 → f32, nearest even).

The format-generic pieces are `Binary64`'s, used as they are (`Value`, `signed`,
`shiftRightRNE`), so `Binary64` and every spec built on it are unchanged.
`lake exe ieee-check` compares every operation with the host's `Float32`.
-/

namespace Ieee754.Binary32

open Ieee754.Binary64 (Value signed shiftRightRNE)

/-- A binary32 bit pattern. -/
abbrev Bits := BitVec 32

/-! ## Fields and decoding -/

/-- The sign bit (bit 31). -/
def sign (x : Bits) : Bool := decide (2 ^ 31 ≤ x.toNat)

/-- The biased exponent (bits 23..30). -/
def biasedExp (x : Bits) : Nat := x.toNat / 2 ^ 23 % 2 ^ 8

/-- The fraction (bits 0..22). -/
def fraction (x : Bits) : Nat := x.toNat % 2 ^ 23

def decode (x : Bits) : Value :=
  let s := sign x
  let E := biasedExp x
  let f := fraction x
  if E = 255 then
    if f = 0 then .inf s else .nan
  else if E = 0 then
    if f = 0 then .zero s else .finite s f (-149)
  else .finite s (2 ^ 23 + f) ((E : Int) - 150)

/-! ## Classification -/

def isNaN (x : Bits) : Bool := decode x == .nan

def isInf (x : Bits) : Bool := biasedExp x == 255 && fraction x == 0

def isZero (x : Bits) : Bool := biasedExp x == 0 && fraction x == 0

def isSubnormal (x : Bits) : Bool := biasedExp x == 0 && fraction x != 0

def isNormal (x : Bits) : Bool := biasedExp x != 0 && biasedExp x != 255

def isFinite (x : Bits) : Bool := biasedExp x != 255

/-! ## Encoding -/

/-- `2^31` if `s`, else `0`. -/
def signBit (s : Bool) : Nat := if s then 2 ^ 31 else 0

/-- The canonical quiet NaN. -/
def nanBits : Bits := 0x7fc00000

def infBits (s : Bool) : Bits := BitVec.ofNat 32 (signBit s + 255 * 2 ^ 23)

def zeroBits (s : Bool) : Bits := BitVec.ofNat 32 (signBit s)

/-- `neg x`: flip the sign bit (IEEE `negate`, also on NaN). -/
def neg (x : Bits) : Bits := x ^^^ 0x80000000

/-- Pack a rounded significand `mant < 2^24` with quantum exponent `q ≥ -149`, where
`mant ≥ 2^23` (normal) or `q = -149` (subnormal or zero). Biased exponents `≥ 255`
overflow to infinity. -/
def pack (s : Bool) (mant : Nat) (q : Int) : Bits :=
  if mant < 2 ^ 23 then
    BitVec.ofNat 32 (signBit s + mant)
  else
    let B := q + 150
    if 255 ≤ B then infBits s
    else BitVec.ofNat 32 (signBit s + B.toNat * 2 ^ 23 + (mant - 2 ^ 23))

/-! ## The value of a finite float -/

/-- The value of a decoded finite (nonzero) float as `(numerator, denominator)`:
`(-1)^s · m · 2^e = num / den` with `den` a power of two. -/
def toFrac (s : Bool) (m : Nat) (e : Int) : Int × Nat :=
  if 0 ≤ e then (signed s (m * 2 ^ e.toNat), 1) else (signed s m, 2 ^ (-e).toNat)

/-! ## Rounding -/

/-- The quantum exponent (exponent of the ulp) of the binary32 result for a nonzero exact
value whose leading bit has weight `2^E`: `E - 23`, but never below `-149`. -/
def quantum (E : Int) : Int := max (E - 23) (-149)

/-- Round the exact number `(-1)^s · m · 2^e` to binary32, nearest, ties to even. -/
def roundExact (s : Bool) (m : Nat) (e : Int) : Bits :=
  if m = 0 then zeroBits s
  else
    let q := quantum ((Nat.log2 m : Int) + e)
    let mant := if q ≤ e then m * 2 ^ (e - q).toNat else shiftRightRNE m (q - e).toNat
    -- `mant ≤ 2^24`; `2^24` is a carry into the next binade.
    if mant = 2 ^ 24 then pack s (2 ^ 23) (q + 1) else pack s mant q

/-- Round `x` with `m · 2^e ≤ |x| < (m + 1) · 2^e` (equality iff `¬sticky`) and sign
`s`, nearest, ties to even. Exact when `sticky = false`, or when the result's ulp is at
least `2^(e+1)` (as in `Binary64.roundNearestEven`). -/
def roundNearestEven (s : Bool) (m : Nat) (e : Int) (sticky : Bool) : Bits :=
  roundExact s (2 * m + if sticky then 1 else 0) (e - 1)

/-- Round the rational `(-1)^s · n / d · 2^e` (`d > 0`) to binary32, nearest, ties to
even: the quotient scaled by `2^k` and a sticky bit, `k` chosen so that
`e - k + 1 ≤ -149`. Every binary32 ulp is at least `2^-149 ≥ 2^(e-k+1)`, so the sticky
rounding is exact (`roundNearestEven`). -/
def roundRat (s : Bool) (n d : Nat) (e : Int) : Bits :=
  let k := (e + 150).toNat
  roundNearestEven s (n * 2 ^ k / d) (e - k) (n * 2 ^ k % d ≠ 0)

/-! ## Arithmetic -/

/-- `a + b`. -/
def add (a b : Bits) : Bits :=
  match decode a, decode b with
  | .nan, _ => nanBits
  | _, .nan => nanBits
  | .inf s, .inf t => if s = t then infBits s else nanBits
  | .inf s, _ => infBits s
  | _, .inf t => infBits t
  | .zero s, .zero t => zeroBits (s && t)
  | .zero _, .finite .. => b
  | .finite .., .zero _ => a
  | .finite s ma ea, .finite t mb eb =>
    let e := min ea eb
    let z := signed s (ma * 2 ^ (ea - e).toNat) + signed t (mb * 2 ^ (eb - e).toNat)
    -- An exact zero sum is `+0` under round to nearest.
    if z = 0 then zeroBits false else roundExact (decide (z < 0)) z.natAbs e

/-- `a - b = a + (-b)`. -/
def sub (a b : Bits) : Bits := add a (neg b)

/-- `a · b`. -/
def mul (a b : Bits) : Bits :=
  match decode a, decode b with
  | .nan, _ => nanBits
  | _, .nan => nanBits
  | .inf _, .zero _ => nanBits
  | .zero _, .inf _ => nanBits
  | .inf s, .inf t => infBits (s ^^ t)
  | .inf s, .finite t .. => infBits (s ^^ t)
  | .finite s .., .inf t => infBits (s ^^ t)
  | .zero s, .zero t => zeroBits (s ^^ t)
  | .zero s, .finite t .. => zeroBits (s ^^ t)
  | .finite s .., .zero t => zeroBits (s ^^ t)
  | .finite s ma ea, .finite t mb eb => roundExact (s ^^ t) (ma * mb) (ea + eb)

/-- `a / b`. -/
def div (a b : Bits) : Bits :=
  match decode a, decode b with
  | .nan, _ => nanBits
  | _, .nan => nanBits
  | .inf _, .inf _ => nanBits
  | .zero _, .zero _ => nanBits
  | .inf s, .zero t => infBits (s ^^ t)
  | .inf s, .finite t .. => infBits (s ^^ t)
  | .zero s, .inf t => zeroBits (s ^^ t)
  | .finite s .., .inf t => zeroBits (s ^^ t)
  | .finite s .., .zero t => infBits (s ^^ t)
  | .zero s, .finite t .. => zeroBits (s ^^ t)
  | .finite s ma ea, .finite t mb eb => roundRat (s ^^ t) ma mb (ea - eb)

/-! ## Conversions between binary32 and binary64 -/

/-- f32 → f64 (`__extendsfdf2`): exact. A NaN gives the canonical binary64 NaN. -/
def toBinary64 (a : Bits) : Binary64.Bits :=
  match decode a with
  | .nan => Binary64.nanBits
  | .inf s => Binary64.infBits s
  | .zero s => Binary64.zeroBits s
  | .finite s m e => Binary64.roundExact s m e

/-- f64 → f32 (`__truncdfsf2`): round to nearest, ties to even, overflow to `±∞`,
gradual underflow (a result that rounds to zero keeps the sign). A NaN gives the
canonical binary32 NaN. -/
def ofBinary64 (a : Binary64.Bits) : Bits :=
  match Binary64.decode a with
  | .nan => nanBits
  | .inf s => infBits s
  | .zero s => zeroBits s
  | .finite s m e => roundExact s m e

/-! ## Comparisons -/

/-- An exact integer image of the non-NaN values, monotone in their real value: finite
values scaled by `2^149` (so exact integers), `±0 ↦ 0`, and `±∞` beyond every finite
value (`|finite| · 2^149 < 2^277`). `none` on NaN. -/
def scaled : Value → Option Int
  | .nan => none
  | .inf s => some (signed s (2 ^ 280))
  | .zero _ => some 0
  | .finite s m e => some (signed s (m * 2 ^ (e + 149).toNat))

/-- `a ≤ b` (false if either is NaN). -/
def le (a b : Bits) : Bool :=
  match scaled (decode a), scaled (decode b) with
  | some x, some y => decide (x ≤ y)
  | _, _ => false

/-- `a < b` (false if either is NaN). -/
def lt (a b : Bits) : Bool :=
  match scaled (decode a), scaled (decode b) with
  | some x, some y => decide (x < y)
  | _, _ => false

/-- `a = b` (false if either is NaN; `-0 = +0`). -/
def eq (a b : Bits) : Bool :=
  match scaled (decode a), scaled (decode b) with
  | some x, some y => decide (x = y)
  | _, _ => false

/-- `a` and `b` are unordered: either is NaN. -/
def unord (a b : Bits) : Bool := isNaN a || isNaN b

/-- `a ≥ b` (false if either is NaN). -/
def ge (a b : Bits) : Bool := le b a

/-- `a > b` (false if either is NaN). -/
def gt (a b : Bits) : Bool := lt b a

/-! ## Agreement up to NaN payloads -/

/-- `r` is the model's result `expected`, except that any NaN stands for a NaN
`expected`. -/
def AgreesNaN (expected r : Bits) : Prop :=
  if isNaN expected then isNaN r = true else r = expected

instance (expected r : Bits) : Decidable (AgreesNaN expected r) := by
  unfold AgreesNaN; infer_instance

end Ieee754.Binary32
