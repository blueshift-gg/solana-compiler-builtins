/-!
# IEEE-754 binary64: a reference model

A specification-level model of the binary64 operations our float builtins implement,
written with `Nat`, `Int` and `BitVec` only (no host `Float`, no rationals). Every
operation is "compute the exact result, then round once":

* `decode` turns 64 bits into a `Value`: `nan`, `inf s`, `zero s`, or `finite s m e`,
  the number `(-1)^s · m · 2^e` with `0 < m < 2^53` and `-1074 ≤ e ≤ 971`.
* `roundExact s m e` rounds the exact number `(-1)^s · m · 2^e` (any `m : Nat`, any
  `e : Int`) to the nearest binary64, ties to even, with overflow to infinity and
  gradual underflow (a result that rounds to zero keeps the sign `s`).
* `roundNearestEven s m e sticky` rounds a number known only up to a sticky bit:
  `m · 2^e ≤ |x| < (m + 1) · 2^e`, with equality iff `sticky = false`. It is
  `roundExact s (2m + sticky) (e - 1)`, which is exact as long as `sticky = false` or
  the result's ulp is at least `2^(e+1)` (e.g. `m ≥ 2^54`): then `x` and
  `(m + ½) · 2^e` lie strictly between the same two multiples of `2^e`, so on the same
  side of every rounding midpoint.
* `add`, `sub`, `mul`, `div`: the exact sum/product (as integers scaled by a common
  power of two) or a quotient with 110 extra bits and a sticky bit, then rounding.
  Special operands follow IEEE 754-2019 §6 and §7.2. A NaN result is the canonical
  quiet NaN `nanBits`; the builtin specs accept any NaN where the model gives a NaN
  (`AgreesNaN`), so the payload never matters.
* `ofNat64`: `u64 → f64` (`__floatundidf`), round to nearest even.
* `toNat64Sat`: `f64 → u64` (`__fixunsdfdi`), Rust's saturating `as u64`: truncation
  toward zero, NaN and negatives to 0, `≥ 2^64` (and `+∞`) to `u64::MAX`.
* `le`, `lt`, `ge`, `gt`, `eq`: the IEEE ordered comparisons (false on any NaN operand,
  `-0 = +0`), via `scaled`, an exact integer image of every non-NaN value; `unord`:
  either operand is NaN.

`lake exe ieee-check` (`IeeeCheck.lean`) compares every operation with the host's
`Float` on random, special-biased bit patterns.
-/

namespace Ieee754.Binary64

/-- A binary64 bit pattern. -/
abbrev Bits := BitVec 64

/-- A decoded binary64 value. `finite s m e` is `(-1)^s · m · 2^e`, `0 < m`. -/
inductive Value where
  | nan
  | inf (s : Bool)
  | zero (s : Bool)
  | finite (s : Bool) (m : Nat) (e : Int)
  deriving Repr, DecidableEq

/-! ## Fields and decoding -/

/-- The sign bit (bit 63). -/
def sign (x : Bits) : Bool := decide (2 ^ 63 ≤ x.toNat)

/-- The biased exponent (bits 52..62). -/
def biasedExp (x : Bits) : Nat := x.toNat / 2 ^ 52 % 2 ^ 11

/-- The fraction (bits 0..51). -/
def fraction (x : Bits) : Nat := x.toNat % 2 ^ 52

def decode (x : Bits) : Value :=
  let s := sign x
  let E := biasedExp x
  let f := fraction x
  if E = 2047 then
    if f = 0 then .inf s else .nan
  else if E = 0 then
    if f = 0 then .zero s else .finite s f (-1074)
  else .finite s (2 ^ 52 + f) ((E : Int) - 1075)

def isNaN (x : Bits) : Bool := decode x == .nan

/-! ## Encoding -/

/-- `2^63` if `s`, else `0`. -/
def signBit (s : Bool) : Nat := if s then 2 ^ 63 else 0

/-- The canonical quiet NaN. -/
def nanBits : Bits := 0x7ff8000000000000

def infBits (s : Bool) : Bits := BitVec.ofNat 64 (signBit s + 2047 * 2 ^ 52)

def zeroBits (s : Bool) : Bits := BitVec.ofNat 64 (signBit s)

/-- `neg x`: flip the sign bit (IEEE `negate`, also on NaN). -/
def neg (x : Bits) : Bits := x ^^^ 0x8000000000000000

/-- Pack a rounded significand `mant < 2^53` with quantum exponent `q ≥ -1074`,
where `mant ≥ 2^52` (normal) or `q = -1074` (subnormal or zero). Biased exponents
`≥ 2047` overflow to infinity. -/
def pack (s : Bool) (mant : Nat) (q : Int) : Bits :=
  if mant < 2 ^ 52 then
    BitVec.ofNat 64 (signBit s + mant)
  else
    let B := q + 1075
    if 2047 ≤ B then infBits s
    else BitVec.ofNat 64 (signBit s + B.toNat * 2 ^ 52 + (mant - 2 ^ 52))

/-! ## Rounding -/

/-- `m / 2^k`, rounded to nearest, ties to even. -/
def shiftRightRNE (m k : Nat) : Nat :=
  if k = 0 then m
  else
    let q := m / 2 ^ k
    let r := m % 2 ^ k
    let h := 2 ^ (k - 1)
    if h < r ∨ (r = h ∧ q % 2 = 1) then q + 1 else q

/-- The quantum exponent (exponent of the ulp) of the binary64 result for a nonzero
exact value whose leading bit has weight `2^E`: `E - 52`, but never below `-1074`. -/
def quantum (E : Int) : Int := max (E - 52) (-1074)

/-- Round the exact number `(-1)^s · m · 2^e` to binary64, nearest, ties to even. -/
def roundExact (s : Bool) (m : Nat) (e : Int) : Bits :=
  if m = 0 then zeroBits s
  else
    let q := quantum ((Nat.log2 m : Int) + e)
    let mant := if q ≤ e then m * 2 ^ (e - q).toNat else shiftRightRNE m (q - e).toNat
    -- `mant ≤ 2^53`; `2^53` is a carry into the next binade.
    if mant = 2 ^ 53 then pack s (2 ^ 52) (q + 1) else pack s mant q

/-- Round `x` with `m · 2^e ≤ |x| < (m + 1) · 2^e` (equality iff `¬sticky`) and sign
`s`, nearest, ties to even. Exact when `sticky = false`, or when the result's ulp is
at least `2^(e+1)` (see the module doc). -/
def roundNearestEven (s : Bool) (m : Nat) (e : Int) (sticky : Bool) : Bits :=
  roundExact s (2 * m + if sticky then 1 else 0) (e - 1)

/-! ## Arithmetic -/

/-- `(-1)^s · n` as an integer. -/
def signed (s : Bool) (n : Nat) : Int := if s then -(n : Int) else n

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

/-- Extra quotient bits in `div`: with `ma ≥ 1` and `mb < 2^53` the integer quotient
is `≥ 2^57`, so the sticky bit is exact (`roundNearestEven`). -/
def divExtra : Nat := 110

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
  | .finite s ma ea, .finite t mb eb =>
    let n := ma * 2 ^ divExtra
    roundNearestEven (s ^^ t) (n / mb) (ea - eb - divExtra) (n % mb ≠ 0)

/-! ## Conversions -/

/-- `u64 → f64`, round to nearest even (`__floatundidf`). -/
def ofNat64 (u : BitVec 64) : Bits := roundExact false u.toNat 0

/-- `f64 → u64`, Rust's saturating `as u64` (`__fixunsdfdi`): truncate toward zero;
NaN and negative values (and `-∞`) give 0; values `≥ 2^64` and `+∞` give `u64::MAX`. -/
def toNat64Sat (a : Bits) : BitVec 64 :=
  match decode a with
  | .nan => 0
  | .zero _ => 0
  | .inf s => if s then 0 else BitVec.allOnes 64
  | .finite s m e =>
    if s then 0
    else
      let v := if 0 ≤ e then m * 2 ^ e.toNat else m / 2 ^ (-e).toNat
      if 2 ^ 64 ≤ v then BitVec.allOnes 64 else BitVec.ofNat 64 v

/-! ## Comparisons -/

/-- An exact integer image of the non-NaN values, monotone in their real value:
finite values scaled by `2^1074` (so exact integers), `±0 ↦ 0`, and `±∞` beyond every
finite value (`|finite| · 2^1074 < 2^2098`). `none` on NaN. -/
def scaled : Value → Option Int
  | .nan => none
  | .inf s => some (signed s (2 ^ 2100))
  | .zero _ => some 0
  | .finite s m e => some (signed s (m * 2 ^ (e + 1074).toNat))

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
`expected` (the builtins need not produce `nanBits`). -/
def AgreesNaN (expected r : Bits) : Prop :=
  if isNaN expected then isNaN r = true else r = expected

instance (expected r : Bits) : Decidable (AgreesNaN expected r) := by
  unfold AgreesNaN; infer_instance

end Ieee754.Binary64
