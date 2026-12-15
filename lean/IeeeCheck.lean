import Ieee754.Gen
import Ieee754.Binary64.IntConv
import Ieee754.Binary64.RoundToInt
import Ieee754.Binary64.RoundToIntGen
import Ieee754.Binary64.MinMax
import Ieee754.Binary64.Powi
import Ieee754.Gen32
import Ieee754.Gen32Int
import Ieee754.Binary32.IntConv
import Ieee754.Binary64.Int128Conv
import Ieee754.Binary32.Int128Conv
import Ieee754.Binary64.FromInt128
import Ieee754.Binary32.FromInt128
import Ieee754.GenInt128
import Ieee754.Binary32.MinMax
import Ieee754.Binary32.RoundToInt
import Ieee754.Binary32.RoundToIntGen
import Ieee754.Binary64.Fmod
import Ieee754.Binary32.Fmod
import Ieee754.Binary64.Sqrt
import Ieee754.Binary32.Sqrt
import Ieee754.Binary32.Fdim
import Ieee754.Binary64.Fma
import Ieee754.Binary32.Fma
import Ieee754.FmaGen

import Ieee754.Binary64.Cbrt
import Ieee754.Binary32.Cbrt
import Ieee754.Binary32.Powi
/-!
# `lake exe ieee-check`: the binary64 model against the host's `Float`

Runs every operation of `Ieee754.Binary64` on random bit patterns and compares it with
the host's IEEE-754 double (`Float`, the C `double` operations):

* `add`, `sub`, `mul`, `div`, `ofNat64`: bit-exact, except that a NaN result only
  needs a NaN on the other side (`AgreesNaN`, the builtin contract);
* `toNat64Sat`: equal to `Float.toUInt64`, which saturates like Rust's `as u64`
  (NaN and negatives to 0, `≥ 2^64` to `u64::MAX`);
* `ofInt64`, `toInt64Sat` (`Ieee754/Binary64/IntConv.lean`): equal to `Int64.toFloat` and
  `Float.toInt64` (which saturates like Rust's `as i64`, NaN to 0);
* `floor`, `ceil`, `trunc`, `round`, `roundEven` (`Binary64/RoundToInt.lean`): bit-exact
  against the host's libm `floor`, `ceil`, `trunc`, `round` and `rint` (default rounding
  mode: ties to even), any NaN for a NaN (`AgreesNaN`);
* `ge`, `gt` (and `le`, `lt`, `eq`): equal to the host's `≥`, `>`, `≤`, `<`, `==`;
  `unord`: either is NaN on the host.
* `minimumNumber`, `maximumNumber`, `minimum`, `maximum`, `fdim`
  (`Ieee754/Binary64/MinMax.lean`): against the host's comparisons, written as IEEE
  754-2019 and C23 state them (`hostMin` and its twins: the operand the host's `<`
  picks, the negative one of two equal (zero) operands for a minimum), and `fdim` from
  the host's `>` and `-`; a NaN result only needs a NaN on the other side.
* `fmod` (`Ieee754/Binary64/Fmod.lean`): bit-exact against the host's libm `fmod`, any NaN
  for a NaN; the operands are `Gen.pair`'s, ordered one time in two so that `|x| ≥ |y|`
  (the reduction).
* `sqrt` (`Ieee754/Binary64/Sqrt.lean`): bit-exact against the host's `sqrt`, any NaN
  for a NaN; on `roundArg` draws and on `sqrtArg` draws (squares of random significands,
  and of midpoints between them, nudged by an ulp, in random binades).
* `powi` (`Ieee754/Binary64/Powi.lean`): against compiler-rt's square and multiply run
  with the host's `*` and `/` (`hostPowi`), up to NaN payloads; bases near 1 (long
  chains that stay finite) and from `f64`, exponents small or any `i32`.

The same for the binary32 model (`Ieee754.Binary32`) against the host's `Float32`:
`add32`, `sub32`, `mul32`, `div32` (bit-exact up to NaN payloads), the comparisons, and
the conversions `toBinary64` (f32 → f64, `Float32.toFloat`) and `ofBinary64` (f64 → f32,
`Float.toFloat32`), the integer conversions of `Ieee754.Binary32.IntConv` (bit-exact
against `UInt64.toFloat32` …, `Float32.toUInt64`, `Float32.toInt64`), the
round-to-integer functions of `Ieee754/Binary32/RoundToInt.lean` (bit-exact against the
host's libm `floorf`, `ceilf`, `truncf`, `roundf` and `rintf`, any NaN for a NaN),
`fmod` (`Ieee754/Binary32/Fmod.lean`) against libm's `fmodf`, and `sqrt32`
(`Ieee754/Binary32/Sqrt.lean`) against the host's `sqrtf` on every pattern of a random
sample and on squares of random significands and midpoints, nudged; and `fdim32`
(`Ieee754/Binary32/Fdim.lean`) from the host's `>` and `-`, and `powi`
(`Ieee754/Binary32/Powi.lean`) against compiler-rt's square and multiply run with the
host's `Float32` `*` and `/` (`hostPowi32`), up to NaN payloads.
`minimumNumber32`, `maximumNumber32`, `minimum32`, `maximum32`
(`Ieee754/Binary32/MinMax.lean`): against the host's `Float32` comparisons, as for
binary64 (`hostMinMax32`).

The conversions to the 128-bit integers (`Ieee754/Binary64/Int128Conv.lean`,
`Ieee754/Binary32/Int128Conv.lean`; the host has no 128-bit conversion): `toNat128Sat`,
`toInt128Sat` and their binary32 twins against `hostU128`/`hostI128`, which saturate
by the host's comparisons and split the host's `Float.floor` into two 64-bit halves
(`Float.toUInt64` of `⌊t / 2^64⌋` and of the exact remainder); a binary32 input goes
through `Float32.toFloat`, which is exact.
The 128-bit conversions (`Ieee754/Binary64/FromInt128.lean`, `Binary32/FromInt128.lean`):
the host has no 128-bit conversion, so `hostOfNat128` rounds the value to odd in a 64-bit
window (its top 64 bits, the lowest one set if any bit below the window is: correct
before a second rounding to 53 or 24 bits, which need at most 62) and lets the host's
`UInt64.toFloat`/`toFloat32` round that and `scaleB` scale it back (exact, or the
overflow to infinity that the exact value would give too); `ofInt128` negates the
host's result for a negative input.

The cube roots `cbrt` (`Ieee754/Binary64/Cbrt.lean`) and `cbrt32`
(`Ieee754/Binary32/Cbrt.lean`) are correctly rounded, which the host's libm need not be,
so they are checked against the definition instead, exactly (`cbrtExact`): a finite
nonzero result has the operand's sign and its rounding interval, from the midpoint below
to the midpoint above, holds the operand's magnitude, cubed in `Nat`; `±0` and `±∞` come
back unchanged and a NaN gives a NaN. Draws: the usual ones, and cubes of random
significands and of midpoints between them, nudged by an ulp, in random binades. The
check counts (and prints, without failing) the draws where the host's `cbrt`/`cbrtf`
differs from the model.

The fused multiply-adds `fma` and `fma32` (`Ieee754/Binary64/Fma.lean`,
`Ieee754/Binary32/Fma.lean`): bit-exact against the host's libm `fma` and `fmaf` (any NaN
for a NaN), on triples aimed at cancellations and rounding midpoints
(`Ieee754/FmaGen.lean`).

Our builtins match the host bit for bit (`program-test`), so the host is the oracle.
Operands are biased toward specials, subnormals, binade edges, sparse significands
(exact results and rounding ties), cancellation and subnormal/overflowing results.

Usage: `ieee-check [N] [SEED]`, `N` draws per operation (default `10^6`). Exits 1 on
any mismatch, printing the first few.
-/

open Ieee754.Binary64 Ieee754.Gen

namespace IeeeCheck

/-! ## Host side -/

def toHost (x : Bits) : Float := Float.ofBits x.toNat.toUInt64

def ofHost (f : Float) : Bits := BitVec.ofNat 64 f.toBits.toNat

/-! ## The check -/

structure Tally where
  name : String
  runs : Nat := 0
  bad : Nat := 0
  shown : Array String := #[]

def Tally.record (t : Tally) (ok : Bool) (msg : Unit → String) : Tally :=
  if ok then { t with runs := t.runs + 1 }
  else
    { t with runs := t.runs + 1, bad := t.bad + 1,
             shown := if t.shown.size < 10 then t.shown.push (msg ()) else t.shown }

def binOp (name : String) (model : Bits → Bits → Bits) (host : Float → Float → Float)
    (n : Nat) : Gen Tally := do
  let mut t : Tally := { name }
  for _ in [0:n] do
    let (a, b) ← pair
    let m := model a b
    let h := ofHost (host (toHost a) (toHost b))
    t := t.record (decide (AgreesNaN m h)) fun _ =>
      s!"{name} {hex a} {hex b}: model {hex m}, host {hex h}"
  return t

/-- libm's `trunc` and `rint` (Lean's `Float` has `floor`, `ceil` and `round` only). -/
@[extern "trunc"] opaque hostTrunc : Float → Float
@[extern "rint"] opaque hostRint : Float → Float

def unOp (name : String) (model : Bits → Bits) (host : Float → Float) (n : Nat) :
    Gen Tally := do
  let mut t : Tally := { name }
  for _ in [0:n] do
    let a ← roundArg
    let m := model a
    let h := ofHost (host (toHost a))
    t := t.record (decide (AgreesNaN m h)) fun _ =>
      s!"{name} {hex a}: model {hex m}, host {hex h}"
  return t

def cmpOp (name : String) (model : Bits → Bits → Bool) (host : Float → Float → Bool)
    (n : Nat) : Gen Tally := do
  let mut t : Tally := { name }
  for _ in [0:n] do
    let (a, b) ← pair
    let m := model a b
    let h := host (toHost a) (toHost b)
    t := t.record (m == h) fun _ => s!"{name} {hex a} {hex b}: model {m}, host {h}"
  return t

def ofNatOp (n : Nat) : Gen Tally := do
  let mut t : Tally := { name := "ofNat64" }
  for _ in [0:n] do
    let u ← u64Arg
    let m := ofNat64 u
    let h := ofHost u.toNat.toUInt64.toFloat
    t := t.record (m == h) fun _ => s!"ofNat64 {hex u}: model {hex m}, host {hex h}"
  return t

def toNatOp (n : Nat) : Gen Tally := do
  let mut t : Tally := { name := "toNat64Sat" }
  for _ in [0:n] do
    let a ← fixArg
    let m := toNat64Sat a
    let h := BitVec.ofNat 64 (toHost a).toUInt64.toNat
    t := t.record (m == h) fun _ => s!"toNat64Sat {hex a}: model {hex m}, host {hex h}"
  return t

def ofIntOp (n : Nat) : Gen Tally := do
  let mut t : Tally := { name := "ofInt64" }
  for _ in [0:n] do
    let u ← u64Arg
    let u := if ← bool then -u else u
    let m := ofInt64 u
    let h := ofHost u.toNat.toUInt64.toInt64.toFloat
    t := t.record (m == h) fun _ => s!"ofInt64 {hex u}: model {hex m}, host {hex h}"
  return t

def toIntOp (n : Nat) : Gen Tally := do
  let mut t : Tally := { name := "toInt64Sat" }
  for _ in [0:n] do
    let a ← fixArg
    let m := toInt64Sat a
    let h := BitVec.ofNat 64 (toHost a).toInt64.toUInt64.toNat
    t := t.record (m == h) fun _ => s!"toInt64Sat {hex a}: model {hex m}, host {hex h}"
  return t

/-! ## minimum, maximum, fdim from the host's comparisons -/

def hostNeg (x : Float) : Bool := x.toBits >>> 63 == 1

/-- The lesser (`lesser = true`) or greater of two non-NaN host floats, `-0 < +0`. -/
def hostPick (lesser : Bool) (a b : Float) : Float :=
  if a < b then (if lesser then a else b)
  else if b < a then (if lesser then b else a)
  else if hostNeg a == lesser then a else b

/-- `minimumNumber`/`maximumNumber` (`num = true`) or `minimum`/`maximum`. -/
def hostMinMax (num lesser : Bool) (a b : Float) : Float :=
  if a.isNaN && b.isNaN then a
  else if a.isNaN then (if num then b else a)
  else if b.isNaN then (if num then a else b)
  else hostPick lesser a b

def hostFdim (a b : Float) : Float :=
  if a.isNaN then a else if b.isNaN then b else if a > b then a - b else 0.0

/-! ## fmod against libm -/

@[extern "fmod"] opaque hostFmod : Float → Float → Float
@[extern "fmodf"] opaque hostFmodf : Float32 → Float32 → Float32

/-- `|x| ≥ |y|` (the bits without the sign) one time in two. -/
def fmodOrder (p : Bits × Bits) (swap : Bool) : Bits × Bits :=
  let (a, b) := p
  if swap && a.toNat % 2 ^ 63 < b.toNat % 2 ^ 63 then (b, a) else (a, b)

def fmodOp (n : Nat) : Gen Tally := do
  let mut t : Tally := { name := "fmod" }
  for _ in [0:n] do
    let (a, b) := fmodOrder (← pair) (← bool)
    let m := fmod a b
    let h := ofHost (hostFmod (toHost a) (toHost b))
    t := t.record (decide (AgreesNaN m h)) fun _ =>
      s!"fmod {hex a} {hex b}: model {hex m}, host {hex h}"
  return t

/-- A positive binary64 near a square root's rounding decision: the top 53 bits of the
square of a random significand `m` or of the midpoint `m + ½` (`m² + m + ¼`), nudged by
an ulp, in a random binade (subnormals included); a `roundArg` draw one time in two. -/
def sqrtArg : Gen Bits := do
  if ← bool then return ← roundArg
  let m := 2 ^ 52 + (← bits 52)
  let sq := if ← bool then m * m else m * m + m
  let top := sq / 2 ^ (Nat.log2 sq - 52) % 2 ^ 52
  let top := (top + 2 ^ 52 + (← below 3) - 1) % 2 ^ 52
  let e ← below 2047
  return BitVec.ofNat 64 (e * 2 ^ 52 + top)

def sqrtOp (n : Nat) : Gen Tally := do
  let mut t : Tally := { name := "sqrt" }
  for _ in [0:n] do
    let a ← sqrtArg
    let m := sqrt a
    let h := ofHost (toHost a).sqrt
    t := t.record (decide (AgreesNaN m h)) fun _ =>
      s!"sqrt {hex a}: model {hex m}, host {hex h}"
  return t

/-! ## Cube roots, against the definition of correct rounding -/

/-- `a · 2^i` against `b · 2^j`, exactly. -/
def cmpScaled (a : Nat) (i : Int) (b : Nat) (j : Int) : Ordering :=
  if j ≤ i then compare (a * 2 ^ (i - j).toNat) b else compare a (b * 2 ^ (j - i).toNat)

/-- The result `r` of a cube root of `a`, for a format with `p`-bit significands: the
specials unchanged, NaN for NaN, and otherwise a finite nonzero result of `a`'s sign
whose rounding interval holds `|a|`: `L³ < |a| < U³` for the midpoints `L`, `U` around
`|r|` (a cube root is never a midpoint). -/
def cbrtExact (p : Nat) (a r : Ieee754.Binary64.Value) : Bool :=
  match a, r with
  | .nan, .nan => true
  | .inf s, .inf t => s == t
  | .zero s, .zero t => s == t
  | .finite s m e, .finite t rm re =>
    -- `L = (2rm - 1)·2^(re-1)`, or a quarter ulp below a power of two
    let (lm, le) := if rm = 2 ^ (p - 1) then (4 * rm - 1, re - 2) else (2 * rm - 1, re - 1)
    let (um, ue) := (2 * rm + 1, re - 1)
    s == t && rm < 2 ^ p && 2 ^ (p - 1) ≤ rm &&
      cmpScaled (lm * lm * lm) (3 * le) m e == .lt && cmpScaled (um * um * um) (3 * ue) m e == .gt
  | _, _ => false

/-- A binary64 near a cube root's rounding decision: the top 53 bits of the cube of a
random significand `m` or of the midpoint `m + ½` (`(2m + 1)³ / 8`), nudged by an ulp, in
a random binade; an `f64` draw one time in two. -/
def cbrtArg : Gen Bits := do
  if ← bool then return ← f64
  let m := 2 ^ 52 + (← bits 52)
  let c := if ← bool then m * m * m else (2 * m + 1) * (2 * m + 1) * (2 * m + 1)
  let top := c / 2 ^ (Nat.log2 c - 52) % 2 ^ 52
  let top := (top + 2 ^ 52 + (← below 3) - 1) % 2 ^ 52
  let e ← below 2047
  return BitVec.ofNat 64 ((if ← bool then 2 ^ 63 else 0) + e * 2 ^ 52 + top)

@[extern "cbrt"] opaque hostCbrt : Float → Float
@[extern "cbrtf"] opaque hostCbrtf : Float32 → Float32

def cbrtOp (n : Nat) : Gen Tally := do
  let mut t : Tally := { name := "cbrt" }
  let mut host := 0
  for _ in [0:n] do
    let a ← cbrtArg
    let m := cbrt a
    t := t.record (cbrtExact 53 (decode a) (decode m)) fun _ => s!"cbrt {hex a}: model {hex m}"
    let h := ofHost (hostCbrt (toHost a))
    if !decide (AgreesNaN m h) then host := host + 1
  return { t with name := s!"cbrt (host libm differs on {host})" }

/-- libm's fused multiply-adds. -/
@[extern "fma"] opaque hostFma : Float → Float → Float → Float
@[extern "fmaf"] opaque hostFmaf : Float32 → Float32 → Float32 → Float32

def fmaOp (n : Nat) : Gen Tally := do
  let mut t : Tally := { name := "fma" }
  for _ in [0:n] do
    let (a, b, c) ← Ieee754.FmaGen.triple
    let m := fma a b c
    let h := ofHost (hostFma (toHost a) (toHost b) (toHost c))
    t := t.record (decide (AgreesNaN m h)) fun _ =>
      s!"fma {hex a} {hex b} {hex c}: model {hex m}, host {hex h}"
  return t

/-- compiler-rt's `__powidf2` with the host's correctly rounded `*` and `/`. -/
def hostPowi (a : Float) (b : Int) : Float := Id.run do
  let mut a := a
  let mut n := b.natAbs
  let mut r : Float := 1.0
  for _ in [0:32] do
    if n % 2 = 1 then r := r * a
    n := n / 2
    if n = 0 then break
    a := a * a
  return if b < 0 then 1.0 / r else r

def powiOp (n : Nat) : Gen Tally := do
  let mut t : Tally := { name := "powi" }
  for _ in [0:n] do
    let a ← match ← below 2 with
      | 0 => f64
      | _ => do
        let d ← bits (← below 53)
        let up ← bool
        let neg ← bool
        let m := if up then 0x3ff0000000000000 + d else 0x3ff0000000000000 - d
        pure (BitVec.ofNat 64 (if neg then m + 2 ^ 63 else m))
    let b : BitVec 32 ← match ← below 3 with
      | 0 => pure (BitVec.ofNat 32 (← below 64))
      | 1 => pure (-BitVec.ofNat 32 (← below 64))
      | _ => pure (BitVec.ofNat 32 (← bits 32))
    let m := powi a b
    let h := ofHost (hostPowi (toHost a) b.toInt)
    t := t.record (decide (AgreesNaN m h)) fun _ =>
      s!"powi {hex a} {b.toInt}: model {hex m}, host {hex h}"
  return t

def checks (n : Nat) : List (Gen Tally) :=
  [binOp "add" add (· + ·) n, binOp "sub" sub (· - ·) n, binOp "mul" mul (· * ·) n,
   binOp "div" div (· / ·) n, ofNatOp n, toNatOp n,
   cmpOp "ge" ge (fun x y => decide (x ≥ y)) n, cmpOp "gt" gt (fun x y => decide (x > y)) n,
   cmpOp "le" le (fun x y => decide (x ≤ y)) n, cmpOp "lt" lt (fun x y => decide (x < y)) n,
   cmpOp "eq" eq (fun x y => x == y) n, cmpOp "unord" unord (fun x y => x.isNaN || y.isNaN) n,
   ofIntOp n, toIntOp n,
   unOp "floor" floor Float.floor n, unOp "ceil" ceil Float.ceil n,
   unOp "trunc" trunc hostTrunc n, unOp "round" round Float.round n,
   unOp "roundEven" roundEven hostRint n,
   binOp "minimumNumber" minimumNumber (hostMinMax true true) n,
   binOp "maximumNumber" maximumNumber (hostMinMax true false) n,
   binOp "minimum" minimum (hostMinMax false true) n,
   binOp "maximum" maximum (hostMinMax false false) n, binOp "fdim" fdim hostFdim n,
   fmodOp n,
   sqrtOp n,
   cbrtOp n,
   fmaOp n,
   powiOp (n / 64)]

/-! ## binary32 -/

def toHost32 (x : Ieee754.Binary32.Bits) : Float32 := Float32.ofBits x.toNat.toUInt32

def ofHost32 (f : Float32) : Ieee754.Binary32.Bits := BitVec.ofNat 32 f.toBits.toNat

def binOp32 (name : String) (model : Ieee754.Binary32.Bits → Ieee754.Binary32.Bits → Ieee754.Binary32.Bits)
    (host : Float32 → Float32 → Float32) (n : Nat) : Gen Tally := do
  let mut t : Tally := { name }
  for _ in [0:n] do
    let (a, b) ← Ieee754.Gen32.pair
    let m := model a b
    let h := ofHost32 (host (toHost32 a) (toHost32 b))
    t := t.record (decide (Ieee754.Binary32.AgreesNaN m h)) fun _ =>
      s!"{name} {Ieee754.Gen32.hex32 a} {Ieee754.Gen32.hex32 b}: model {Ieee754.Gen32.hex32 m}, host {Ieee754.Gen32.hex32 h}"
  return t

def cmpOp32 (name : String) (model : Ieee754.Binary32.Bits → Ieee754.Binary32.Bits → Bool)
    (host : Float32 → Float32 → Bool) (n : Nat) : Gen Tally := do
  let mut t : Tally := { name }
  for _ in [0:n] do
    let (a, b) ← Ieee754.Gen32.pair
    let m := model a b
    let h := host (toHost32 a) (toHost32 b)
    t := t.record (m == h) fun _ =>
      s!"{name} {Ieee754.Gen32.hex32 a} {Ieee754.Gen32.hex32 b}: model {m}, host {h}"
  return t

def extendOp (n : Nat) : Gen Tally := do
  let mut t : Tally := { name := "toBinary64" }
  for _ in [0:n] do
    let a ← Ieee754.Gen32.f32
    let m := Ieee754.Binary32.toBinary64 a
    let h := ofHost (toHost32 a).toFloat
    t := t.record (decide (AgreesNaN m h)) fun _ =>
      s!"toBinary64 {Ieee754.Gen32.hex32 a}: model {hex m}, host {hex h}"
  return t

def truncOp (n : Nat) : Gen Tally := do
  let mut t : Tally := { name := "ofBinary64" }
  for _ in [0:n] do
    let a ← Ieee754.Gen32.f64ForF32
    let m := Ieee754.Binary32.ofBinary64 a
    let h := ofHost32 (toHost a).toFloat32
    t := t.record (decide (Ieee754.Binary32.AgreesNaN m h)) fun _ =>
      s!"ofBinary64 {hex a}: model {Ieee754.Gen32.hex32 m}, host {Ieee754.Gen32.hex32 h}"
  return t

/-- The binary32 integer conversions (`Ieee754.Binary32.IntConv`): the host's
`UInt64.toFloat32` …, `Float32.toUInt64`/`toInt64` (saturating, NaN to 0, as Rust's `as`). -/
def intOp32 {α : Type} (name : String) (gen : Gen α) (show_ : α → String)
    (model : α → Nat) (host : α → Nat) (n : Nat) : Gen Tally := do
  let mut t : Tally := { name }
  for _ in [0:n] do
    let a ← gen
    let (m, h) := (model a, host a)
    t := t.record (m == h) fun _ => s!"{name} {show_ a}: model {m}, host {h}"
  return t

def checks32Int (n : Nat) : List (Gen Tally) :=
  let h32 := Ieee754.Gen32.hex32
  [intOp32 "ofNat64_32" Ieee754.Gen32Int.u64Arg hex
     (fun u => (Ieee754.Binary32.ofNat64 u).toNat) (fun u => u.toNat.toUInt64.toFloat32.toBits.toNat) n,
   intOp32 "ofInt64_32" Ieee754.Gen32Int.u64Arg hex
     (fun u => (Ieee754.Binary32.ofInt64 (if u.toNat % 2 = 0 then u else -u)).toNat)
     (fun u => (if u.toNat % 2 = 0 then u else -u).toNat.toUInt64.toInt64.toFloat32.toBits.toNat) n,
   intOp32 "ofNat32" Ieee754.Gen32Int.u32Arg h32
     (fun u => (Ieee754.Binary32.ofNat32 u).toNat) (fun u => u.toNat.toUInt32.toFloat32.toBits.toNat) n,
   intOp32 "ofInt32" Ieee754.Gen32Int.u32Arg h32
     (fun u => (Ieee754.Binary32.ofInt32 u).toNat) (fun u => u.toNat.toUInt32.toInt32.toFloat32.toBits.toNat) n,
   intOp32 "toNat64Sat32" Ieee754.Gen32Int.fixArg h32
     (fun a => (Ieee754.Binary32.toNat64Sat a).toNat) (fun a => (toHost32 a).toUInt64.toNat) n,
   intOp32 "toInt64Sat32" Ieee754.Gen32Int.fixArg h32
     (fun a => (Ieee754.Binary32.toInt64Sat a).toNat) (fun a => (toHost32 a).toInt64.toUInt64.toNat) n]

/-- libm's `truncf` and `rintf` (Lean's `Float32` has `floor`, `ceil` and `round` only). -/
@[extern "truncf"] opaque hostTruncf : Float32 → Float32
@[extern "rintf"] opaque hostRintf : Float32 → Float32

/-- A binary32 round-to-integer function against the host's, on `roundArg32` operands. -/
def unOp32 (name : String) (model : Ieee754.Binary32.Bits → Ieee754.Binary32.Bits)
    (host : Float32 → Float32) (n : Nat) : Gen Tally := do
  let mut t : Tally := { name }
  for _ in [0:n] do
    let a ← Ieee754.Gen32.roundArg32
    let m := model a
    let h := ofHost32 (host (toHost32 a))
    t := t.record (decide (Ieee754.Binary32.AgreesNaN m h)) fun _ =>
      s!"{name} {Ieee754.Gen32.hex32 a}: model {Ieee754.Gen32.hex32 m}, host {Ieee754.Gen32.hex32 h}"
  return t

def checks32Round (n : Nat) : List (Gen Tally) :=
  [unOp32 "floor32" Ieee754.Binary32.floor Float32.floor n,
   unOp32 "ceil32" Ieee754.Binary32.ceil Float32.ceil n,
   unOp32 "trunc32" Ieee754.Binary32.trunc hostTruncf n,
   unOp32 "round32" Ieee754.Binary32.round Float32.round n,
   unOp32 "roundEven32" Ieee754.Binary32.roundEven hostRintf n]

def fmodOp32 (n : Nat) : Gen Tally := do
  let mut t : Tally := { name := "fmod32" }
  for _ in [0:n] do
    let (a, b) ← Ieee754.Gen32.pair
    let (a, b) := if (← bool) && a.toNat % 2 ^ 31 < b.toNat % 2 ^ 31 then (b, a) else (a, b)
    let m := Ieee754.Binary32.fmod a b
    let h := ofHost32 (hostFmodf (toHost32 a) (toHost32 b))
    t := t.record (decide (Ieee754.Binary32.AgreesNaN m h)) fun _ =>
      s!"fmod32 {Ieee754.Gen32.hex32 a} {Ieee754.Gen32.hex32 b}: model {Ieee754.Gen32.hex32 m}, host {Ieee754.Gen32.hex32 h}"
  return t

/-- A binary32 for `sqrt32`: an `f32` draw, or the top 24 bits of the square of a random
significand or of a midpoint, nudged by an ulp, in a random binade. -/
def sqrt32Arg : Gen Ieee754.Binary32.Bits := do
  if ← bool then return ← Ieee754.Gen32.f32
  let m := 2 ^ 23 + (← bits 23)
  let sq := if ← bool then m * m else m * m + m
  let top := sq / 2 ^ (Nat.log2 sq - 23) % 2 ^ 23
  let top := (top + 2 ^ 23 + (← below 3) - 1) % 2 ^ 23
  let e ← below 255
  return BitVec.ofNat 32 (e * 2 ^ 23 + top)

def sqrt32Op (n : Nat) : Gen Tally := do
  let mut t : Tally := { name := "sqrt32" }
  for _ in [0:n] do
    let a ← sqrt32Arg
    let m := Ieee754.Binary32.sqrt a
    let h := ofHost32 (toHost32 a).sqrt
    t := t.record (decide (Ieee754.Binary32.AgreesNaN m h)) fun _ =>
      s!"sqrt32 {Ieee754.Gen32.hex32 a}: model {Ieee754.Gen32.hex32 m}, host {Ieee754.Gen32.hex32 h}"
  return t
def hostFdim32 (a b : Float32) : Float32 :=
  if a.isNaN then a else if b.isNaN then b else if a > b then a - b else 0.0

/-- A binary32 for `cbrt32`: an `f32` draw, or the top 24 bits of the cube of a random
significand or of a midpoint, nudged by an ulp, in a random binade. -/
def cbrt32Arg : Gen Ieee754.Binary32.Bits := do
  if ← bool then return ← Ieee754.Gen32.f32
  let m := 2 ^ 23 + (← bits 23)
  let c := if ← bool then m * m * m else (2 * m + 1) * (2 * m + 1) * (2 * m + 1)
  let top := c / 2 ^ (Nat.log2 c - 23) % 2 ^ 23
  let top := (top + 2 ^ 23 + (← below 3) - 1) % 2 ^ 23
  let e ← below 255
  return BitVec.ofNat 32 ((if ← bool then 2 ^ 31 else 0) + e * 2 ^ 23 + top)

def cbrt32Op (n : Nat) : Gen Tally := do
  let mut t : Tally := { name := "cbrt32" }
  let mut host := 0
  for _ in [0:n] do
    let a ← cbrt32Arg
    let m := Ieee754.Binary32.cbrt a
    t := t.record (cbrtExact 24 (Ieee754.Binary32.decode a) (Ieee754.Binary32.decode m)) fun _ =>
      s!"cbrt32 {Ieee754.Gen32.hex32 a}: model {Ieee754.Gen32.hex32 m}"
    let h := ofHost32 (hostCbrtf (toHost32 a))
    if !decide (Ieee754.Binary32.AgreesNaN m h) then host := host + 1
  return { t with name := s!"cbrt32 (host libm differs on {host})" }

/-- compiler-rt's `__powisf2` with the host's correctly rounded binary32 `*` and `/`. -/
def hostPowi32 (a : Float32) (b : Int) : Float32 := Id.run do
  let mut a := a
  let mut n := b.natAbs
  let mut r : Float32 := 1.0
  for _ in [0:32] do
    if n % 2 = 1 then r := r * a
    n := n / 2
    if n = 0 then break
    a := a * a
  return if b < 0 then 1.0 / r else r

/-- `powi` (`Ieee754/Binary32/Powi.lean`) against `hostPowi32`, up to NaN payloads: bases
from `f32` or near 1 (long chains that stay finite), exponents small or any `i32`. -/
def powi32Op (n : Nat) : Gen Tally := do
  let mut t : Tally := { name := "powi32" }
  for _ in [0:n] do
    let a ← match ← below 2 with
      | 0 => Ieee754.Gen32.f32
      | _ => do
        let d ← bits (← below 24)
        let m := if ← bool then 0x3f800000 + d else 0x3f800000 - d
        pure (BitVec.ofNat 32 (if ← bool then m + 2 ^ 31 else m))
    let b : BitVec 32 ← match ← below 3 with
      | 0 => pure (BitVec.ofNat 32 (← below 64))
      | 1 => pure (-BitVec.ofNat 32 (← below 64))
      | _ => pure (BitVec.ofNat 32 (← bits 32))
    let m := Ieee754.Binary32.powi a b
    let h := ofHost32 (hostPowi32 (toHost32 a) b.toInt)
    t := t.record (decide (Ieee754.Binary32.AgreesNaN m h)) fun _ =>
      s!"powi32 {Ieee754.Gen32.hex32 a} {b.toInt}: model {Ieee754.Gen32.hex32 m}, host {Ieee754.Gen32.hex32 h}"
  return t

def fma32Op (n : Nat) : Gen Tally := do
  let mut t : Tally := { name := "fma32" }
  for _ in [0:n] do
    let (a, b, c) ← Ieee754.FmaGen.triple32
    let m := Ieee754.Binary32.fma a b c
    let h := ofHost32 (hostFmaf (toHost32 a) (toHost32 b) (toHost32 c))
    t := t.record (decide (Ieee754.Binary32.AgreesNaN m h)) fun _ =>
      s!"fma32 {Ieee754.Gen32.hex32 a} {Ieee754.Gen32.hex32 b} {Ieee754.Gen32.hex32 c}: model {Ieee754.Gen32.hex32 m}, host {Ieee754.Gen32.hex32 h}"
  return t

def checks32 (n : Nat) : List (Gen Tally) :=
  [binOp32 "add32" Ieee754.Binary32.add (· + ·) n, binOp32 "sub32" Ieee754.Binary32.sub (· - ·) n,
   binOp32 "mul32" Ieee754.Binary32.mul (· * ·) n, binOp32 "div32" Ieee754.Binary32.div (· / ·) n,
   extendOp n, truncOp n,
   cmpOp32 "ge32" Ieee754.Binary32.ge (fun x y => decide (x ≥ y)) n,
   cmpOp32 "gt32" Ieee754.Binary32.gt (fun x y => decide (x > y)) n,
   cmpOp32 "le32" Ieee754.Binary32.le (fun x y => decide (x ≤ y)) n,
   cmpOp32 "lt32" Ieee754.Binary32.lt (fun x y => decide (x < y)) n,
   cmpOp32 "eq32" Ieee754.Binary32.eq (fun x y => x == y) n,
   cmpOp32 "unord32" Ieee754.Binary32.unord (fun x y => x.isNaN || y.isNaN) n,
   fmodOp32 n,
   sqrt32Op n,
   binOp32 "fdim32" Ieee754.Binary32.fdim hostFdim32 n,
   cbrt32Op n,
   powi32Op (n / 64),
   fma32Op n]

/-! ## The conversions to the 128-bit integers -/

/-- `2^64` and `2^127`, `2^128` as host floats (exact). -/
def two64 : Float := 18446744073709551616.0
def two127 : Float := 170141183460469231731687303715884105728.0
def two128 : Float := 340282366920938463463374607431768211456.0

/-- The host's `x as u128` for a non-NaN `0 ≤ x < 2^128`, from `Float.floor` and
`Float.toUInt64` of the two halves (each step exact: `x` has at most 53 significant
bits). -/
def hostU128Abs (x : Float) : Nat :=
  let t := x.floor
  let hi := (t / two64).floor
  let lo := t - hi * two64
  hi.toUInt64.toNat * 2 ^ 64 + lo.toUInt64.toNat

/-- The host's saturating `x as u128`. -/
def hostU128 (x : Float) : Nat :=
  if x.isNaN || x ≤ 0 then 0 else if two128 ≤ x then 2 ^ 128 - 1 else hostU128Abs x

/-- The host's saturating `x as i128`, as its two's complement. -/
def hostI128 (x : Float) : Nat :=
  if x.isNaN then 0
  else if two127 ≤ x.abs then (if x < 0 then 2 ^ 127 else 2 ^ 127 - 1)
  else
    let u := hostU128Abs x.abs
    if x < 0 then (2 ^ 128 - u) % 2 ^ 128 else u

def checksInt128 (n : Nat) : List (Gen Tally) :=
  [intOp32 "toNat128Sat" Ieee754.GenInt128.fixArg hex
     (fun a => (toNat128Sat a).toNat) (fun a => hostU128 (toHost a)) n,
   intOp32 "toInt128Sat" Ieee754.GenInt128.fixArg hex
     (fun a => (toInt128Sat a).toNat) (fun a => hostI128 (toHost a)) n,
   intOp32 "toNat128Sat32" Ieee754.GenInt128.fixArg32 Ieee754.Gen32.hex32
     (fun a => (Ieee754.Binary32.toNat128Sat a).toNat) (fun a => hostU128 (toHost32 a).toFloat) n,
   intOp32 "toInt128Sat32" Ieee754.GenInt128.fixArg32 Ieee754.Gen32.hex32
     (fun a => (Ieee754.Binary32.toInt128Sat a).toNat) (fun a => hostI128 (toHost32 a).toFloat) n]

/-! ## The 128-bit conversions -/

/-- `v < 2^128` as a 64-bit window rounded to odd, and the window's scale `2^k`. -/
def oddWindow (v : Nat) : UInt64 × Nat :=
  if v < 2 ^ 64 then (v.toUInt64, 0)
  else
    let k := Nat.log2 v - 63
    ((v / 2 ^ k ||| (if v % 2 ^ k = 0 then 0 else 1)).toUInt64, k)

def hostOfNat128 (v : Nat) : Float :=
  let (w, k) := oddWindow v
  w.toFloat.scaleB k

def hostOfNat128_32 (v : Nat) : Float32 :=
  let (w, k) := oddWindow v
  w.toFloat32.scaleB k

/-- `(|i|, i < 0)` of the two's complement `i`. -/
def absNeg (u : BitVec 128) : Nat × Bool :=
  (u.toInt.natAbs, decide (u.toInt < 0))

def checks128 (n : Nat) : List (Gen Tally) :=
  let h128 := fun (u : BitVec 128) => s!"0x{String.ofList (Nat.toDigits 16 u.toNat)}"
  [intOp32 "ofNat128" Ieee754.GenInt128.u128Arg h128
     (fun u => (ofNat128 u).toNat) (fun u => (hostOfNat128 u.toNat).toBits.toNat) n,
   intOp32 "ofInt128" Ieee754.GenInt128.u128Arg h128
     (fun u => (ofInt128 u).toNat)
     (fun u => let (m, s) := absNeg u
               let f := hostOfNat128 m
               (if s then -f else f).toBits.toNat) n,
   intOp32 "ofNat128_32" Ieee754.GenInt128.u128Arg h128
     (fun u => (Ieee754.Binary32.ofNat128 u).toNat)
     (fun u => (hostOfNat128_32 u.toNat).toBits.toNat) n,
   intOp32 "ofInt128_32" Ieee754.GenInt128.u128Arg h128
     (fun u => (Ieee754.Binary32.ofInt128 u).toNat)
     (fun u => let (m, s) := absNeg u
               let f := hostOfNat128_32 m
               (if s then -f else f).toBits.toNat) n]

/-! ## binary32 minimum and maximum from the host's comparisons -/

def hostNeg32 (x : Float32) : Bool := x.toBits >>> 31 == 1

/-- The lesser (`lesser = true`) or greater of two non-NaN host floats, `-0 < +0`. -/
def hostPick32 (lesser : Bool) (a b : Float32) : Float32 :=
  if a < b then (if lesser then a else b)
  else if b < a then (if lesser then b else a)
  else if hostNeg32 a == lesser then a else b

/-- `minimumNumber`/`maximumNumber` (`num = true`) or `minimum`/`maximum`. -/
def hostMinMax32 (num lesser : Bool) (a b : Float32) : Float32 :=
  if a.isNaN && b.isNaN then a
  else if a.isNaN then (if num then b else a)
  else if b.isNaN then (if num then a else b)
  else hostPick32 lesser a b

def checks32MinMax (n : Nat) : List (Gen Tally) :=
  [binOp32 "minimumNumber32" Ieee754.Binary32.minimumNumber (hostMinMax32 true true) n,
   binOp32 "maximumNumber32" Ieee754.Binary32.maximumNumber (hostMinMax32 true false) n,
   binOp32 "minimum32" Ieee754.Binary32.minimum (hostMinMax32 false true) n,
   binOp32 "maximum32" Ieee754.Binary32.maximum (hostMinMax32 false false) n]

end IeeeCheck

open IeeeCheck in
def main (args : List String) : IO UInt32 := do
  let n := (args[0]? >>= String.toNat?).getD 1000000
  let seed := (args[1]? >>= String.toNat?).getD 0x1eee754
  let mut g : Rng := ⟨seed.toUInt64⟩
  let mut bad := 0
  for c in checks n ++ checks32 n ++ checks32Int n ++ checksInt128 n ++ checks128 n ++
      checks32MinMax n ++ checks32Round n do
    let (t, g') := c.run g
    g := g'
    IO.println s!"{t.name}: {t.runs} draws, {t.bad} mismatches"
    for m in t.shown do IO.println s!"  {m}"
    bad := bad + t.bad
  if bad = 0 then
    IO.println "ieee-check: OK"
    return 0
  else
    IO.eprintln s!"ieee-check: {bad} mismatches"
    return 1
