/-!
# `__divdf3`: a transcription of the Rust source in `BitVec 64`

`divdf3Impl a b` is `src/float/divdf3.rs` (with `normalize_f64` from
`src/float/common.rs`), written over the bit patterns `a`, `b : BitVec 64`, in the shape
the shipped bytecode computes it. `Builtins/Float/Divdf3/Layer1.lean` proves that the
bytecode returns exactly `divdf3Impl (r1) (r2)` (`divdf3_impl`); relating `divdf3Impl`
to `Ieee754.Binary64.div` is a separate, pure math step.

Stages (Rust names in the doc comments):

* `specialCase a b`: the NaN / infinity / zero early returns, `none` when both operands
  are finite and nonzero;
* `normalizeF64 sig`: `normalize_f64`, the subnormal normalization, as the pair
  (`adjustment`, `significand`); `normExp x`/`normSig x` are `a_exponent`/`numerator`
  (for `x = a`) and `b_exponent`/`denominator` (for `x = b`) after it (implicit bit not
  yet set);
* `numer`, `denom`: the significands with the implicit bit, `numer` already shifted
  left by one when `numerator < denominator` (`numerShift`), and `expo` the biased
  result exponent (`exponent`, after that `-= 1`);
* the long division, on the shifted numerator `N` and the denominator `D`: `divisor32`
  (`d`), `q1`, `r1`, `q2`, `remainder0` (the `remainder` before the correction), and
  `quotient`, `remainder` after the one correction step;
* `roundPack sign e Q R`: from `let shift` to the end, with `roundedSig e Q R` the
  rounded `significand` (round half to even on `discarded`, `halfway` and the sticky
  `remainder != 0`) and `exponentBits e`.

## Where the transcription follows the bytecode rather than the Rust text

* `leading_zeros` is `clz64`, which is what the bytecode computes: smear the highest
  set bit down (`smear`), complement, and count the ones with a SWAR popcount
  (`popcount64`). `clz64 0 = 64` (the bytecode branches on `0` and loads `64`; the
  SWAR formula gives `64` there too). The one fact the math layer needs about it is
  `clz64 x = 63 - Nat.log2 x.toNat` for `x ≠ 0`.
* The `i32` exponents live in 64-bit registers as two's complement 64-bit values
  (`normExp`, `expo` are `BitVec 64`): `normalize_f64`'s
  `1 - (clz - 11)` is `12 - clz64 sig` in 64-bit arithmetic; the exponent sum is
  `(1022 or 1023) + (normExp a - normExp b)` (the `-= 1` folded into the constant, as the
  bytecode does). They are exact (no wrap) for every input, but the transcription does
  not need that.
* `normalize_f64`'s shift amount `clz - 11` is a `u32` `wrapping_sub`; the bytecode
  adds `0xfffffff5` and zero-extends the low 32 bits (`zext32`, `x <<< 32 >>> 32`).
* Every shift by a register amount is sBPF's: the amount is taken mod 64 (`shl`, `lshr`,
  `x <<< (s.toNat % 64)`). For the amounts that occur (below 64) this is the plain shift.
* `shift` (Rust: `2` or `2 + (1 - exponent) as u32`) is `rawShift e` = `2` or `3 - e`
  as a 64-bit value, used as `zext32 (rawShift e)` (the shift and the `shift >= 64`
  test) and `zext32 (rawShift e + u64::MAX)` (`halfway`'s `shift - 1`: the bytecode
  adds `-1` before the `u32` conversion).
* `(1 << shift) - 1` is `!(u64::MAX << shift)`, as the bytecode computes it.
* `if exponent >= 0x7ff` compares the low 32 bits sign-extended (`sext32 e`, i.e.
  `e <<< 32 >>>ₛ 32`) with `0x7fe`, and `exponent_bits` is `(e <<< 52) - 2^52`, i.e.
  `(e - 1) << 52`, selected by the same signed test `0 < sext32 e`.
* The quotient increment is `quotient = q2 + (q1 << 25) + carry`, with
  `carry = (remainder0 ≥ D ? 1 : 0)` (`remainderCarry`); `remainder ≠ 0` is tested by
  the bytecode as `remainder0 ≠ (remainder0 ≥ D ? D : 0)`, which is the same thing.
-/

namespace Builtins.Float.Divdf3

/-! ## Constants -/

/-- `SIGN_BIT`. -/
abbrev signBit : BitVec 64 := 0x8000000000000000#64
/-- `!SIGN_BIT`. -/
abbrev absMask : BitVec 64 := 0x7fffffffffffffff#64
/-- `INFINITY` (= `EXPONENT_MASK`). -/
abbrev infRep : BitVec 64 := 0x7ff0000000000000#64
/-- `QUIET_BIT`. -/
abbrev quietBit : BitVec 64 := 0x0008000000000000#64
/-- `QUIET_NAN`. -/
abbrev qnanRep : BitVec 64 := 0x7ff8000000000000#64
/-- `SIGNIFICAND_MASK`. -/
abbrev sigMask : BitVec 64 := 0x000fffffffffffff#64
/-- `IMPLICIT_BIT`. -/
abbrev implicitBit : BitVec 64 := 0x0010000000000000#64

/-! ## sBPF helpers -/

/-- The low 32 bits, zero-extended (`x << 32 >> 32`): a `u32` held in a register. -/
def zext32 (x : BitVec 64) : BitVec 64 := (x <<< 32) >>> 32

/-- The low 32 bits, sign-extended (`x << 32 s>> 32`): an `i32` held in a register. -/
def sext32 (x : BitVec 64) : BitVec 64 := (x <<< 32).sshiftRight 32

/-- sBPF `lsh64` by a register: the amount is taken mod 64. -/
def shl (x s : BitVec 64) : BitVec 64 := x <<< (s.toNat % 64)

/-- sBPF `rsh64` by a register: the amount is taken mod 64. -/
def lshr (x s : BitVec 64) : BitVec 64 := x >>> (s.toNat % 64)

/-! ## `leading_zeros` -/

/-- `x` with every bit below its highest set bit set (the bytecode's first half of
`leading_zeros`). -/
def smear (x : BitVec 64) : BitVec 64 :=
  let x := x ||| x >>> 1
  let x := x ||| x >>> 2
  let x := x ||| x >>> 4
  let x := x ||| x >>> 8
  let x := x ||| x >>> 16
  x ||| x >>> 32

/-- The number of set bits, by the SWAR steps of the bytecode. -/
def popcount64 (x : BitVec 64) : BitVec 64 :=
  let x := x - (x >>> 1 &&& 0x5555555555555555#64)
  let x := (x &&& 0x3333333333333333#64) + (x >>> 2 &&& 0x3333333333333333#64)
  let x := x + x >>> 4 &&& 0x0f0f0f0f0f0f0f0f#64
  (x * 0x0101010101010101#64) >>> 56

/-- `x.leading_zeros()` as the bytecode computes it (`64` for `x = 0`). -/
def clz64 (x : BitVec 64) : BitVec 64 := popcount64 (smear x ^^^ (-1#64))

/-! ## The stages -/

/-- `sign`. -/
def sign (a b : BitVec 64) : BitVec 64 := (b ^^^ a) &&& signBit

/-- The early returns of `__divdf3`, in the order of the source: `some r` returns `r`,
`none` continues with both operands finite and nonzero. -/
def specialCase (a b : BitVec 64) : Option (BitVec 64) :=
  if infRep < a &&& absMask then some (a ||| quietBit)                 -- a is NaN
  else if infRep < b &&& absMask then some (b ||| quietBit)            -- b is NaN
  else if a &&& absMask = infRep then
    some (if b &&& absMask = infRep then qnanRep else sign a b ||| infRep)  -- inf / x
  else if b &&& absMask = infRep then some (sign a b)                  -- x / inf
  else if a &&& absMask = 0#64 then
    some (if b &&& absMask = 0#64 then qnanRep else sign a b)             -- 0 / x
  else if b &&& absMask = 0#64 then some (sign a b ||| infRep)            -- x / 0
  else none

/-- `normalize_f64(significand)`: `(1 - shift, significand << shift)` with
`shift = clz(significand) - 11`, as `12 - clz64` and a `u32` shift (see the module
doc). -/
def normalizeF64 (sig : BitVec 64) : BitVec 64 × BitVec 64 :=
  (12#64 - clz64 sig, shl sig (zext32 (clz64 sig + 0xfffffff5#64)))

/-- The biased exponent field `(rep >> 52) & 0x7ff`. -/
def expField (x : BitVec 64) : BitVec 64 := x >>> 52 &&& 0x7ff#64

/-- `(a_exponent, numerator)` (resp. `b`) after normalizing a subnormal, before the
implicit bit is set. -/
def normalized (x : BitVec 64) : BitVec 64 × BitVec 64 :=
  if expField x = 0#64 then normalizeF64 (x &&& sigMask) else (expField x, x &&& sigMask)

/-- `a_exponent` (`b_exponent`) after normalization. -/
def normExp (x : BitVec 64) : BitVec 64 := (normalized x).1
/-- `numerator` (`denominator`) after normalization, no implicit bit yet. -/
def normSig (x : BitVec 64) : BitVec 64 := (normalized x).2

/-- `numerator |= IMPLICIT_BIT` / `denominator |= IMPLICIT_BIT`. -/
def withImplicit (sig : BitVec 64) : BitVec 64 := sig ||| implicitBit

/-- `numerator < denominator`: the numerator is shifted left once (`numerShift`), and
the exponent lowered by one. -/
def numerShift (a b : BitVec 64) : BitVec 64 :=
  if withImplicit (normSig a) < withImplicit (normSig b) then 1#64 else 0#64

/-- `N`, the numerator after `if numerator < denominator { numerator <<= 1 }`. -/
def numer (a b : BitVec 64) : BitVec 64 := shl (withImplicit (normSig a)) (numerShift a b)

/-- `D`, the denominator with its implicit bit. -/
def denom (b : BitVec 64) : BitVec 64 := withImplicit (normSig b)

/-- `exponent = a_exponent - b_exponent + 1023`, minus one when
`numerator < denominator` (64-bit two's complement). -/
def expo (a b : BitVec 64) : BitVec 64 :=
  (if withImplicit (normSig a) < withImplicit (normSig b) then 0x3fe#64 else 0x3ff#64) +
    (normExp a - normExp b)

/-! ### The long division (`N` the shifted numerator, `D` the denominator) -/

/-- `d = (denominator >> 21) + 1`. -/
def divisor32 (D : BitVec 64) : BitVec 64 := (D >>> 21) + 1#64

/-- `q1 = (numerator << 8) / d`. -/
def q1 (N D : BitVec 64) : BitVec 64 := (N <<< 8) / divisor32 D

/-- `r1 = (numerator << 29).wrapping_sub(q1.wrapping_mul(denominator))`. -/
def r1 (N D : BitVec 64) : BitVec 64 := (N <<< 29) - q1 N D * D

/-- `q2 = (r1 << 4) / d`. -/
def q2 (N D : BitVec 64) : BitVec 64 := (r1 N D <<< 4) / divisor32 D

/-- `remainder` before the correction:
`(r1 << 25).wrapping_sub(q2.wrapping_mul(denominator))`. -/
def remainder0 (N D : BitVec 64) : BitVec 64 := (r1 N D <<< 25) - q2 N D * D

/-- The correction `if remainder >= denominator { quotient += 1; ... }`, as `0` or `1`. -/
def remainderCarry (N D : BitVec 64) : BitVec 64 := if D ≤ remainder0 N D then 1#64 else 0#64

/-- `quotient` after the correction: `(q1 << 25) + q2 (+ 1)` (the bytecode adds
`q2 + (q1 << 25)`, then the carry). -/
def quotient (N D : BitVec 64) : BitVec 64 := q2 N D + (q1 N D <<< 25) + remainderCarry N D

/-- `remainder` after the correction. -/
def remainder (N D : BitVec 64) : BitVec 64 :=
  remainder0 N D - (if D ≤ remainder0 N D then D else 0#64)

/-! ### Rounding and packing -/

/-- `shift` before its `u32` conversion: `2` if `exponent > 0`, else `3 - exponent`
(64-bit). -/
def rawShift (e : BitVec 64) : BitVec 64 := if (0#64).slt e then 2#64 else 3#64 - e

/-- The rounded `significand` (implicit bit included), from `let mut significand` to
the round-half-to-even increment: `e` the exponent, `Q` the quotient, `R` the remainder.
Meaningful when `shift < 64` (`zext32 (rawShift e) ≤ 63`). -/
def roundedSig (e Q R : BitVec 64) : BitVec 64 :=
  let shift := zext32 (rawShift e)
  let significand := lshr Q shift
  -- `Q & ((1 << shift) - 1)`, as `Q & !(u64::MAX << shift)`
  let discarded := Q &&& (shl 0xffffffffffffffff#64 shift ^^^ 0xffffffffffffffff#64)
  -- `1 << (shift - 1)`; the bytecode adds `-1` (`u64::MAX`) to the 64-bit `rawShift e`
  let halfway := shl 1#64 (zext32 (rawShift e + 0xffffffffffffffff#64))
  if halfway < discarded ∨ (discarded = halfway ∧ (R ≠ 0#64 ∨ significand &&& 1#64 ≠ 0#64))
  then significand + 1#64 else significand

/-- `exponent_bits`: `(exponent - 1) << 52` if `exponent > 0`, else `0`. -/
def exponentBits (e : BitVec 64) : BitVec 64 :=
  if (0#64).slt (sext32 e) then (e <<< 52) + 0xfff0000000000000#64 else 0#64

/-- From `let shift = ...` to the end: `s` the sign, `e` the exponent, `Q` the quotient,
`R` the remainder. -/
def roundPack (s e Q R : BitVec 64) : BitVec 64 :=
  if 63#64 < zext32 (rawShift e) then s                          -- shift >= 64: zero
  else if (0x7fe#64).slt (sext32 e) then s ||| infRep            -- exponent >= 0x7ff
  else (roundedSig e Q R + exponentBits e) ||| s

/-- `__divdf3(a, b)` on the bit patterns. -/
def divdf3Impl (a b : BitVec 64) : BitVec 64 :=
  match specialCase a b with
  | some r => r
  | none =>
    roundPack (sign a b) (expo a b) (quotient (numer a b) (denom b))
      (remainder (numer a b) (denom b))

end Builtins.Float.Divdf3
