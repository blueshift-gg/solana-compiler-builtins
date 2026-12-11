import Builtins.Float.Sqrt.Newton

/-!
# `sqrt`: the transcription of the bytecode

`sqrtImpl` transcribes the bytecode of `sqrt` (`src/float/sqrt.rs`) in `BitVec 64`, stage
by stage, as the layer-1 proof (`Builtins/Float/Sqrt.lean`) reads it:

* `sqrtNorm`: a positive subnormal's significand `h` shifted up by an even count (the
  binary search `e + 9 .. e + 34`, `sqrtNormStep` per step) and `e1 = -count`;
* `sqrtTail h e1`: from the join `e + 39` on: `h <<= e1 & 1`, the seed and three Newton
  steps (`sqrtNewtonBV`, before the last halving), the Karatsuba step and the packing;
* the special operands (`±0`, `+∞` unchanged, NaN quieted, any other negative to the
  quiet NaN).
-/

namespace Builtins.Float

/-- The tail from `e + 56`: `h` the significand (in `[2^52, 2^54)`), `t = y2 + h / y2`
(`sqrtNewtonBV h`), `e1` the exponent: the last halving, the Karatsuba step, the rounding
and the packing. -/
def sqrtFin (h t e1 : BitVec 64) : BitVec 64 :=
  let den := t &&& 0xfffffffffffffffe#64
  let y := t >>> 1
  let num := (den + h - y * y) <<< 26
  let q1 := num / den
  let u := num - den * q1
  let q := q1 + 0xfffffffffc000000#64
  let r := (u <<< 26) - q * q
  let s := (y <<< 26) + q
  ((e1 <<< 51) &&& 0xfff0000000000000#64) + s + (if s.slt r then 1#64 else 0#64) +
    0x1ff0000000000000#64

/-- The tail from the join `e + 39`: `h0` the significand (shifted), `e1` the exponent
(biased minus one, or minus the subnormal's shift). -/
def sqrtTail (h0 e1 : BitVec 64) : BitVec 64 :=
  let h := h0 <<< (e1.toNat % 2 % 64)
  sqrtFin h (sqrtNewtonBV h) e1

/-- One step of the subnormal normalization: shift `h` up by `s` if it is at most
`T = 2^(54 - s) - 1`, and count the shift (negated) in `e`. -/
def sqrtNormStep (s : Nat) (T sneg : BitVec 64) (p : BitVec 64 × BitVec 64) : BitVec 64 × BitVec 64 :=
  if p.1 ≤ T then (p.1 <<< s, p.2 + sneg) else p

/-- The subnormal normalization (`e + 9 .. e + 34`): the significand `x` (`0 < x < 2^52`)
shifted up by an even count into `[2^52, 2^54)`, and minus that count. -/
def sqrtNorm (x : BitVec 64) : BitVec 64 × BitVec 64 :=
  sqrtNormStep 2 0xfffffffffffff#64 0xfffffffffffffffe#64 <|
  sqrtNormStep 4 0x3ffffffffffff#64 0xfffffffffffffffc#64 <|
  sqrtNormStep 8 0x3fffffffffff#64 0xfffffffffffffff8#64 <|
  sqrtNormStep 16 0x3fffffffff#64 0xfffffffffffffff0#64 <|
  sqrtNormStep 32 0x3fffff#64 0xffffffffffffffe0#64 (x, 0#64)

/-- The bytecode of `sqrt` on the bits `x`. -/
def sqrtImpl (x : BitVec 64) : BitVec 64 :=
  if x >>> 52 + 0xffffffffffffffff#64 < 0x7fe#64 then
    sqrtTail (x - ((x >>> 52 + 0xffffffffffffffff#64) <<< 52)) (x >>> 52 + 0xffffffffffffffff#64)
  else if x ≠ 0#64 ∧ x >>> 52 = 0#64 then
    sqrtTail (sqrtNorm x).1 (sqrtNorm x).2
  else if x = 0x7ff0000000000000#64 ∨ x <<< 1 = 0#64 then x
  else if x <<< 1 < 0xffe0000000000001#64 then 0x7ff8000000000000#64
  else x ||| 0x8000000000000#64

end Builtins.Float
