import Builtins.Float.Sqrt.Impl

/-!
# `sqrtf`: the transcription of the bytecode

`sqrtfImpl` transcribes the bytecode of `sqrtf` (`src/float/sqrtf.rs`) in `BitVec 64`, stage
by stage, as the layer-1 proof (`Builtins/Float/Sqrtf.lean`) reads it. The argument
register `x` holds the `f32` in its low half (the high half is ignored: `m` and `E` are
masked):

* `m = x & 0x7fffff`, `E = (x >> 23) & 0x1ff` (sign and exponent), `e1 = E - 1`;
* a positive normal: `h0 = (m << 29) | 2^52`; a positive subnormal: `sqrtfNorm m`, the
  significand shifted up by 29 and then by an even count into `[2^52, 2^54)` (`e + 11 ..
  e + 33`; its first step, by 16, tests `m ≤ 0x1ff` and shifts `m` by 45 at once), and
  minus that even count;
* `sqrtfTail h0 e1`, from the join `e + 40`: `h = h0 << (e1 & 1)`, the seed and three
  Newton steps (`sqrtNewtonBV`, shared with `sqrt`), minus one if its square exceeds `h`,
  rounded off three bits, under the exponent field;
* the special operands: the input's low half (`±0`, `+∞`), quieted (NaN), or the quiet
  NaN `0x7fc00000`.
-/

namespace Builtins.Float

/-- The subnormal normalization of `sqrtf` (`e + 11 .. e + 33`): `m · 2^29` (`0 < m < 2^23`)
shifted up by an even count into `[2^52, 2^54)`, and minus that count. -/
def sqrtfNorm (m : BitVec 64) : BitVec 64 × BitVec 64 :=
  sqrtNormStep 2 0xfffffffffffff#64 0xfffffffffffffffe#64 <|
  sqrtNormStep 4 0x3ffffffffffff#64 0xfffffffffffffffc#64 <|
  sqrtNormStep 8 0x3fffffffffff#64 0xfffffffffffffff8#64 <|
  if m ≤ 0x1ff#64 then (m <<< 45, 0xfffffffffffffff0#64) else (m <<< 29, 0#64)

/-- The tail from the join `e + 40`: `h0` the shifted significand, `e1` the exponent
(biased minus one, or minus the subnormal's even shift). -/
def sqrtfTail (h0 e1 : BitVec 64) : BitVec 64 :=
  let h := h0 <<< (e1.toNat % 2 % 64)
  let y := sqrtNewtonBV h >>> 1
  let y' := y - (if h < y * y then 1#64 else 0#64)
  ((e1 <<< 22) &&& 0xffffffffff800000#64) + ((y' + 4#64) >>> 3) + 0x1f800000#64

/-- The bytecode's `E & 0xff` on `E = (x >> 23) & 0x1ff`, as `simp` reads it. -/
theorem sqrtf_mask8 (y : BitVec 64) :
    y &&& 0x1ff#64 &&& 0xff#64 = BitVec.setWidth 64 (BitVec.setWidth 8 y) := by
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_and, BitVec.toNat_setWidth, BitVec.toNat_ofNat]
  rw [Nat.and_assoc, show (511 % 2 ^ 64) &&& (255 % 2 ^ 64) = 2 ^ 8 - 1 by decide,
    Nat.and_two_pow_sub_one_eq_mod]
  have := y.isLt
  omega

/-- The bytecode of `sqrtf` on the argument register `x`. -/
def sqrtfImpl (x : BitVec 64) : BitVec 64 :=
  if (x >>> 23 &&& 0x1ff#64) + 0xffffffffffffffff#64 < 0xfe#64 then
    sqrtfTail ((x &&& 0x7fffff#64) <<< 29 ||| 0x10000000000000#64)
      ((x >>> 23 &&& 0x1ff#64) + 0xffffffffffffffff#64)
  else if x >>> 23 &&& 0x1ff#64 = 0#64 ∧ x &&& 0x7fffff#64 ≠ 0#64 then
    sqrtfTail (sqrtfNorm (x &&& 0x7fffff#64)).1 (sqrtfNorm (x &&& 0x7fffff#64)).2
  else if x &&& 0x7fffff#64 = 0#64 then
    (if (x >>> 23 &&& 0x1ff#64) + 0xffffffffffffff01#64 < 2#64 ∨ x >>> 23 &&& 0x1ff#64 = 0#64
     then x <<< 32 >>> 32 else 0x7fc00000#64)
  else if x >>> 23 &&& 0x1ff#64 &&& 0xff#64 = 0xff#64 then x <<< 32 >>> 32 ||| 0x400000#64
  else 0x7fc00000#64

end Builtins.Float
