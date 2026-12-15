import Sbpf.Triple

/-!
# `cbrtf`: the transcription of the bytecode

`cbrtfImpl` transcribes the bytecode of `cbrtf` (`src/float/cbrtf.rs`) in `BitVec 64`, stage
by stage, as the layer-1 proof (`Builtins/Float/Cbrtf/Layer1.lean`) reads it. The argument
register `x` holds the `f32` in its low half (the high half is ignored: `m`, `E` and the
sign are masked):

* `m = x & 0x7fffff`, `E = (x >> 23) & 0xff` (as the bytecode's `and` reads, the low byte
  of `x >> 23`);
* a normal operand (`E - 1 < 254`): `q = (E·0x5556 + 0x7aaba) >> 16`, which is
  `(E + 23) / 3`, and `w = (m | 2^23) << (E - 3q + 39)`, the shift `16 + (E + 23) mod 3`;
* a subnormal one: `cbrtfNorm m`, `w = m << 19` shifted up by 12, 6 and 3 (the first test
  reads `m`, the others `w`) into `[2^39, 2^42)`, and `q = 7` minus 4, 2 and 1;
* `cbrtfTail w q x`, from the join `e + 42`: the seed and three Newton steps
  (`cbrtfNewton`), the last step at full width, the correction by the sign of
  `(w << 33) - z³`, rounded off one bit, under the exponent field `q + 76`, with the sign
  of `x`;
* the special operands: the input's low half (`±0`, `±∞`) or quieted (NaN).
-/

namespace Builtins.Float

/-- A Newton step `(2y + w / y²) / 3`. -/
def cbrtfStep (w y : BitVec 64) : BitVec 64 := ((y <<< 1) + w / (y * y)) / 3#64

/-- The seed `w / (3·12288²) + 8192`. -/
def cbrtfY0 (w : BitVec 64) : BitVec 64 := w / 0x1b000000#64 + 0x2000#64

/-- The seed and three Newton steps on `w`: `⌊∛w⌋` or one more on `[2^39, 2^42)`. -/
def cbrtfNewton (w : BitVec 64) : BitVec 64 :=
  cbrtfStep w (cbrtfStep w (cbrtfStep w (cbrtfY0 w)))

/-- The tail from the join `e + 42`: `w` the scaled significand, `q` the exponent, `x` the
argument register (for its sign). -/
def cbrtfTail (w q x : BitVec 64) : BitVec 64 :=
  let y := cbrtfNewton w
  let z := ((y <<< 12) + (w <<< 11) / (y * y)) / 3#64
  let z' := z + ((w <<< 33) - z * z * z).sshiftRight 63
  ((q <<< 23) + ((z' + 1#64) >>> 1) + 0x26000000#64) ||| (x &&& 0x80000000#64)

/-- The subnormal normalization (`e + 11 .. e + 28`): `m << 19` (`0 < m < 2^23`) shifted
up by a multiple of 3 into `[2^39, 2^42)`, and `7` minus a third of that shift. -/
def cbrtfNorm (m : BitVec 64) : BitVec 64 × BitVec 64 :=
  let p : BitVec 64 × BitVec 64 := if m ≤ 0x7ff#64 then (m <<< 31, 3#64) else (m <<< 19, 7#64)
  let p : BitVec 64 × BitVec 64 :=
    if p.1 ≤ 0xfffffffff#64 then (p.1 <<< 6, p.2 + 0xfffffffffffffffe#64) else p
  if p.1 ≤ 0x7fffffffff#64 then (p.1 <<< 3, p.2 + 0xffffffffffffffff#64) else p

/-- The normal operand's exponent `q = (E + 23) / 3`, by multiplication. -/
def cbrtfQ (x : BitVec 64) : BitVec 64 :=
  (BitVec.setWidth 64 (BitVec.setWidth 8 (x >>> 23)) * 0x5556#64 + 0x7aaba#64) >>> 16

/-- The normal operand's shift `E - 3q + 39 = 16 + (E + 23) mod 3` (truncated to 32 bits, as
the source's `as u32` does), as `simp` reads the bytecode's arithmetic on
`E = (x >> 23) & 0xff` (`Builtins/Float/Cbrtf/Norm.lean`). -/
def cbrtfShift (x : BitVec 64) : Nat :=
  ((((x.toNat >>> 23 % 256 % 18446744073709551616 +
      ((x.toNat >>> 23 % 256 % 18446744073709551616 * 21846 + 502458) % 18446744073709551616) >>> 16 *
        18446744073709551613 % 18446744073709551616 + 39) % 18446744073709551616) <<< 32 %
      18446744073709551616) >>> 32 % 64)

/-- The normal operand's scaled significand `(m | 2^23) << (16 + (E + 23) mod 3)`. -/
def cbrtfW (x : BitVec 64) : BitVec 64 := (x &&& 0x7fffff#64 ||| 0x800000#64) <<< cbrtfShift x

/-- The bytecode of `cbrtf` on the argument register `x`. -/
def cbrtfImpl (x : BitVec 64) : BitVec 64 :=
  if BitVec.setWidth 64 (BitVec.setWidth 8 (x >>> 23)) + 0xffffffffffffffff#64 < 0xfe#64 then
    cbrtfTail (cbrtfW x) (cbrtfQ x) x
  else if x &&& 0x7fffff#64 ≠ 0#64 ∧ BitVec.setWidth 64 (BitVec.setWidth 8 (x >>> 23)) = 0#64 then
    cbrtfTail (cbrtfNorm (x &&& 0x7fffff#64)).1 (cbrtfNorm (x &&& 0x7fffff#64)).2 x
  else if x &&& 0x7fffff#64 = 0#64 then x <<< 32 >>> 32
  else (x ||| 0x400000#64) <<< 32 >>> 32

end Builtins.Float
