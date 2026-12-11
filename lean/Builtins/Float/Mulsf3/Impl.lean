import Builtins.Float.Muldf3.Impl

/-!
# `__mulsf3`: the transcription of the bytecode

`mulsf3Impl` transcribes the bytecode of `__mulsf3` (`src/float/mulsf3.rs`) in `BitVec 64`,
stage by stage and operation by operation, as the layer-1 proof (`Mulsf3/Layer1.lean`) reads
it. The argument registers `a`, `b` hold the `f32`s in their low halves; every use masks
them, so the high halves are ignored. Offsets are from the entry `e`:

* `e + 0 .. e + 9`: the biased exponents minus one, `ea1`, `eb1`; either above `253`
  (`±0`, subnormal, `±∞`, NaN) goes to `mulsfSpecial` at `e + 40`;
Shifts by a register are `Muldf3.shl`/`Muldf3.shr` (the amount `mod 64`), the forms the
symbolic execution keeps them in (`Builtins/Float/Muldf3/Simp.lean`).

* `e + 10 .. e + 29`: the product `p` of the significands (implicit bits set), `t = p >> 47`,
  `p` normalized to `[2^47, 2^48)` (`(p << 1) >> t`), `E = ea1 + eb1 + t` and the sign; then
  `mulsfFin`: a normal result (`E - 126 ≤ 253`, `e + 30 .. e + 39`) is
  `((E - 126) << 23 | sign) + mulsfRnd p`, else `mulsfHotHT` (`e + 58 .. e + 79`): `±∞`,
  `±0`, or a subnormal result (`mulsfSub`);
* `mulsfSpecial` (`e + 40 .. e + 84`, `e + 139 .. e + 140`): NaN, `±∞`, `±0`, and
  otherwise `mulsfSubn`: one operand is subnormal; its fraction `m` (chosen by the
  exponent field of `a`, `e + 85 .. e + 98`) is normalized by a binary search
  (`mulsfFrom99`, `e + 99 .. e + 116`) and the product finishes as above
  (`mulsfFrom117`, `e + 117 .. e + 135`), with `mulsfSubHT` (`e + 141 .. e + 160`) for a
  result out of the normal range.
-/

namespace Builtins.Float

/-- `p` rounded off its low 24 bits, to nearest, ties to even: plus its bit 24 and
`2^23 - 1`, then shifted (`e + 32 .. e + 37`). -/
def mulsfRnd (p : BitVec 64) : BitVec 64 :=
  (p + ((p >>> 24) &&& 1#64) + 0x7fffff#64) >>> 24

/-- A subnormal result (`e + 62 .. e + 78`, `e + 146 .. e + 160`, `e + 38`): `p` shifted
right by `s` with a sticky bit (set if a bit shifted out is), rounded off its low 24 bits,
plus the sign. -/
def mulsfSub (p s sign : BitVec 64) : BitVec 64 :=
  (((Muldf3.shr p s >>> 24) &&& 1#64) +
      (Muldf3.shr p s ||| (if p = Muldf3.shl (Muldf3.shr p s) s then 0#64 else 1#64)) +
      0x7fffff#64) >>> 24 + sign

/-- The result exponent out of the normal range on the path of two normal operands
(`e + 58 .. e + 79`): `E = ea1 + eb1 + t` is at most 509, so `E > 125` overflows to `±∞`;
`E < 102` (a shift `126 - E > 24`) is `±0`. -/
def mulsfHotHT (E p sign : BitVec 64) : BitVec 64 :=
  if 0x7d#64 < E then sign ||| 0x7f800000#64
  else if E < 0x66#64 then sign
  else mulsfSub p (0x7e#64 - E) sign

/-- The same on the path of a subnormal operand (`e + 141 .. e + 160`), where `E` may be
negative: a signed test for the overflow, then the shift `126 - E` against 24. -/
def mulsfSubHT (E p sign : BitVec 64) : BitVec 64 :=
  if (0x7d#64).slt E then sign ||| 0x7f800000#64
  else if 0x18#64 < 0x7e#64 - E then sign
  else mulsfSub p (0x7e#64 - E) sign

/-- The packing (`e + 27 .. e + 39`, `e + 123 .. e + 135`): `E - 126` the biased exponent
minus one, `p` in `[2^47, 2^48)`; out of the normal range, `HT`. -/
def mulsfFin (HT : BitVec 64 → BitVec 64 → BitVec 64 → BitVec 64) (E p sign : BitVec 64) :
    BitVec 64 :=
  if 0xfd#64 < E + 0xffffffffffffff82#64 then HT E p sign
  else (((E + 0xffffffffffffff82#64) <<< 23) ||| sign) + mulsfRnd p

/-- From the join `e + 117`: the normalized significand `m`, the other one `o`, the
exponent sum `e1` (biased, minus one each, the subnormal's as `1 - k`), the sign. -/
def mulsfFrom117 (m o e1 sign : BitVec 64) : BitVec 64 :=
  mulsfFin mulsfSubHT ((m * o) >>> 47 + e1) (Muldf3.shr ((m * o) <<< 1) ((m * o) >>> 47)) sign

/-- One step of the binary search (`e + 103 .. e + 116`): if `m ≤ lim`, shift it up by `k`
and add `c` (minus `k`) to the exponent. -/
def mulsfStep (lim : BitVec 64) (k : Nat) (c : BitVec 64) (me : BitVec 64 × BitVec 64) :
    BitVec 64 × BitVec 64 :=
  if lim < me.1 then me else (me.1 <<< k, me.2 + c)

/-- The binary search from `e + 99`: the fraction `m`, the exponent fields' sum `es0`
(shifted down) and `e = es0 - 1`; the first step (by 16) subtracts 17 from `es0`. -/
def mulsfNorm (m es0 e : BitVec 64) : BitVec 64 × BitVec 64 :=
  mulsfStep 0x7fffff#64 1 0xffffffffffffffff#64 <|
  mulsfStep 0x3fffff#64 2 0xfffffffffffffffe#64 <|
  mulsfStep 0xfffff#64 4 0xfffffffffffffffc#64 <|
  mulsfStep 0xffff#64 8 0xfffffffffffffff8#64 <|
  if 0xff#64 < m then (m, e) else (m <<< 16, es0 + 0xffffffffffffffef#64)

/-- From `e + 99`: the subnormal operand's fraction `m`, `es0`, `e = es0 - 1`, the other
operand's register `o0`, the sign. -/
def mulsfFrom99 (m es0 e o0 sign : BitVec 64) : BitVec 64 :=
  mulsfFrom117 (mulsfNorm m es0 e).1 ((o0 &&& 0x7fffff#64) ||| 0x800000#64)
    (mulsfNorm m es0 e).2 sign

/-- A subnormal operand, the other nonzero and finite (`e + 85 .. e + 98`): `m` is the
fraction of `a` if `a`'s exponent field is zero, else of `b`; `es0` the sum of the exponent
fields (shifted down). -/
def mulsfSubn (a b : BitVec 64) : BitVec 64 :=
  mulsfFrom99 ((if a &&& 0x7f800000#64 = 0#64 then a else b) &&& 0x7fffff#64)
    (((b &&& 0x7f800000#64) + (a &&& 0x7f800000#64)) >>> 23)
    (((b &&& 0x7f800000#64) + (a &&& 0x7f800000#64)) >>> 23 + 0xffffffffffffffff#64)
    (if a &&& 0x7f800000#64 = 0#64 then b else a) ((b ^^^ a) &&& 0x80000000#64)

/-- The operands of which one at least is `±0`, subnormal, `±∞` or NaN (`e + 40 ..`): a
NaN gives the quiet NaN `0x7fc00000`, so does `∞ · 0`; `∞` times nonzero is `±∞`, zero
times finite `±0`. -/
def mulsfSpecial (a b : BitVec 64) : BitVec 64 :=
  if 0x7f800000#64 < a &&& 0x7fffffff#64 then 0x7fc00000#64
  else if 0x7f800000#64 < b &&& 0x7fffffff#64 then 0x7fc00000#64
  else if a &&& 0x7fffffff#64 = 0x7f800000#64 then
    (if b &&& 0x7fffffff#64 = 0#64 then 0x7fc00000#64
     else ((b ^^^ a) &&& 0x80000000#64) ||| 0x7f800000#64)
  else if b &&& 0x7fffffff#64 = 0x7f800000#64 then
    (if a &&& 0x7fffffff#64 = 0#64 then 0x7fc00000#64
     else ((b ^^^ a) &&& 0x80000000#64) ||| 0x7f800000#64)
  else if a &&& 0x7fffffff#64 = 0#64 then (b ^^^ a) &&& 0x80000000#64
  else if b &&& 0x7fffffff#64 = 0#64 then (b ^^^ a) &&& 0x80000000#64
  else mulsfSubn a b

/-- Two normal operands (`e + 10 .. e + 39`). -/
def mulsfHot (a b : BitVec 64) : BitVec 64 :=
  mulsfFin mulsfHotHT
    (((b >>> 23) &&& 0xff#64) + 0xffffffffffffffff#64 +
        (((a >>> 23) &&& 0xff#64) + 0xffffffffffffffff#64) +
      (((b &&& 0x7fffff#64) ||| 0x800000#64) * ((a &&& 0x7fffff#64) ||| 0x800000#64)) >>> 47)
    (Muldf3.shr
      ((((b &&& 0x7fffff#64) ||| 0x800000#64) * ((a &&& 0x7fffff#64) ||| 0x800000#64)) <<< 1)
      ((((b &&& 0x7fffff#64) ||| 0x800000#64) * ((a &&& 0x7fffff#64) ||| 0x800000#64)) >>> 47))
    ((b ^^^ a) &&& 0x80000000#64)

/-- The bytecode of `__mulsf3` on the argument registers `a`, `b`. -/
def mulsf3Impl (a b : BitVec 64) : BitVec 64 :=
  if 0xfd#64 < ((a >>> 23) &&& 0xff#64) + 0xffffffffffffffff#64 then mulsfSpecial a b
  else if 0xfd#64 < ((b >>> 23) &&& 0xff#64) + 0xffffffffffffffff#64 then mulsfSpecial a b
  else mulsfHot a b

end Builtins.Float
