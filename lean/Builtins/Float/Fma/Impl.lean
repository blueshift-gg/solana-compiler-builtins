import Builtins.Float.Muldf3.Impl
import Builtins.Float.Fmaf.Impl

/-!
# `fma`: the transcription of the bytecode

`fmaImpl a b c` transcribes the bytecode of `fma` (`src/float/fma.rs`) in `BitVec 64`,
stage by stage, as the layer-1 proof (`Builtins/Float/Fma/Layer1.lean`) cuts it. A shift by
a register is `shl`/`shr` (`Builtins/Float/Muldf3/Impl.lean`: by the amount mod 64, as
`alu64` shifts).

* `fmaImpl` (`e .. e + 20`): the exponent fields and the test for a special operand (a
  product of `(E + 1) & 0x7fe` that is `0`); for three normal operands (`e + 104 ..`) the
  significands with the implicit bit, `D = ea + eb - ec`, `ec` and the sign word `sg`
  (the product's sign bit, and bit 0 set when `z`'s sign differs), then `fmaMain`;
* `fmaCold` (`e + 21 ..`): an infinite or NaN factor (`fmaInf`, `e + 321`), an infinite or
  NaN `z` (`fmaZSpec`, `e + 447`), each an `exit`, else `fmaFin` (`e + 25`): a zero
  product (`fmaZeroP`, `e + 358`), else the factors unpacked without a branch:
  `(f + 2^52, E)` for a normal one, `(f, 1)` for a subnormal one; then `z = ±0`
  (`fmaZ0`, `e + 372`: the product, which is the sum, at its own exponent, to `fmaNorm`)
  or the unpacking of `z` (`fmaUnpackZ`, `e + 80`) and `fmaMain`;
* `fmaMain` (from `e + 125`): `p = m_x · m_y · 2^19` from 32-bit halves as `(ph, pl)`,
  `q = m_z · 2^72` as `(m_z << 8, 0)`; `fmaAlign` (`e + 154`): the one whose last bit has
  the smaller exponent shifted right with a sticky bit (`d = D - 1022` the difference of the
  exponents): `q` by `d` for `d ≥ 0` (below 64 exactly, else into the low word, `fmafJam`
  capped at 63), `p` by `-d` otherwise (below 64 into the low word with a sticky bit, else
  `fmafJam`);
* `fmaSum` (`e + 225`): the 128-bit sum or difference (negated if negative, the sign word
  then turned into `z`'s sign);
* `fmaNorm` (`e + 238`, `e + 261`, `e + 403`): the top word with the low word's sticky bit,
  when it is at least `2^54`; else `fmaColdNorm` (`e + 406`): `0` for an exact zero, a word
  shift by 62 for a zero top word, the shift by 32, 16, 8 (`fmaCS1` … `fmaCS3`) and
  `fmaFunnel` (`e + 431`), the low word's bits shifted in with a sticky bit;
* `fmaSteps` (`e + 269`): the shift by 4, 2, 1 into `[2^61, 2^62)`;
* `fmaRound` (`e + 284`): the rounding, 9 bits for a normal result (a carry rolling into
  the exponent field), `9 - e` (at most 63) for a subnormal one, `±∞` above the range.
-/

namespace Builtins.Float.Fma

open Builtins.Float.Muldf3 (shl shr)

/-- From `e + 284`: round `w` (in `[2^61, 2^62)`) with the biased exponent minus one `e`,
under the sign bit `sg`. -/
def fmaRound (w e sg : BitVec 64) : BitVec 64 :=
  if e < 0x7fe#64 then ((w + (w >>> 9 &&& 1#64) + 0xff#64) >>> 9) + (e <<< 52) ||| sg
  else if (0xffffffffffffffff#64).slt e then sg ||| 0x7ff0000000000000#64
  else
    let k := if 9#64 - e < 0x3f#64 then 9#64 - e else 0x3f#64
    shr (w + (shl 1#64 k >>> 1) + (shr w k &&& 1#64) + 0xffffffffffffffff#64) k ||| sg

/-- The steps by 1, 2, 4 (`e + 269 .. e + 283`). -/
def fmaStep1 (w e sg : BitVec 64) : BitVec 64 :=
  if 0x1fffffffffffffff#64 < w then fmaRound w e sg
  else fmaRound (w <<< 1) (e + 0xffffffffffffffff#64) sg

def fmaStep2 (w e sg : BitVec 64) : BitVec 64 :=
  if 0xfffffffffffffff#64 < w then fmaStep1 w e sg
  else fmaStep1 (w <<< 2) (e + 0xfffffffffffffffe#64) sg

/-- From `e + 269`: normalize `w` (in `[2^54, 2^62)`) to `[2^61, 2^62)`. -/
def fmaSteps (w e sg : BitVec 64) : BitVec 64 :=
  if 0x3ffffffffffffff#64 < w then fmaStep2 w e sg
  else fmaStep2 (w <<< 4) (e + 0xfffffffffffffffc#64) sg

/-- From `e + 431`: `sh` (shifted by `n`) with the top `n` bits of `sl` after it and the
rest of `sl` as a sticky bit, the exponent lowered by `n`. -/
def fmaFunnel (sh sl n e sg : BitVec 64) : BitVec 64 :=
  fmaSteps (shr (sl >>> 1) ((0x3f#64 - n) <<< 32 >>> 32) ||| sh |||
    (if shl sl n ≠ 0#64 then 1#64 else 0#64)) (e - n) sg

/-- The shifts by 8, 16, 32 of the top word (`e + 417 .. e + 430`), counted in `n`. -/
def fmaCS3 (sh sl n e sg : BitVec 64) : BitVec 64 :=
  if 0x3fffffffffffff#64 < sh then fmaFunnel sh sl n e sg
  else fmaFunnel (sh <<< 8) sl (n + 8#64) e sg

def fmaCS2 (sh sl n e sg : BitVec 64) : BitVec 64 :=
  if 0x3fffffffffff#64 < sh then fmaCS3 sh sl n e sg
  else fmaCS3 (sh <<< 16) sl (n ||| 0x10#64) e sg

def fmaCS1 (sh sl e sg : BitVec 64) : BitVec 64 :=
  if 0x3fffffff#64 < sh then fmaCS2 sh sl 0#64 e sg
  else fmaCS2 (sh <<< 32) sl 0x20#64 e sg

/-- From `e + 406`: a sum whose top word is below `2^54`: `+0` for zero, a top word of `0`
replaced by `sl >> 2` (`sl << 62` below it, the exponent lowered by 62). -/
def fmaColdNorm (sh sl e sg : BitVec 64) : BitVec 64 :=
  if sl ||| sh = 0#64 then 0#64
  else if sh ≠ 0#64 then fmaCS1 sh sl e sg
  else fmaCS1 (sl >>> 2) (sl <<< 62) (e + 0xffffffffffffffc2#64) sg

/-- From `e + 238`, `e + 261`, `e + 403`: the sum `sh·2^64 + sl`, the exponent `e`, the sign bit `sg`. -/
def fmaNorm (sh sl e sg : BitVec 64) : BitVec 64 :=
  if 0x3fffffffffffff#64 < sh then fmaSteps (sh ||| (if sl ≠ 0#64 then 1#64 else 0#64)) e sg
  else fmaColdNorm sh sl e sg

/-- From `e + 225`: the aligned `p = ph·2^64 + pl` and `q = qh·2^64 + ql` added (bit 0 of
`sg` clear) or subtracted (negated if negative, the sign bit flipped). -/
def fmaSum (ph pl qh ql e sg : BitVec 64) : BitVec 64 :=
  if sg &&& 1#64 = 0#64 then
    fmaNorm (qh + ph + (if ql + pl < ql then 1#64 else 0#64)) (ql + pl) e sg
  else
    let sh := ph - qh - (if pl < ql then 1#64 else 0#64)
    let sl := pl - ql
    if sh.slt 0#64 then
      fmaNorm ((sh ^^^ 0xffffffffffffffff#64) + (if sl = 0#64 then 1#64 else 0#64)) (-sl) e
        (sg + 0x7fffffffffffffff#64)
    else fmaNorm sh sl e (sg + 0xffffffffffffffff#64)

/-- From `e + 179`: `q` shifted by `d = D - 1022 ≥ 0` (below 64 exactly, else into the low
word, `fmafJam` capped at 63). -/
def fmaAlignQ (ph pl qh mc D e sg : BitVec 64) : BitVec 64 :=
  let d := D + 0xfffffffffffffc02#64
  if D < 0x43e#64 then
    fmaSum ph pl (shr qh d) (shl (mc <<< 9) (0x43d#64 - D)) (e + d) sg
  else fmaSum ph pl 0#64 (Fmaf.fmafJam qh (D + 0xfffffffffffffbc2#64)) (e + d) sg

/-- From `e + 155`: `p` shifted by `k = 1022 - D ≥ 1` (below 64 into the low word with a
sticky bit, else `fmafJam`). -/
def fmaAlignP (ph pl qh D e sg : BitVec 64) : BitVec 64 :=
  let k := 0x3fe#64 - D
  if k < 0x40#64 then
    let mask := shl 0xffffffffffffffff#64 k ^^^ 0xffffffffffffffff#64
    fmaSum (shr ph k)
      (shr ((pl &&& mask) + mask) k |||
        (shl (ph <<< 1) ((k ^^^ 0xffffffffffffffff#64) &&& 0x3f#64) ||| shr pl (k &&& 0x3f#64)))
      qh 0#64 e sg
  else
    fmaSum 0#64 (Fmaf.fmafJam ph (0x3be#64 - D) ||| (if pl ≠ 0#64 then 1#64 else 0#64)) qh 0#64 e
      sg

/-- From `e + 154`: the product `p = ph·2^64 + pl`, `qh = m_z << 8`, `m_z`, `D = ea + eb - ec`,
the exponent `e` (`ec`), the sign word `sg`: the operand whose last
bit has the smaller exponent is shifted. -/
def fmaAlign (ph pl qh mc D e sg : BitVec 64) : BitVec 64 :=
  if (0x3fd#64).slt D then fmaAlignQ ph pl qh mc D e sg else fmaAlignP ph pl qh D e sg

/-- From `e + 125`: the significands `ma`, `mb`, `mc`, `D = ea + eb - ec`, the exponent `e`
(`ec`), the sign word `sg`. -/
def fmaMain (ma mb mc D e sg : BitVec 64) : BitVec 64 :=
  let al := ma <<< 42 >>> 32
  let ah := ma >>> 22
  let bh := mb >>> 23
  let bl := mb <<< 41 >>> 32
  let t0 := al * bl
  let mid := al * bh + ah * bl + (t0 >>> 32)
  fmaAlign ((mid >>> 32) + ah * bh) (mid <<< 32 ||| t0 <<< 32 >>> 32) (mc <<< 8) mc D e sg

/-- From `e + 80`: the unpacking of a nonzero `z` (`ma`, the product's sign bit `sp`, the
unpacked exponents `ea`, `eb` of the factors, `b ^ a`; `mb` from the frame), without a
branch: the flag `t = ((z & E) + E) >> 63` is 1 for a nonzero exponent field, the
significand `(t << 52) | f`, the exponent `(t ^ 1) | E`; then `fmaMain`. -/
def fmaUnpackZ (ma eb ea c ec bxa sp mb : BitVec 64) : BitVec 64 :=
  let tc := ((c &&& 0x7ff0000000000000#64) + 0x7ff0000000000000#64) >>> 63
  fmaMain ma mb (tc <<< 52 ||| c &&& 0xfffffffffffff#64) (eb + ea - (tc ^^^ 1#64 ||| ec))
    (tc ^^^ 1#64 ||| ec) ((bxa ^^^ c) >>> 63 ||| sp)

/-- From `e + 372`: `z = ±0`: the product of the unpacked factors (`ma` and `aa = |x|`,
whose low bits are `ma`'s; `ab = |y|`, `mb` from the frame), from 32-bit halves in the
bytecode's order, is the sum, at the product's exponent `ea + eb - 1022`, under the
product's sign bit `sp`; then the top word's test (`fmaNorm`). -/
def fmaZ0 (ma aa ab mb ea eb sp : BitVec 64) : BitVec 64 :=
  let al := aa <<< 42 >>> 32
  let ah := ma >>> 22
  let bl := ab <<< 41 >>> 32
  let bh := mb >>> 23
  let t0 := bl * al
  let mid := ah * bl + (t0 >>> 32) + bh * al
  fmaNorm (mid >>> 32 + bh * ah) (mid <<< 32 ||| t0 <<< 32 >>> 32) (eb + ea + 0xfffffffffffffc02#64)
    sp

/-- From `e + 358`: a zero product: `sp & z` for a zero `z` (`|z| = ac`), else `r` (`z`). -/
def fmaZeroP (ac sp c r : BitVec 64) : BitVec 64 := if ac = 0#64 then sp &&& c else r

/-- From `e + 25`: finite operands, no infinite or NaN one: a zero product (`z`, or
`sp & z` for a zero `z`), else the factors unpacked (`(f + 2^52, E)` for a normal one,
`(f, 1)` for a subnormal one; `ta`, `tb` their flags), then `z = ±0` (`fmaZ0`) or the
unpacking of `z` (`fmaUnpackZ`). -/
def fmaFin (a b c ea eb ec : BitVec 64) : BitVec 64 :=
  let aa := a &&& 0x7fffffffffffffff#64
  let ab := b &&& 0x7fffffffffffffff#64
  let ac := c &&& 0x7fffffffffffffff#64
  let sp := (b ^^^ a) &&& 0x8000000000000000#64
  if aa = 0#64 ∨ ab = 0#64 then fmaZeroP ac sp c c
  else
    let ta := (aa + 0x7ff0000000000000#64) >>> 63
    let tb := (ab + 0x7ff0000000000000#64) >>> 63
    let ma := ta <<< 52 ||| aa &&& 0xfffffffffffff#64
    let mb := tb <<< 52 ||| ab &&& 0xfffffffffffff#64
    let ea' := ta ^^^ 1#64 ||| ea
    let eb' := tb ^^^ 1#64 ||| eb
    if ac = 0#64 then fmaZ0 ma aa ab mb ea' eb' sp
    else fmaUnpackZ ma eb' ea' c ec (b ^^^ a) sp mb

/-- From `e + 321`: an infinite or NaN factor (`ec` the exponent field of `z`): NaN for a
NaN operand, `∞ · 0` (`|x| ^ |y| = ∞`, as one factor is infinite and none NaN) or `∞ - ∞`,
else `±∞`. -/
def fmaInf (a b c ec : BitVec 64) : BitVec 64 :=
  if 0xffe0000000000000#64 < a <<< 1 then 0x7ff8000000000000#64
  else if 0xffe0000000000000#64 < b <<< 1 then 0x7ff8000000000000#64
  else if ec = 0x7ff#64 then
    if c &&& 0xfffffffffffff#64 ≠ 0#64 then 0x7ff8000000000000#64
    else if (b ^^^ a) &&& 0x7fffffffffffffff#64 = 0x7ff0000000000000#64 then
      0x7ff8000000000000#64
    else if (b ^^^ a ^^^ c).slt 0#64 then 0x7ff8000000000000#64
    else (b ^^^ a) &&& 0x8000000000000000#64 ||| 0x7ff0000000000000#64
  else if (b ^^^ a) &&& 0x7fffffffffffffff#64 = 0x7ff0000000000000#64 then
    0x7ff8000000000000#64
  else (b ^^^ a) &&& 0x8000000000000000#64 ||| 0x7ff0000000000000#64

/-- From `e + 447`: finite factors and an infinite or NaN `z`: `r` (`z`), or the quiet NaN
for a signaling `z` (`z << 12` positive: a fraction below `2^51`, not zero). -/
def fmaZSpec (c r : BitVec 64) : BitVec 64 :=
  if (0#64).slt (c <<< 12) then 0x7ff8000000000000#64 else r

/-- From `e + 21`: a special operand (an exponent field `0` or `2047`); `ea`, `eb`, `ec`
the exponent fields. -/
def fmaCold (a b c ea eb ec : BitVec 64) : BitVec 64 :=
  if ea = 0x7ff#64 then fmaInf a b c ec
  else if eb = 0x7ff#64 then fmaInf a b c ec
  else if ec = 0x7ff#64 then fmaZSpec c c
  else fmaFin a b c ea eb ec

/-- The bytecode of `fma` on the argument registers `a`, `b`, `c`. -/
def fmaImpl (a b c : BitVec 64) : BitVec 64 :=
  let ta := (a >>> 52) + 1#64 &&& 0x7fe#64
  let tb := (b >>> 52) + 1#64 &&& 0x7fe#64
  let tc := (c >>> 52) + 1#64 &&& 0x7fe#64
  let ea := a >>> 52 &&& 0x7ff#64
  let eb := b >>> 52 &&& 0x7ff#64
  let ec := c >>> 52 &&& 0x7ff#64
  if tb * ta * tc = 0#64 then fmaCold a b c ea eb ec
  else fmaMain (a &&& 0xfffffffffffff#64 ||| 0x10000000000000#64)
    (b &&& 0xfffffffffffff#64 ||| 0x10000000000000#64)
    (c &&& 0xfffffffffffff#64 ||| 0x10000000000000#64) (eb + ea - ec) ec
    ((b ^^^ a ^^^ c) >>> 63 ||| (b ^^^ a) &&& 0x8000000000000000#64)

end Builtins.Float.Fma
