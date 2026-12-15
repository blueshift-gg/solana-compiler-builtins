import Builtins.Float.Muldf3.Impl

/-!
# `fmaf`: the transcription of the bytecode

`fmafImpl a b c` transcribes the bytecode of `fmaf` (`src/float/fmaf.rs`) in `BitVec 64`,
stage by stage, as the layer-1 proof (`Builtins/Float/Fmaf/Layer1.lean`) cuts it. The
argument registers hold the `f32`s in their low halves (the high halves are masked off).
A shift by a register is `shl`/`shr` (`Builtins/Float/Muldf3/Impl.lean`: by the amount
mod 64, as `alu64` shifts).

* `fmafImpl` (`e .. e + 35`): the signs `sp` (of the product) and `sc` (of `z`), the
  exponent fields, the test for a special operand (an exponent field `0` or `255`), and
  for three normal operands their significands with the implicit bit;
* `fmafCold` (`e + 152 ..`): NaN, infinite and zero operands (each an `exit`), then
  `fmafUnpack` of each operand, without a branch: `(f + 2^23, E)` for a normal one,
  `(f, 1)` for a subnormal one or zero;
* `fmafMain` (from `e + 36`): `p = m_x · m_y · 2^13`, `q = m_z · 2^37`, the exponents of
  their last bits, and the operand with the smaller one shifted right with a sticky bit
  (`fmafJam`, the shift capped at 63);
* `fmafSum`: the sum or difference (negated if negative, the result's sign then `z`'s),
  `0` for an exact zero;
* `fmafNorm` (`e + 86`), `fmafNorm2` (`e + 109`): the normalization to `[2^61, 2^62)`,
  a binary search (by 31, 15, 8, 4 when below `2^59`, then by 2 and 1), with the biased
  exponent of the result;
* `fmafRound` (`e + 117`): the rounding, 38 bits for a normal result (a carry rolling into
  the exponent field), `39 - be` (at most 63) for a subnormal one, `±∞` above the range.
-/

namespace Builtins.Float.Fmaf

open Builtins.Float.Muldf3 (shl shr)

/-- From `e + 117`: round `n` (in `[2^61, 2^62)`) with the biased exponent `be` of the
result, under the sign bit `sg`. -/
def fmafRound (n be sg : BitVec 64) : BitVec 64 :=
  if be + 0xffffffffffffffff#64 < 0xfe#64 then
    ((n + (n >>> 38 &&& 1#64) + 0x1fffffffff#64) >>> 38) +
      ((be + 0xffffffffffffffff#64) <<< 23) ||| sg
  else if (0#64).slt be then sg ||| 0x7f800000#64
  else
    let k := if 0x27#64 - be < 0x3f#64 then 0x27#64 - be else 0x3f#64
    shr (n + (shl 1#64 k >>> 1) + (shr n k &&& 1#64) + 0xffffffffffffffff#64) k ||| sg

/-- The last two steps of the normalization (`e + 109 .. e + 116`): by 2 below `2^60`, by 1
below `2^61`. -/
def fmafStep1 (s be sg : BitVec 64) : BitVec 64 :=
  if 0x1fffffffffffffff#64 < s then fmafRound s be sg
  else fmafRound (s <<< 1) (be + 0xffffffffffffffff#64) sg

def fmafNorm2 (s be sg : BitVec 64) : BitVec 64 :=
  if s < 0x1000000000000000#64 then fmafStep1 (s <<< 2) (be + 0xfffffffffffffffe#64) sg
  else fmafStep1 s be sg

/-- The steps by 4, 8 and 15 (`e + 94 .. e + 108`). -/
def fmafStep4 (s be sg : BitVec 64) : BitVec 64 :=
  if 0x3ffffffffffffff#64 < s then fmafNorm2 s be sg
  else fmafNorm2 (s <<< 4) (be + 0xfffffffffffffffc#64) sg

def fmafStep8 (s be sg : BitVec 64) : BitVec 64 :=
  if 0x3fffffffffffff#64 < s then fmafStep4 s be sg
  else fmafStep4 (s <<< 8) (be + 0xfffffffffffffff8#64) sg

def fmafStep15 (s be sg : BitVec 64) : BitVec 64 :=
  if 0x7fffffffffff#64 < s then fmafStep8 s be sg
  else fmafStep8 (s <<< 15) (be + 0xfffffffffffffff1#64) sg

/-- From `e + 86`: normalize the nonzero `s` (the exponent of its last bit `e`), the biased
exponent of the result starting at `e + 188`; below `2^59` the steps by 31, 15, 8, 4. -/
def fmafNorm (s e sg : BitVec 64) : BitVec 64 :=
  if 0x7ffffffffffffff#64 < s then fmafNorm2 s (e + 0xbc#64) sg
  else if s < 0x80000000#64 then fmafStep15 (s <<< 31) (e + 0x9d#64) sg
  else fmafStep15 s (e + 0xbc#64) sg

/-- `v` shifted right by `d`, capped at 63, the bits shifted out ORed into the last bit:
`((v & mask) + mask | v) >> k`, `mask = 2^k - 1`. -/
def fmafJam (v d : BitVec 64) : BitVec 64 :=
  let k := if d < 0x3f#64 then d else 0x3f#64
  let mask := shl 0xffffffffffffffff#64 k ^^^ 0xffffffffffffffff#64
  shr ((v &&& mask) + mask ||| v) k

/-- From `e + 82`: the aligned `p`, `q` (exponent `e` of their last bits) added, `0` for an
exact zero, else normalized and rounded. -/
def fmafAdd (p q e sp : BitVec 64) : BitVec 64 :=
  if q + p = 0#64 then 0#64 else fmafNorm (q + p) e sp

/-- From `e + 61`: subtracted, negated if negative (the sign then `sc`). -/
def fmafSub (p q e sp sc : BitVec 64) : BitVec 64 :=
  if (p - q).slt 0#64 then fmafNorm (-(p - q)) e sc
  else if p - q = 0#64 then 0#64 else fmafNorm (p - q) e sp

/-- The aligned `p`, `q` added (`sp = sc`) or subtracted. -/
def fmafSum (p q e sp sc : BitVec 64) : BitVec 64 :=
  if sp = sc then fmafAdd p q e sp else fmafSub p q e sp sc

/-- From `e + 36`: the significands `ma`, `mb`, `mc` and biased exponents `ea`, `eb`, `ec`
(of a subnormal or zero operand: `1`), the signs `sp`, `sc`. -/
def fmafMain (ma mb mc sp sc ec eb ea : BitVec 64) : BitVec 64 :=
  let p := (mb * ma) <<< 13
  let q := mc <<< 37
  let pe := eb + ea + 0xfffffffffffffec7#64
  let qe := ec + 0xffffffffffffff45#64
  let d := pe - qe
  if (0xffffffffffffffff#64).slt d then fmafSum p (fmafJam q d) pe sp sc
  else fmafSum (fmafJam p (-d)) q qe sp sc

/-- `(t << 23) | (a & 0x7fffff)`, `t = (E + 255) >> 8` (`1` for `E ≥ 1`): the significand of
an operand with exponent field `E < 255`. -/
def fmafSig (a E : BitVec 64) : BitVec 64 :=
  (E + 0xff#64) >>> 8 <<< 23 ||| a &&& 0x7fffff#64

/-- `E - t + 1`: its exponent, `1` for a subnormal operand or zero. -/
def fmafExp (E : BitVec 64) : BitVec 64 := E - (E + 0xff#64) >>> 8 + 1#64

/-- An infinite factor, `o` the other one (`|o|`) and `ac = |z|`: NaN for `∞ · 0` or for
`∞ - ∞`, else `±∞` of the product's sign. -/
def fmafInf (o ac sp sc : BitVec 64) : BitVec 64 :=
  if o = 0#64 then 0x7fc00000#64
  else if ac ≠ 0x7f800000#64 then sp ||| 0x7f800000#64
  else if sp ≠ sc then 0x7fc00000#64
  else sp ||| 0x7f800000#64

/-- From `e + 195`: the unpacking of the operands (`a`, `b`, `c` and their exponent fields),
then `fmafMain`. -/
def fmafUnpack (a b c sp sc ec eb ea : BitVec 64) : BitVec 64 :=
  fmafMain (fmafSig a ea) (fmafSig b eb) (fmafSig c ec) sp sc (fmafExp ec) (fmafExp eb)
    (fmafExp ea)

/-- From `e + 152`: a special operand (an exponent field `0` or `255`). -/
def fmafCold (a b c sp sc ec eb ea : BitVec 64) : BitVec 64 :=
  let aa := a &&& 0x7fffffff#64
  let ab := b &&& 0x7fffffff#64
  let ac := c &&& 0x7fffffff#64
  if 0x7f800000#64 < aa then 0x7fc00000#64
  else if 0x7f800000#64 < ab then 0x7fc00000#64
  else if 0x7f800000#64 < ac then 0x7fc00000#64
  else if aa = 0x7f800000#64 then fmafInf ab ac sp sc
  else if ab = 0x7f800000#64 then fmafInf aa ac sp sc
  else if ac = 0x7f800000#64 then c <<< 32 >>> 32
  else if aa = 0#64 ∨ ab = 0#64 then (if ac = 0#64 then sp &&& sc else c <<< 32 >>> 32)
  else fmafUnpack a b c sp sc ec eb ea

/-- The bytecode of `fmaf` on the argument registers `a`, `b`, `c`. -/
def fmafImpl (a b c : BitVec 64) : BitVec 64 :=
  let sp := (b ^^^ a) &&& 0x80000000#64
  let sc := c &&& 0x80000000#64
  let ec := c >>> 23 &&& 0xff#64
  let eb := b >>> 23 &&& 0xff#64
  let ea := a >>> 23 &&& 0xff#64
  if (ea + 0xffffffffffffff01#64) <<< 32 >>> 32 < 0xffffff02#64 then fmafCold a b c sp sc ec eb ea
  else if eb + 0xffffffffffffff01#64 < 0xffffffffffffff02#64 then fmafCold a b c sp sc ec eb ea
  else if ec + 0xffffffffffffff01#64 < 0xffffffffffffff02#64 then fmafCold a b c sp sc ec eb ea
  else fmafMain (a &&& 0x7fffff#64 ||| 0x800000#64) (b &&& 0x7fffff#64 ||| 0x800000#64)
    (c &&& 0x7fffff#64 ||| 0x800000#64) sp sc ec eb ea

end Builtins.Float.Fmaf
