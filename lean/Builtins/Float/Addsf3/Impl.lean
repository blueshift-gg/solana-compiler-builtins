import Sbpf.Triple
import Builtins.Generated.Program
import Builtins.Generated.Entries
import Builtins.Float.F32Conv

/-!
# `__addsf3`: the transcription of `src/float/addsf3.rs`

`addsfImpl a b` is `__addsf3` on the argument registers `a`, `b`, written in `BitVec 64`
after the Rust source, one function per stage, with the values in the forms the bytecode
computes them (the comparisons, masks and constants of the disassembly); `addsfImplSpec` is
the spec "`r0 = addsfImpl r1 r2`, no memory writes, at most 87 CUs".
`Builtins/Float/Addsf3/Layer1.lean` proves that the bytecode meets it; relating
`addsfImpl` to `Ieee754.Binary32.add` is a separate step (`Addsf3/Math.lean`).

The stages, as the Rust code runs them:

* `addsfImpl`: the operands zero-extended (`addsf_lo`), ordered by magnitude: `x` the one
  of larger magnitude (`a` on a tie), `y` the other; then `addsfXY`.
* `addsfXY`: `x` zero (so both are), infinite or NaN (`addsfSpecial`), or `addsfMain`.
* `addsfMain`: `y` below `2^24` (its exponent field `0` or `1`): if `x` is too, both are
  multiples of `2^-149` and the result is exact integer arithmetic on the patterns
  (`addsfLinear`); else `y`'s significand and exponent (`1` for a subnormal `y`, whose
  significand has no implicit bit). Otherwise both significands with the implicit bit.
  Then `addsfD`.
* `addsfD`: the exponent difference `d`; above 25, `x` itself (`y` is below a quarter of
  `x`'s ulp). Else `x`'s significand shifted left by 38 and `y`'s by `38 - d`, added or
  subtracted (`z`, exact); `addsfCold` for `z < 2^60` (a cancellation, exact), else
  `addsfHot`.
* `addsfHot`: `z ∈ [2^60, 2^63)` normalized to bit 62 by two steps (`n64S2`, as in
  `__floatundisf`), rounded off at bit 39 to nearest, ties to even, plus the exponent
  field `e`; overflow to infinity.
* `addsfCold`: `+0` for `z = 0`; else `z` normalized to bit 62 by five steps (13, 6, 3, 2
  and 1 places, `addsfC13` … `addsfC1`), and `addsfExit`: a subnormal result (the exponent
  field negative) shifted right exactly, else the exact pack.
-/

namespace Builtins.Float.Addsf3

open Sbpf

/-- `x` zero-extended from its low 32 bits, as the bytecode does (`x << 32 >> 32`). -/
def addsf_lo (x : BitVec 64) : BitVec 64 := (x <<< 32) >>> 32

/-! ## The stages, last first -/

/-- The end of the cancellation path, `z` normalized to `[2^62, 2^63)` and `e` its
exponent field (lowered by the shift): a negative field is a subnormal result, `z`
shifted right by `39 - field` (the bytecode shifts the logical `e >> 23`, the same mod
64); else the exact pack `e + (z >> 39)`. Then the sign. -/
def addsfExit (sign e z : BitVec 64) : BitVec 64 :=
  if e.slt 0#64 then (z >>> ((39#64 - (e >>> 23)).toNat % 64)) ||| sign
  else (e + (z >>> 39)) ||| sign

def addsfC1 (sign e z : BitVec 64) : BitVec 64 :=
  if 0x3fffffffffffffff#64 < z then addsfExit sign e z
  else addsfExit sign (e + 0xffffffffff800000#64) (z <<< 1)

def addsfC2 (sign e z : BitVec 64) : BitVec 64 :=
  if 0x1fffffffffffffff#64 < z then addsfC1 sign e z
  else addsfC1 sign (e + 0xffffffffff000000#64) (z <<< 2)

def addsfC3 (sign e z : BitVec 64) : BitVec 64 :=
  if 0xfffffffffffffff#64 < z then addsfC2 sign e z
  else addsfC2 sign (e + 0xfffffffffe800000#64) (z <<< 3)

def addsfC6 (sign e z : BitVec 64) : BitVec 64 :=
  if 0x1ffffffffffffff#64 < z then addsfC3 sign e z
  else addsfC3 sign (e + 0xfffffffffd000000#64) (z <<< 6)

def addsfC13 (sign e z : BitVec 64) : BitVec 64 :=
  if 0x3ffffffffffff#64 < z then addsfC6 sign e z
  else addsfC6 sign (e + 0xfffffffff9800000#64) (z <<< 13)

/-- The cancellation path (`z < 2^60`): `+0` for `z = 0`, else the five-step
normalization. -/
def addsfCold (sign e z : BitVec 64) : BitVec 64 :=
  if z = 0#64 then 0#64 else addsfC13 sign e z

/-- The rounding path (`z ≥ 2^60`): the two-step normalization and the rounding of
`__floatundisf` (`n64S2`), then overflow to infinity, and the sign. -/
def addsfHot (sign e z : BitVec 64) : BitVec 64 :=
  let r := n64S2 z e
  if 0x7f7fffff#64 < r then sign ||| 0x7f800000#64 else r ||| sign

/-- `z`: `y`'s significand `my` shifted left by `38 - d` (as `my << 38 >> d`), negated
for a subtraction, plus `x`'s significand with its implicit bit shifted left by 38 (the
bytecode: `(x << 38) & (2^23 - 1) << 38`, plus `2^61`). -/
def addsfZ (x : BitVec 64) (add : Bool) (my d : BitVec 64) : BitVec 64 :=
  let small := (my <<< 38) >>> (d.toNat % 64)
  let small := if add then small else -small
  small + ((x <<< 38) &&& 0x1fffffc000000000#64) + 0x2000000000000000#64

/-- The exponent difference `d = ex - ey`: above 25, `x`; else `z` and the cold or hot
path, from the exponent field `e = x & 0x7f800000`. -/
def addsfD (x sign : BitVec 64) (add : Bool) (xa ey my : BitVec 64) : BitVec 64 :=
  let d := (xa >>> 23) - ey
  if 25#64 < d then x
  else
    let z := addsfZ x add my d
    if z < 0x1000000000000000#64 then addsfCold sign (x &&& 0x7f800000#64) z
    else addsfHot sign (x &&& 0x7f800000#64) z

/-- Both operands below `2^24` (exponent fields `0` or `1`): their values are the patterns
times `2^-149`. The difference is exact (`+0` when equal); so is the sum below `2^24`,
which is otherwise halved, rounding to nearest, ties to even, into exponent field 2. -/
def addsfLinear (sign : BitVec 64) (add : Bool) (xa ya : BitVec 64) : BitVec 64 :=
  if add then
    let s := xa + ya
    if s < 0x1000000#64 then s ||| sign
    else ((((s >>> 1) &&& 1#64) + s) >>> 1) + 0x800000#64 ||| sign
  else if xa = ya then 0#64 else (xa - ya) ||| sign

/-- `x` finite and nonzero, `|y| ≤ |x|`: `y` below `2^24` (`ey ≤ 1`) with `x` too, the
linear path; with `x` above, `y`'s exponent `1` and its significand with the implicit bit
only if it is normal; else both significands with it. Then `addsfD`. -/
def addsfMain (x y : BitVec 64) : BitVec 64 :=
  let xa := x &&& 0x7fffffff#64
  let ya := y &&& 0x7fffffff#64
  let sign := x &&& 0x80000000#64
  let add := decide (x ^^^ y < 0x80000000#64)
  if ya < 0x1000000#64 then
    if xa < 0x1000000#64 then addsfLinear sign add xa ya
    else
      let my := if ya >>> 23 = 0#64 then y &&& 0x7fffff#64 else (y &&& 0x7fffff#64) ||| 0x800000#64
      addsfD x sign add xa 1#64 my
  else addsfD x sign add xa (ya >>> 23) ((y &&& 0x7fffff#64) ||| 0x800000#64)

/-- `x` zero (so both are), infinite or NaN: a NaN `x` (`y` NaN makes `x` NaN too) quietened
with its sign cleared; `∞ - ∞` the quiet NaN `0x7fc00000`; an infinity `x`; `±0 + ±0` is
`x` (`-0` only for two `-0`) or `+0` for opposite signs. -/
def addsfSpecial (x y : BitVec 64) : BitVec 64 :=
  let xa := x &&& 0x7fffffff#64
  if 0x7f800000#64 < xa then xa ||| 0x400000#64
  else if xa = 0x7f800000#64 then
    (if x ^^^ y < 0x80000000#64 then x
     else if y &&& 0x7fffffff#64 = 0x7f800000#64 then 0x7fc00000#64 else x)
  else if x ^^^ y < 0x80000000#64 then x else 0#64

/-- The ordered operands: the special cases or `addsfMain`. -/
def addsfXY (x y : BitVec 64) : BitVec 64 :=
  if 0x7f7fffff#64 < x &&& 0x7fffffff#64 ∨ x &&& 0x7fffffff#64 = 0#64 then addsfSpecial x y
  else addsfMain x y

/-- `__addsf3(a, b)` on the argument registers: zero-extended, ordered by magnitude (`b`
first if `|b| > |a|`). -/
def addsfImpl (a b : BitVec 64) : BitVec 64 :=
  if a &&& 0x7fffffff#64 < b &&& 0x7fffffff#64 then addsfXY (addsf_lo b) (addsf_lo a)
  else addsfXY (addsf_lo a) (addsf_lo b)

-- Spot checks: `1 + 2 = 3`, `1 + -1 = +0`, `∞ + -∞` a quiet NaN, a subnormal sum, overflow,
-- a tie to even, the worst case (a cancellation to the smallest subnormal), dirty high halves.
#guard addsfImpl 0x3f800000#64 0x40000000#64 == 0x40400000#64
#guard addsfImpl 0x3f800000#64 0xbf800000#64 == 0#64
#guard addsfImpl 0x7f800000#64 0xff800000#64 == 0x7fc00000#64
#guard addsfImpl 0x00000001#64 0x00000001#64 == 0x00000002#64
#guard addsfImpl 0x7f7fffff#64 0x7f7fffff#64 == 0x7f800000#64
#guard addsfImpl 0x3f800001#64 0x33800000#64 == 0x3f800002#64
#guard addsfImpl 0x01000000#64 0x80ffffff#64 == 0x00000001#64
#guard addsfImpl 0xdeadbeefbfc00000#64 0x123456783e800000#64 == 0xbfa00000#64

/-- The transcription spec of `__addsf3`: `r0 = addsfImpl r1 r2`, no memory writes, at
most 87 CUs (the bound of `addsf3Spec`, the longest path, tight). -/
def addsfImplSpec : Spec where
  pre _ := True
  post s s' := s'.regs 0 = addsfImpl (s.regs 1) (s.regs 2)
  writes _ _ := False
  cuBound _ := 87

end Builtins.Float.Addsf3
