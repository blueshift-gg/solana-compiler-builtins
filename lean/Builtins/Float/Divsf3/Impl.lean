/-!
# `__divsf3`: a transcription of the bytecode in `BitVec 64`

`divsf3Impl a b` is `src/float/divsf3.rs` over the argument registers `a`, `b : BitVec 64`
(the f32 bits in their low halves), in the shape the shipped bytecode computes it.
`Builtins/Float/Divsf3/Layer1.lean` proves that the bytecode returns exactly
`divsf3Impl (r1) (r2)`; `Builtins/Float/Divsf3/Math.lean` relates it to
`Ieee754.Binary32.div`.

Stages, by the registers of the bytecode:

* the fields (`sgn`, `sigA`/`sigB`, `expA`/`expB`): the sign of the result
  `(b ^ a) & 2^31`, the significands with the implicit bit `(x & 0x7fffff) | 2^23`, and
  the exponent fields minus one in place, `(x & 0x7f800000) - 2^23` (wrapping), below
  `254 << 23` exactly for a normal operand;
* `tail17 xa xb sg n d`: the join after the operands are normalized: `n < d` doubles `n`
  and adds `2^23` to `xb` (`tail18`);
* `tail18 xa xb sg n d`: the quotient `q = (n << 24) / d`, the exponent field minus one
  `e = xa - xb + (126 << 23)`, and the packing: a normal result
  `(((q + 1) >> 1) + e) | sg`, an overflow `sg | ∞`, a result below half the smallest
  subnormal `sg`, and a subnormal one rounded off by `t + 1 = 2 - (e >>ₛ 23)` bits
  (`tailSub`);
* `cold`: a zero, subnormal, infinite or NaN operand: the magnitudes `|a| = xa + n`,
  `|b| = xb + d`, the special results (`special`), and the binary search that normalizes
  a subnormal significand (`norm16`, then `norm4`, `norm2`, `norm1`; `norm8` after an
  8-bit start), each step a shift of the significand and `2^23` times the shift
  subtracted from the exponent.

Every shift by a register amount is sBPF's (the amount mod 64, `x <<< (s.toNat % 64)`).
-/

namespace Builtins.Float.Divsf3

/-! ## The fields -/

/-- The sign of the quotient, in place: `(b ^ a) & 2^31`. -/
def sgn (a b : BitVec 64) : BitVec 64 := (b ^^^ a) &&& 0x80000000#64

/-- The significand with its implicit bit: `(x & 0x7fffff) | 2^23`. -/
def sig (x : BitVec 64) : BitVec 64 := (x &&& 0x7fffff#64) ||| 0x800000#64

/-- The exponent field minus one, in place: `(x & 0x7f800000) - 2^23` (wrapping). -/
def ex (x : BitVec 64) : BitVec 64 := (x &&& 0x7f800000#64) + 0xffffffffff800000#64

/-! ## The tail -/

/-- A subnormal (or zero) result: `e` is the exponent field minus one in place, below
zero; `t = 1 - (e >>ₛ 23)` at most 25; `w = 2q + sticky`, rounded off by
`t + 1 = 2 - (e >>ₛ 23)` bits by adding `2^t - 1` and the kept lsb. -/
def tailSub (sg q d e : BitVec 64) : BitVec 64 :=
  let f := e.sshiftRight 23
  let t := 1#64 - f
  let st : BitVec 64 := if (q * d) &&& 0xffffff#64 = 0#64 then 0#64 else 1#64
  let k := 2#64 - f
  let w := (q <<< 1) ||| st
  let half := ((0xffffffffffffffff#64) <<< (t.toNat % 64)) ^^^ 0xffffffffffffffff#64
  (((w + half) + ((w >>> (k.toNat % 64)) &&& 1#64)) >>> (k.toNat % 64)) ||| sg

/-- From slot `e + 18`: the division and the packing. -/
def tail18 (xa xb sg n d : BitVec 64) : BitVec 64 :=
  let q := (n <<< 24) / d
  let e := xa - xb + 0x3f000000#64
  if e < 0x7f000000#64 then (((q + 1#64) >>> 1) + e) ||| sg
  else if (1#64).slt (e.sshiftRight 23) then sg ||| 0x7f800000#64
  else if 25#64 < 1#64 - e.sshiftRight 23 then sg
  else tailSub sg q d e

/-- From slot `e + 17`: `n < d` doubles `n` and lowers the exponent. -/
def tail17 (xa xb sg n d : BitVec 64) : BitVec 64 :=
  if n < d then tail18 xa (xb + 0x800000#64) sg (n <<< 1) d else tail18 xa xb sg n d

/-! ## Normalizing a subnormal significand -/

/-- The last step of the binary search: below `2^23`, shift by one. -/
def norm1 (m x : BitVec 64) : BitVec 64 × BitVec 64 :=
  if 0x7fffff#64 < m then (m, x) else (m <<< 1, x + 0xffffffffff800000#64)

def norm2 (m x : BitVec 64) : BitVec 64 × BitVec 64 :=
  if 0x3fffff#64 < m then norm1 m x else norm1 (m <<< 2) (x + 0xffffffffff000000#64)

def norm4 (m x : BitVec 64) : BitVec 64 × BitVec 64 :=
  if 0xfffff#64 < m then norm2 m x else norm2 (m <<< 4) (x + 0xfffffffffe000000#64)

/-- From an 8-bit start (`m ≥ 2^8`): the bytecode starts the exponent at `0`. -/
def norm8 (m : BitVec 64) : BitVec 64 × BitVec 64 :=
  if 0xffff#64 < m then norm4 m 0#64 else norm4 (m <<< 8) 0xfffffffffc000000#64

/-- The whole search on a subnormal significand `m` (`0 < m < 2^23`): the normalized
significand `m << k` in `[2^23, 2^24)` and `-(k << 23)`. -/
def norm16 (m : BitVec 64) : BitVec 64 × BitVec 64 :=
  if 0xff#64 < m then norm8 m else norm4 (m <<< 16) 0xfffffffff8000000#64

/-! ## The cold path -/

/-- The results with a zero, infinite or NaN operand (`aa`, `ba`: the magnitudes),
in the bytecode's order of tests. -/
def special (aa ba sg : BitVec 64) : BitVec 64 :=
  if aa + 0xffffffff80800000#64 < 0xffffffff80800001#64 then
    -- `a` is zero, infinite or NaN
    if 0x7f800000#64 < aa then 0x7fc00000#64
    else if 0x7f800000#64 < ba then 0x7fc00000#64
    else if aa = 0x7f800000#64 then
      (if ba = 0x7f800000#64 then 0x7fc00000#64 else sg ||| 0x7f800000#64)
    else if ba = 0x7f800000#64 then sg
    else if aa ≠ 0#64 then sg ||| 0x7f800000#64
    else if ba = 0#64 then 0x7fc00000#64
    else sg
  else
    -- `b` is zero, infinite or NaN
    if 0x7f800000#64 < ba then 0x7fc00000#64
    else if ba = 0x7f800000#64 then sg
    else sg ||| 0x7f800000#64

/-- From slot `e + 111`: `a` normalized (`n`, `xa`), `b` normalized if it is subnormal
(`ba` its magnitude, `d` its significand, `xb` its exponent). -/
def restB (xa n xb d ba sg : BitVec 64) : BitVec 64 :=
  if ba < 0x800000#64 then
    let p := norm16 ba
    tail17 xa p.2 sg n p.1
  else tail17 xa xb sg n d

/-- From slot `e + 82`: both operands finite and nonzero; `a` normalized if it is
subnormal (`aa` its magnitude). -/
def restA (xa n xb d aa ba sg : BitVec 64) : BitVec 64 :=
  if aa < 0x800000#64 then
    let p := norm16 aa
    restB p.2 p.1 xb d ba sg
  else restB xa n xb d ba sg

/-- A zero, subnormal, infinite or NaN operand (slot `e + 57`). -/
def cold (xa xb sg n d : BitVec 64) : BitVec 64 :=
  let aa := xa + n
  let ba := xb + d
  if aa + 0xffffffff80800000#64 < 0xffffffff80800001#64 ∨
      ba + 0xffffffff80800000#64 < 0xffffffff80800001#64 then special aa ba sg
  else restA xa n xb d aa ba sg

/-- The bytecode of `__divsf3`. -/
def divsf3Impl (a b : BitVec 64) : BitVec 64 :=
  if 0x7effffff#64 < ex a ∨ 0x7effffff#64 < ex b then cold (ex a) (ex b) (sgn a b) (sig a) (sig b)
  else tail17 (ex a) (ex b) (sgn a b) (sig a) (sig b)

end Builtins.Float.Divsf3
