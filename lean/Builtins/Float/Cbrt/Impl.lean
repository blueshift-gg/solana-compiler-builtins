import Sbpf.Triple

/-!
# `cbrt`: the transcription of the bytecode

`cbrtImpl` transcribes the bytecode of `cbrt` (`src/float/cbrt.rs`) in `BitVec 64`, stage by
stage, as the layer-1 proof (`Builtins/Float/Cbrt/Layer1.lean`) reads it. `x` is the argument
register (the `f64`'s bits):

* `m = x & (2^52 - 1)`, `E = (x >> 52) & 0x7ff`;
* a normal operand (`E - 1 < 2046`): `q = ((E + 2043)·0x5556) >> 16`, which is `(E + 2043) / 3`,
  and `w = (m | 2^52) << ((E + 2043 - 3q) & 0xffff)`, the shift `E mod 3`;
* a subnormal one: `cbrtNorm m`, `w = m << 1` shifted up by 48 (`m < 2^6`, then straight to
  the last test), else by 24, 12, 6 and 3 into `[2^52, 2^55)`, and `q = 681` minus 16, 8, 4,
  2 and 1;
* `cbrtTail w q x`, from the join `e + 32`: the seed and three Newton steps on `w >> 13`
  (`cbrtNewton`; the divisions by 3 are multiplications by `0xaaaaaaab`, shifted down by
  33), the step at full width and its correction (`A`, `R`), the quotients `P` and `B`, and
  the sign of `W - G³`, under the sign and the exponent field `q`;
* the special operands: `x` itself (`±0`, `±∞`) or quieted (NaN).
-/

namespace Builtins.Float

/-- `y / 3` for `y < 2^32`, as the bytecode computes it. -/
def cbrtDiv3 (y : BitVec 64) : BitVec 64 := (y * 0xaaaaaaab#64) >>> 33

/-- A Newton step `(2y + v / y²) / 3`. -/
def cbrtStep64 (v y : BitVec 64) : BitVec 64 := cbrtDiv3 ((y <<< 1) + v / (y * y))

/-- The seed `w / (3·12288²·2^13) + 8192` and three Newton steps on `v = w >> 13`. -/
def cbrtNewton (w : BitVec 64) : BitVec 64 :=
  cbrtStep64 (w >>> 13) (cbrtStep64 (w >>> 13) (cbrtStep64 (w >>> 13)
    (w / 0x36000000000#64 + 0x2000#64)))

/-- The step at full width from `cbrtNewton w`: `⌊∛(w·2^20)⌋` or one more. -/
def cbrtZ (w : BitVec 64) : BitVec 64 :=
  cbrtDiv3 ((cbrtNewton w <<< 12) + (w >>> 2) / (cbrtNewton w * cbrtNewton w))

/-- `A = ⌊∛n⌋` from `z` (`n = w·2^20`): `z` less one if `n - z³` is negative. -/
def cbrtA1 (n z : BitVec 64) : BitVec 64 := (n - z * z * z).sshiftRight 63 + z

/-- `P = (R / A + 3A² - 4) >> 17`, `R = n - A³`. -/
def cbrtP1 (n z : BitVec 64) : BitVec 64 :=
  let A := cbrtA1 n z
  ((n - A * A * A) / A + A * A * 3#64 + 0xfffffffffffffffc#64) >>> 17

/-- The tail from `e + 98`: `top` the sign and exponent field, `R` the remainder, `P` the
divisor, `A` and `a2 = A²`. `t = B | 1` with `B = (R·2^12) / P`, the carries `d1`, `d2`,
`d3` and `c3`, and the sign of `c3 - d3`. -/
def cbrtTail2 (top R P A a2 : BitVec 64) : BitVec 64 :=
  let t := ((R <<< 12) / P) ||| 1#64
  let t2 := t * t
  let tl := t2 &&& 0x1fffffff#64
  let th := t2 >>> 29
  let d1 := (tl * t + 0x1fffffff#64) >>> 29
  let d2 := (th * t + d1 + tl * A * 3#64 + 0x1fffffff#64) >>> 29
  let d3 := (d2 + ((a2 &&& 0x1fffffff#64) * t + A * th) * 3#64 + 0x1fffffff#64) >>> 29
  let c3 := t * (a2 >>> 29) * 0xfffffffffffffffd#64 + R
  top + ((t + (A <<< 29) + 1#64) >>> 1) + (c3 - d3).sshiftRight 63

/-- The tail from `e + 79`: `n = w·2^20`, `z = cbrtZ w`, `top` the sign and exponent field. -/
def cbrtTail1 (n z top : BitVec 64) : BitVec 64 :=
  let A := cbrtA1 n z
  let a2 := A * A
  cbrtTail2 top (n - a2 * A) (((n - a2 * A) / A + a2 * 3#64 + 0xfffffffffffffffc#64) >>> 17) A a2

/-- The tail from the join `e + 32`: `w` the scaled significand, `q` the exponent field less
one, `x` the argument register (for its sign). -/
def cbrtTail (w q x : BitVec 64) : BitVec 64 :=
  cbrtTail1 (w <<< 20) (cbrtZ w) ((q <<< 52) ||| (x &&& 0x8000000000000000#64))

/-- The last step of the subnormal normalization: `w < 2^52` shifts up by 3. -/
def cbrtNorm5 (p : BitVec 64 × BitVec 64) : BitVec 64 × BitVec 64 :=
  if p.1 ≤ 0xfffffffffffff#64 then (p.1 <<< 3, p.2 + 0xffffffffffffffff#64) else p

/-- The subnormal normalization (`e + 14 .. e + 18`, `e + 148 .. e + 170`): `m << 1`
(`0 < m < 2^52`) shifted up by a multiple of 3 into `[2^52, 2^55)`, and `681` minus a third
of that shift. -/
def cbrtNorm (m : BitVec 64) : BitVec 64 × BitVec 64 :=
  if m ≤ 0x3f#64 then cbrtNorm5 (m <<< 49, 0x299#64)
  else
    let p : BitVec 64 × BitVec 64 :=
      if m ≤ 0x3fffffff#64 then (m <<< 25, 0x2a1#64) else (m <<< 1, 0x2a9#64)
    let p : BitVec 64 × BitVec 64 :=
      if p.1 ≤ 0x7ffffffffff#64 then (p.1 <<< 12, p.2 + 0xfffffffffffffffc#64) else p
    let p : BitVec 64 × BitVec 64 :=
      if p.1 ≤ 0x1ffffffffffff#64 then (p.1 <<< 6, p.2 + 0xfffffffffffffffe#64) else p
    cbrtNorm5 p

/-- The normal operand's shift `E + 2043 - 3q = E mod 3`, as `simp` reads the bytecode's
arithmetic on `E = (x >> 52) & 0x7ff` (`Builtins/Float/Cbrt/Norm.lean`). -/
def cbrtShift (x : BitVec 64) : Nat :=
  (((((x.toNat >>> 52 &&& 2047) + 2043) * 21846 % 18446744073709551616) >>> 16 * 18446744073709551613 %
      18446744073709551616 + ((x.toNat >>> 52 &&& 2047) + 2043) % 18446744073709551616) % 64)

/-- The normal operand's exponent field less one, `q = (E + 2043) / 3`, by multiplication. -/
def cbrtQ (x : BitVec 64) : BitVec 64 := (((x >>> 52 &&& 2047#64) + 2043#64) * 21846#64) >>> 16

/-- The normal operand's scaled significand `(m | 2^52) << (E mod 3)`. -/
def cbrtW (x : BitVec 64) : BitVec 64 :=
  (x &&& 4503599627370495#64 ||| 4503599627370496#64) <<< cbrtShift x

/-- The bytecode of `cbrt` on the argument register `x`. -/
def cbrtImpl (x : BitVec 64) : BitVec 64 :=
  if (x >>> 52 &&& 2047#64) + 0xffffffffffffffff#64 < 0x7fe#64 then
    cbrtTail (cbrtW x) (cbrtQ x) x
  else if x &&& 4503599627370495#64 ≠ 0#64 ∧ x >>> 52 &&& 2047#64 = 0#64 then
    cbrtTail (cbrtNorm (x &&& 4503599627370495#64)).1 (cbrtNorm (x &&& 4503599627370495#64)).2 x
  else if x &&& 4503599627370495#64 = 0#64 then x
  else x ||| 0x8000000000000#64

end Builtins.Float
