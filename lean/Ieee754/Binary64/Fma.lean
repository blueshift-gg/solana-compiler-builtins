import Ieee754.Binary64

/-!
# IEEE-754 binary64: fused multiply-add

`fma a b c` is IEEE 754-2019 `fusedMultiplyAdd` (§5.4.1) rounding to nearest, ties to
even: `a · b + c` computed exactly and rounded once. It is C's `fma` and Rust's
`f64::mul_add`.

* `mulValue`: the exact product of two decoded values, as a format-free `Value` whose
  significand is not bounded (`m_a · m_b`). `∞ · 0` is invalid (§7.2): `nan`.
* `fma`: the exact product plus `c`, as `add` adds (`Ieee754.Binary64`): a NaN operand or
  an invalid product gives NaN, even when `c` is a quiet NaN (§7.2 makes the invalid
  exception optional there; the result is a NaN either way); `∞ + (-∞)` is NaN; an
  infinite product or `c` gives that infinity; an exact zero sum is `+0`, except that two
  zeros of sign `-` give `-0` (§6.3); otherwise the exact sum is rounded once
  (`roundExact`), with overflow to infinity and gradual underflow. A zero product plus a
  finite nonzero `c` is `c` itself.

The NaN result is the canonical `nanBits`; the specs accept any (quiet) NaN there.
`lake exe ieee-check` compares it with the host's `fma`.
-/

namespace Ieee754.Binary64

/-- The exact product of two decoded values (format-free: the significand is the product
of the significands, unbounded). `nan` for a NaN operand and for `∞ · 0`. -/
def mulValue : Value → Value → Value
  | .nan, _ => .nan
  | _, .nan => .nan
  | .inf _, .zero _ => .nan
  | .zero _, .inf _ => .nan
  | .inf s, .inf t => .inf (s ^^ t)
  | .inf s, .finite t .. => .inf (s ^^ t)
  | .finite s .., .inf t => .inf (s ^^ t)
  | .zero s, .zero t => .zero (s ^^ t)
  | .zero s, .finite t .. => .zero (s ^^ t)
  | .finite s .., .zero t => .zero (s ^^ t)
  | .finite s ma ea, .finite t mb eb => .finite (s ^^ t) (ma * mb) (ea + eb)

/-- `a · b + c`, rounded once to nearest, ties to even. -/
def fma (a b c : Bits) : Bits :=
  match mulValue (decode a) (decode b), decode c with
  | .nan, _ => nanBits
  | _, .nan => nanBits
  | .inf s, .inf t => if s = t then infBits s else nanBits
  | .inf s, _ => infBits s
  | _, .inf _ => c
  | .zero s, .zero t => zeroBits (s && t)
  | .zero _, .finite .. => c
  | .finite s m e, .zero _ => roundExact s m e
  | .finite s ma ea, .finite t mb eb =>
    let e := min ea eb
    let z := signed s (ma * 2 ^ (ea - e).toNat) + signed t (mb * 2 ^ (eb - e).toNat)
    -- An exact zero sum is `+0` under round to nearest.
    if z = 0 then zeroBits false else roundExact (decide (z < 0)) z.natAbs e

end Ieee754.Binary64
