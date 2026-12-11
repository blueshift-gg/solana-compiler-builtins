import Ieee754.Binary32
import Ieee754.Binary32.QNaN
import Ieee754.Binary64.Fma

/-!
# IEEE-754 binary32: fused multiply-add

The binary32 twin of `Ieee754/Binary64/Fma.lean`: `fma a b c` is IEEE 754-2019
`fusedMultiplyAdd` (§5.4.1) rounding to nearest, ties to even, `a · b + c` computed
exactly (`Binary64.mulValue`, format-free) and rounded once (`roundExact`). It is C's
`fmaf` and Rust's `f32::mul_add`. The special cases are `Binary64.fma`'s.

The `fmaf` spec accepts any quiet NaN where the model is NaN (`AgreesQNaN`,
`Ieee754/Binary32/QNaN.lean`).

`lake exe ieee-check` compares `fma` with the host's `fmaf`.
-/

namespace Ieee754.Binary32

open Ieee754.Binary64 (Value signed mulValue)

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

end Ieee754.Binary32
