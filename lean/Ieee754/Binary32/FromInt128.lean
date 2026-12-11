import Ieee754.Binary32

/-!
# 128-bit integers to binary32

The conversions of the 128-bit integers to binary32, on top of `Ieee754.Binary32`
(`roundExact`):

* `ofNat128`: `u128 → f32` (`__floatuntisf`), round to nearest, ties to even, `0 ↦ +0`.
* `ofInt128`: `i128 → f32` (`__floattisf`), of the two's complement `i`; `i128::MIN`'s
  magnitude is `2^127`.

Unlike the narrower conversions these can overflow: binary32's largest finite value is
`2^128 - 2^104`, so a `u128` from `2^128 - 2^103` (the midpoint to `2^128`, a tie that
rounds to the even `2^128`) up rounds to `+∞` (`roundExact`'s carry into the exponent
field `255`), as Rust's `u128 as f32` does. An `i128`'s magnitude is at most `2^127`, so
`ofInt128` is always finite. `lake exe ieee-check` compares both with the host.
-/

namespace Ieee754.Binary32

/-- `u128 → f32`, round to nearest, ties to even (`__floatuntisf`); `+∞` from
`2^128 - 2^103`. -/
def ofNat128 (u : BitVec 128) : Bits := roundExact false u.toNat 0

/-- `i128 → f32` (the two's complement `i`), round to nearest, ties to even
(`__floattisf`). -/
def ofInt128 (i : BitVec 128) : Bits := roundExact (decide (i.toInt < 0)) i.toInt.natAbs 0

end Ieee754.Binary32
