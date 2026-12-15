import Ieee754.Binary64

/-!
# 128-bit integers to binary64

The conversions of the 128-bit integers to binary64, on top of `Ieee754.Binary64`
(`roundExact`):

* `ofNat128`: `u128 → f64` (`__floatuntidf`), round to nearest, ties to even, `0 ↦ +0`.
* `ofInt128`: `i128 → f64` (`__floattidf`), of the two's complement `i`; `i128::MIN`'s
  magnitude is `2^127`.

Every `u128` is below `2^128`, far from binary64's overflow threshold, so both are always
finite. `lake exe ieee-check` compares them with the host (`ofNat128`, `ofInt128` there).
-/

namespace Ieee754.Binary64

/-- `u128 → f64`, round to nearest, ties to even (`__floatuntidf`). -/
def ofNat128 (u : BitVec 128) : Bits := roundExact false u.toNat 0

/-- `i128 → f64` (the two's complement `i`), round to nearest, ties to even
(`__floattidf`). -/
def ofInt128 (i : BitVec 128) : Bits := roundExact (decide (i.toInt < 0)) i.toInt.natAbs 0

end Ieee754.Binary64
