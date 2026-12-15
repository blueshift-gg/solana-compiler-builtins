import Ieee754.Binary64.RoundToInt

/-!
# The results of the f64 round-to-integer libcalls, in terms of the reference model

What the specs of `floor`, `ceil`, `trunc`, `round` and `rint` say the result is
(definitions only; a spec module may import this one): the model's `roundToIntegral`
(`Ieee754/Binary64/RoundToInt.lean`) in the libcall's direction, except on a NaN
operand, which comes back unchanged, bit for bit.

That NaN clause pins more than IEEE 754 does (a NaN result, quieted if the operand was
signaling): the libcalls return the operand itself, payload, sign and signaling bit
included, which is free (`|x| ≥ 2^52`, the infinities and NaN all take the same
"return the operand" path) and deterministic, so the spec states it.
-/

namespace Builtins.Float

open Ieee754.Binary64

/-- `f x`, except that a NaN `x` is returned unchanged. -/
def keepNaN (f : Bits → Bits) (x : Bits) : Bits := if isNaN x then x else f x

end Builtins.Float
