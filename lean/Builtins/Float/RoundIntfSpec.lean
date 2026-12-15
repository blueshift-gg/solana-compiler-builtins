import Ieee754.Binary32.RoundToInt
import Builtins.Float.CmpSfSpec

/-!
# The results of the f32 round-to-integer libcalls, in terms of the reference model

What the specs of `floorf`, `ceilf`, `truncf`, `roundf` and `rintf` say the result is
(definitions only; a spec module may import this one): the model's binary32
`roundToIntegral` (`Ieee754/Binary32/RoundToInt.lean`) in the libcall's direction, of
the f32 in the low half of the argument register (`f32Arg`), except on a NaN operand,
which comes back unchanged, bit for bit: the f64 libcalls' choice (`keepNaN`,
`RoundIntSpec.lean`), free here too (`|x| ≥ 2^23`, the infinities and NaN all take the
same "return the operand" path).

The result is zero-extended into `r0` (`roundfResult`): LLVM's callers take a softened
`float` libcall result as `zeroext` and use the register unmasked, as for
`__truncdfsf2`.
-/

namespace Builtins.Float

open Ieee754

/-- `f x`, except that a NaN `x` is returned unchanged (binary32). -/
def keepNaN32 (f : Binary32.Bits → Binary32.Bits) (x : Binary32.Bits) : Binary32.Bits :=
  if Binary32.isNaN x then x else f x

/-- The `r0` of an f32 round-to-integer libcall with `f` the model function and `r1` the
argument register: `keepNaN32 f` of its low half, zero-extended. -/
def roundfResult (f : Binary32.Bits → Binary32.Bits) (r1 : BitVec 64) : BitVec 64 :=
  (keepNaN32 f (f32Arg r1)).setWidth 64

end Builtins.Float
