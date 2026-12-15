import Ieee754.Binary32

/-!
# IEEE-754 binary32: agreement up to quiet NaNs

`AgreesQNaN expected r`: `r` is the model's result `expected`, except that where
`expected` is a NaN, `r` may be any quiet NaN (IEEE 754-2019 §6.2: an operation that
signals no exception and returns a NaN returns a quiet one; the payload is not specified;
LLVM's LangRef promises the same). `AgreesNaN` (in `Ieee754.Binary32`) accepts a signaling
NaN too. The binary32 twin of `Binary64.AgreesQNaN` (`Ieee754/Binary64/MinMax.lean`),
used by the specs of `fminimum_numf`, `fmaximum_numf`, `fminimumf`, `fmaximumf`
(through `Ieee754/Binary32/MinMax.lean`), `sqrtf`, `__addsf3`, `__subsf3`, `__mulsf3`,
`cbrtf` and `fmaf`.
-/

namespace Ieee754.Binary32

/-- `r` is a quiet NaN: the bits below the sign are at least `0x7fc00000` (all exponent
bits and the quiet bit, bit 22, set). -/
def isQuietNaN (r : Bits) : Bool := decide (0x7fc00000 ≤ r.toNat % 2 ^ 31)

/-- `r` is the model's result `expected`, except that where `expected` is a NaN, `r` is
any quiet NaN (`AgreesNaN` with the quiet bit). -/
def AgreesQNaN (expected r : Bits) : Prop :=
  if isNaN expected then isQuietNaN r = true else r = expected

instance (expected r : Bits) : Decidable (AgreesQNaN expected r) := by
  unfold AgreesQNaN; infer_instance

end Ieee754.Binary32
