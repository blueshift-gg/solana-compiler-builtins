import Ieee754.Binary32
import Ieee754.Binary32.QNaN

/-!
# IEEE-754 binary32: minimum and maximum

The binary32 twins of `Ieee754/Binary64/MinMax.lean`, the operations of `fminimum_numf`,
`fmaximum_numf`, `fminimumf` and `fmaximumf`, on top of the reference model
(`Ieee754.Binary32`):

* `minimumNumber`, `maximumNumber`: IEEE 754-2019 §9.6 `minimumNumber` /
  `maximumNumber` (C23 `fminimum_numf` / `fmaximum_numf`, LLVM `llvm.minimumnum.f32` /
  `llvm.maximumnum.f32`): the lesser (greater) operand; a NaN operand is ignored unless
  both are NaN, which gives a NaN.
* `minimum`, `maximum`: IEEE 754-2019 §9.6 `minimum` / `maximum` (C23 `fminimumf` /
  `fmaximumf`, LLVM `llvm.minimum.f32` / `llvm.maximum.f32`): the lesser (greater)
  operand, NaN if either operand is NaN.

The semantic choices are the binary64 ones: all four order `-0` below `+0` (`ltMinMax`,
the strict IEEE reading, which every caller may rely on; a call carrying `nsz`, as
Rust's `f32::min`/`max` do, merely allows a caller not to care); a non-NaN result is one
of the operands, bit for bit; a NaN result is the canonical `nanBits`, and the builtin
specs accept any quiet NaN there (`AgreesQNaN`, `Ieee754/Binary32/QNaN.lean`), as IEEE
754-2019 (§6.2, §9.6) and LLVM's LangRef promise a quiet NaN but no payload.

`lake exe ieee-check` compares the four operations with the host's `Float32`
comparisons.
-/

namespace Ieee754.Binary32

/-- `a < b` in the order of IEEE 754-2019's minimum and maximum operations (§9.6): the
numeric order `lt`, and `-0 < +0`. False if either operand is NaN. -/
def ltMinMax (a b : Bits) : Bool := lt a b || (eq a b && sign a && !sign b)

/-- IEEE 754-2019 `minimumNumber` (`fminimum_numf`): the lesser operand (`-0 < +0`); a
NaN operand is ignored unless both are NaN. -/
def minimumNumber (a b : Bits) : Bits :=
  if isNaN a then (if isNaN b then nanBits else b)
  else if isNaN b then a
  else if ltMinMax b a then b else a

/-- IEEE 754-2019 `maximumNumber` (`fmaximum_numf`): the greater operand (`-0 < +0`); a
NaN operand is ignored unless both are NaN. -/
def maximumNumber (a b : Bits) : Bits :=
  if isNaN a then (if isNaN b then nanBits else b)
  else if isNaN b then a
  else if ltMinMax a b then b else a

/-- IEEE 754-2019 `minimum` (`fminimumf`): the lesser operand (`-0 < +0`); NaN if either
operand is NaN. -/
def minimum (a b : Bits) : Bits :=
  if isNaN a || isNaN b then nanBits
  else if ltMinMax b a then b else a

/-- IEEE 754-2019 `maximum` (`fmaximumf`): the greater operand (`-0 < +0`); NaN if either
operand is NaN. -/
def maximum (a b : Bits) : Bits :=
  if isNaN a || isNaN b then nanBits
  else if ltMinMax a b then b else a

end Ieee754.Binary32
