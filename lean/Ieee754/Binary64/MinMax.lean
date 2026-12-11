import Ieee754.Binary64

/-!
# IEEE-754 binary64: minimum, maximum and the positive difference

The operations of `fminimum_num`, `fmaximum_num`, `fminimum`, `fmaximum` and `fdim`, on
top of the reference model (`Ieee754.Binary64`):

* `minimumNumber`, `maximumNumber`: IEEE 754-2019 §9.6 `minimumNumber` /
  `maximumNumber` (C23 `fminimum_num` / `fmaximum_num`, LLVM `llvm.minimumnum` /
  `llvm.maximumnum`): the lesser (greater) operand; a NaN operand is ignored unless
  both are NaN, which gives a NaN.
* `minimum`, `maximum`: IEEE 754-2019 §9.6 `minimum` / `maximum` (C23 `fminimum` /
  `fmaximum`, LLVM `llvm.minimum` / `llvm.maximum`): the lesser (greater) operand, NaN
  if either operand is NaN.
* `fdim`: C's `fdim` (Rust's deprecated `abs_sub`): `a - b` (`sub`, rounded) if `a > b`,
  `+0` if `a ≤ b`, NaN if either operand is NaN.

All four min/max operations order `-0` below `+0` (`ltMinMax`). IEEE 754-2019 and C23
require it; LLVM's LangRef does too for `llvm.minimumnum`/`llvm.minimum` and their
`max` twins, and a call that carries `nsz` (Rust's `f64::min`/`max`, which document that
either zero may come back) merely allows a caller not to care. So the model is the
strict reading, which every caller may rely on. A non-NaN result is one of the operands,
bit for bit (two operands that are equal and not ordered by `ltMinMax` have the same
bits). A NaN result is the canonical `nanBits`; the builtin specs accept any quiet NaN
there (`AgreesQNaN`): IEEE 754-2019 (§6.2, §9.6) gives a quiet NaN for a signaling NaN
operand, and LLVM's LangRef states `llvm.minimumnum`'s NaN result as a quiet NaN, so a
caller may rely on the quiet bit, but not on a payload.
-/

namespace Ieee754.Binary64

/-- `a < b` in the order of IEEE 754-2019's minimum and maximum operations (§9.6): the
numeric order `lt`, and `-0 < +0`. False if either operand is NaN. -/
def ltMinMax (a b : Bits) : Bool := lt a b || (eq a b && sign a && !sign b)

/-- IEEE 754-2019 `minimumNumber` (`fminimum_num`): the lesser operand (`-0 < +0`); a
NaN operand is ignored unless both are NaN. -/
def minimumNumber (a b : Bits) : Bits :=
  if isNaN a then (if isNaN b then nanBits else b)
  else if isNaN b then a
  else if ltMinMax b a then b else a

/-- IEEE 754-2019 `maximumNumber` (`fmaximum_num`): the greater operand (`-0 < +0`); a
NaN operand is ignored unless both are NaN. -/
def maximumNumber (a b : Bits) : Bits :=
  if isNaN a then (if isNaN b then nanBits else b)
  else if isNaN b then a
  else if ltMinMax a b then b else a

/-- IEEE 754-2019 `minimum` (`fminimum`): the lesser operand (`-0 < +0`); NaN if either
operand is NaN. -/
def minimum (a b : Bits) : Bits :=
  if isNaN a || isNaN b then nanBits
  else if ltMinMax b a then b else a

/-- IEEE 754-2019 `maximum` (`fmaximum`): the greater operand (`-0 < +0`); NaN if either
operand is NaN. -/
def maximum (a b : Bits) : Bits :=
  if isNaN a || isNaN b then nanBits
  else if ltMinMax a b then b else a

/-- C's `fdim`: `a - b` if `a > b`, `+0` if `a ≤ b`, NaN if either operand is NaN. -/
def fdim (a b : Bits) : Bits :=
  if isNaN a || isNaN b then nanBits
  else if gt a b then sub a b else zeroBits false

/-! ## Agreement up to quiet NaNs -/

/-- `r` is a quiet NaN: the bits below the sign are at least `0x7ff8000000000000` (all
exponent bits and the quiet bit, bit 51, set). -/
def isQuietNaN (r : Bits) : Bool := decide (0x7ff8000000000000 ≤ r.toNat % 2 ^ 63)

/-- `r` is the model's result `expected`, except that where `expected` is a NaN, `r` is
any quiet NaN (`AgreesNaN` with the quiet bit). -/
def AgreesQNaN (expected r : Bits) : Prop :=
  if isNaN expected then isQuietNaN r = true else r = expected

instance (expected r : Bits) : Decidable (AgreesQNaN expected r) := by
  unfold AgreesQNaN; infer_instance

end Ieee754.Binary64
