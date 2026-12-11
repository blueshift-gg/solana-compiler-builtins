import Builtins.Float.Divdf3.Impl

/-!
# `__divdf3`: the exact cost of every input

`divdf3CostOf a b` is the number of CUs the shipped bytecode of `__divdf3` uses on the
operands `a = r1`, `b = r2` (one per executed instruction, `lddw` included, the `exit`
included), proved in `Builtins/Float/Divdf3/Exact.lean` (`divdf3_cu_exact`). It follows the
stages of the transcription `divdf3Impl` (`Builtins/Float/Divdf3/Impl.lean`), each `if` the
same test as there, and charges each stage the instructions of the bytecode's path through
it (slots relative to the entry `e`, as in `Builtins/Float/Divdf3/Annot.lean`):

* the special cases (`divdf3SpecialCost`): 9 to 25 CUs to a NaN, infinity or zero return,
  else 20 to `e + 50`;
* normalizing `a` (`divdf3NormACost`): 9 (normal), 18 (zero significand: never, the
  special cases took it) or 57 (subnormal, the SWAR `leading_zeros`); `b`
  (`divdf3NormBCost`): 2, 11 or 50;
* the long division (`divdf3DivCost`): 30, plus 2 unless `numerator < denominator`, plus 2
  unless the correction fires;
* from `e + 203` (`divdf3RoundPackCost`): 10 to the `shift >= 64` return, else 2
  (`exponent > 0`) or 9 to `e + 212`, the rounding (`divdf3RoundCost`: 19 below halfway,
  20 above, 22 to 25 at halfway) and the packing (`divdf3PackCost`: 9 to the overflow
  return, 12 for a normal result, 13 for a subnormal one).
-/

namespace Builtins.Float.Divdf3

/-- The special cases' cost, following `specialCase`: the CUs to each early return
(through the `exit`), and 20 to `e + 50` when there is none. -/
def divdf3SpecialCost (a b : BitVec 64) : Nat :=
  if infRep < a &&& absMask then 9
  else if infRep < b &&& absMask then 13
  else if a &&& absMask = infRep then (if b &&& absMask = infRep then 18 else 21)
  else if b &&& absMask = infRep then 19
  else if a &&& absMask = 0#64 then (if b &&& absMask = 0#64 then 22 else 24)
  else if b &&& absMask = 0#64 then 25
  else 20

/-- `e + 50` to `e + 113`: `a`'s exponent field, and its normalization when it is `0`. -/
def divdf3NormACost (a : BitVec 64) : Nat :=
  if expField a = 0#64 then (if a &&& sigMask = 0#64 then 18 else 57) else 9

/-- `e + 113` to `e + 168`: `b`'s exponent field, and its normalization when it is `0`. -/
def divdf3NormBCost (b : BitVec 64) : Nat :=
  if expField b = 0#64 then (if b &&& sigMask = 0#64 then 11 else 50) else 2

/-- `e + 168` to `e + 203`: the long division, 2 CUs more unless `numerator <
denominator`, and 2 more unless the correction fires. -/
def divdf3DivCost (a b : BitVec 64) : Nat :=
  30 + (if withImplicit (normSig a) < withImplicit (normSig b) then 0 else 2) +
    (if denom b ≤ remainder0 (numer a b) (denom b) then 0 else 2)

/-- `e + 212` to `e + 231`, following `roundedSig`: 20 CUs above halfway, 19 below; at
halfway 22 with a nonzero remainder, else 25 (odd, the increment) or 23. -/
def divdf3RoundCost (e Q R : BitVec 64) : Nat :=
  let shift := zext32 (rawShift e)
  let significand := lshr Q shift
  let discarded := Q &&& (shl 0xffffffffffffffff#64 shift ^^^ 0xffffffffffffffff#64)
  let halfway := shl 1#64 (zext32 (rawShift e + 0xffffffffffffffff#64))
  if halfway < discarded then 20
  else if discarded = halfway then
    (if R ≠ 0#64 then 22 else if significand &&& 1#64 ≠ 0#64 then 25 else 23)
  else 19

/-- From `e + 231` (through the `exit`): 9 to the overflow return, else 12 (normal result)
or 13. -/
def divdf3PackCost (e : BitVec 64) : Nat :=
  if (0x7fe#64).slt (sext32 e) then 9 else if (0#64).slt (sext32 e) then 12 else 13

/-- From `e + 203` (through the `exit`), following `roundPack`: 10 to the `shift >= 64`
return, else to `e + 212` (2 if `exponent > 0`, else 9), the rounding and the packing. -/
def divdf3RoundPackCost (e Q R : BitVec 64) : Nat :=
  if 63#64 < zext32 (rawShift e) then 10
  else (if (0#64).slt e then 2 else 9) + divdf3RoundCost e Q R + divdf3PackCost e

/-- The CUs `__divdf3` uses on `a`, `b` (`divdf3_cu_exact`). -/
@[irreducible] def divdf3CostOf (a b : BitVec 64) : Nat :=
  match specialCase a b with
  | some _ => divdf3SpecialCost a b
  | none =>
    divdf3SpecialCost a b + divdf3NormACost a + divdf3NormBCost b + divdf3DivCost a b +
      divdf3RoundPackCost (expo a b) (quotient (numer a b) (denom b))
        (remainder (numer a b) (denom b))

end Builtins.Float.Divdf3
