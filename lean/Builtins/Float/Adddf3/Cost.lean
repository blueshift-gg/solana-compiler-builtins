import Builtins.Float.Adddf3.Impl

/-!
# `__adddf3`: the CUs, stage by stage

The variants of the layer-1 annotation (`Builtins/Float/Adddf3/Annot.lean`) are these
functions: for each stage of the transcription (`Builtins/Float/Adddf3/Impl.lean`), the
CUs the bytecode still takes from the cut point where that stage starts, through its
`exit`, as a function of the same arguments. Each one is written after its stage, with
the same `let`s and the same `if`s, and adds the CUs of the instructions the bytecode
runs on each branch before the next cut point (counted on the disassembly; the counts
include the `exit`). Where two paths of the bytecode lead to the same branch of the
stage, the cost is the larger one (the sticky bit of a shift, the order test of the swap
and the unreachable zero significand in `normalize_f64`, which are not `if`s of the
transcription), so the costs are upper bounds that are exact up to 1 or 2 CUs on those
paths.

* `packCost` (from `e + 278`): 12 CUs when rounding up, 15 on an exact tie (`result & 1`
  is computed and added), 13 otherwise.
* `roundPackCost` (from `e + 252`): 8 to the `exit` of an overflow, 19 more (the shift
  with a sticky bit) when the result is subnormal, 7 otherwise.
* `subCost` (from `e + 196`): 4 on a zero difference, 51 with the renormalization
  (`leading_zeros`), 6 otherwise.
* `alignedCost` (from `e + 150`): 3 to `e + 196` for a difference; 13 on a carry, 8
  otherwise.
* `normalizedCost` (from `e + 142`): the alignment, 23 for a shift below 64, 11 at 64 or
  more, 7 with none.
* `bCost` (from `e + 87`): 50 to normalize a subnormal `b`, 2 otherwise.
* `orderedCost` (from `e + 22`): 58 to normalize a subnormal `a`, 11 otherwise.
* `finiteCost` (from `e + 17`): 3 when the operands are swapped (`|a| < |b|`), 5
  otherwise.

`Builtins/Float/Adddf3/CostBound.lean` bounds `finiteCost` by 222 on finite nonzero
operands, so that the whole function takes at most `14 + 222 = 236` CUs, and by 220 when
`|a| < |b|` (`finiteCost_le_swap`), which `fdim` uses (`Builtins/Float/Adddf3/Swap.lean`).
-/

namespace Builtins.Float.Adddf3

/-- The CUs of `pack` (from `e + 278`). -/
def packCost (aSig : BitVec 64) : Nat :=
  let roundGuardSticky := aSig &&& 7#64
  if 4#64 < roundGuardSticky then 12
  else if roundGuardSticky = 4#64 then 15
  else 13

/-- The CUs of `roundPack` (from `e + 252`). -/
def roundPackCost (aExp aSig : BitVec 64) : Nat :=
  if (2046#64).slt aExp then 8
  else if aExp.slt 1#64 then
    let shift := 1#64 - aExp
    let sticky : BitVec 64 := if aSig <<< ((64#64 - shift).toNat % 64) ≠ 0 then 1 else 0
    19 + packCost ((aSig >>> (shift.toNat % 64)) ||| sticky)
  else 7 + packCost aSig

/-- The CUs of `addAligned`'s difference (from `e + 196`). -/
def subCost (aExp aSig bSig : BitVec 64) : Nat :=
  let aSig := aSig - bSig
  if aSig = 0 then 4
  else if aSig < implicitBit <<< 3 then
    let shift := clz64 aSig - 8#64
    51 + roundPackCost (aExp - shift) (aSig <<< (shift.toNat % 64))
  else 6 + roundPackCost aExp aSig

/-- The CUs of `addAligned` (from `e + 150`). -/
def alignedCost (subtraction : Bool) (aExp aSig bSig : BitVec 64) : Nat :=
  if subtraction then 3 + subCost aExp aSig bSig
  else
    let aSig := aSig + bSig
    if aSig &&& implicitBit <<< 4 ≠ 0 then
      let sticky := aSig &&& 1#64
      13 + roundPackCost (aExp + 1#64) (aSig >>> 1 ||| sticky)
    else 8 + roundPackCost aExp aSig

/-- The CUs of the alignment (from `e + 142` to `e + 150`). -/
def alignCost (align : BitVec 64) : Nat :=
  if align ≠ 0 then (if align < 64#64 then 23 else 11) else 7

/-- The CUs of `addNormalized` (from `e + 142`). -/
def normalizedCost (subtraction : Bool) (aExp aSig bExp bSig : BitVec 64) : Nat :=
  let aSig := (aSig ||| implicitBit) <<< 3
  let bSig := (bSig ||| implicitBit) <<< 3
  let align := aExp - bExp
  alignCost align + alignedCost subtraction aExp aSig (alignSig align bSig)

/-- The CUs of `addB` (from `e + 87`). -/
def bCost (aRep bRep aExp aSig bExp bSig : BitVec 64) : Nat :=
  let bExp' := if bExp = 0 then normalizeExp bSig else bExp
  let bSig' := if bExp = 0 then normalizeSig bSig else bSig
  (if bExp = 0 then 50 else 2) +
    normalizedCost ((aRep ^^^ bRep) &&& signBit != 0) aExp aSig bExp' bSig'

/-- The CUs of `addOrdered` (from `e + 22`). -/
def orderedCost (aRep bRep : BitVec 64) : Nat :=
  let aExp := aRep >>> 52 &&& 0x7ff#64
  let bExp := bRep >>> 52 &&& 0x7ff#64
  let aSig := aRep &&& sigMask
  let bSig := bRep &&& sigMask
  let aExp' := if aExp = 0 then normalizeExp aSig else aExp
  let aSig' := if aExp = 0 then normalizeSig aSig else aSig
  (if aExp = 0 then 58 else 11) + bCost aRep bRep aExp' aSig' bExp bSig

/-- The CUs of `addFinite` (from `e + 17`): the swap's order test takes 3 CUs when it
swaps (both of its jumps taken) and 5 when it does not. -/
def finiteCost (a b : BitVec 64) : Nat :=
  if a &&& absMask < b &&& absMask then 3 + orderedCost b a else 5 + orderedCost a b

end Builtins.Float.Adddf3
