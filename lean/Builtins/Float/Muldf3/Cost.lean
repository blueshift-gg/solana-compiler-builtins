import Builtins.Float.Muldf3.Impl

/-!
# `__muldf3`: the exact cost of every input

`muldf3CostOf a b` is the number of CUs the shipped bytecode of `__muldf3` uses on the
operands `a = r1`, `b = r2` (one per executed instruction, `lddw` included, the `exit`
included), proved in `Builtins/Float/Muldf3/Exact.lean` (`muldf3_cu_exact`). It follows
the stages of the transcription `muldf3Impl` (`Builtins/Float/Muldf3/Impl.lean`), each
`if` of a stage the same test as there, and charges each stage the instructions of the
bytecode's path through it (slots relative to the entry `e`, as in
`Builtins/Float/Muldf3/Annot.lean`):

* the entry, `e .. e + 25`: 20 CUs to the special-case block `e + 77` when `a`'s exponent
  field is `0` or `0x7ff`, 24 to it when only `b`'s is, 24 to the join `e + 26` otherwise;
* the special-case block from `e + 77` (`muldf3SpecialCost`): 9 to 20 CUs to a NaN, infinity
  or zero return, else 22 (to `a`'s `leading_zeros`) or 23 (to `b`'s), and the
  normalizations (`muldf3ClzCost`: 2 for a zero significand, else 42 for `a`'s and 41 for
  `b`'s SWAR count; 8 more after each, 9 after `a`'s when `b` is normal), the operands of the
  product written out as `normB` gives them (so that no `if` sits inside a cost's argument);
* the product from `e + 26` (`muldf3CoreCost`): 44 CUs (top bit at 105) or 48 (one-bit
  normalization) to the rounding at `e + 95`, or 49 / 52 to the overflow return;
* the rounding from `e + 95` (`muldf3RoundFiniteCost`): 6 for the flush to `±0`, 18 (19
  with a zero sticky word) for the subnormal shift, 8 for a normal result, then the packing
  (`muldf3PackCost`: 9 for an exact tie, else 7).
-/

namespace Builtins.Float.Muldf3

/-- The packing and rounding from `e + 138` (through the `exit`), on the discarded bits
`lo`: 9 CUs on an exact tie (`hi & 1` added), else 7. -/
@[irreducible] def muldf3PackCost (lo : BitVec 64) : Nat :=
  if 0x8000000000000000#64 < lo then 7
  else if lo = 0x8000000000000000#64 then 9
  else 7

/-- `muldf3RoundFinite`'s cost from `e + 95` (through the `exit`): the flush to `±0` (6),
the subnormal shift with its sticky word (18, 19 when the word shifted out is `0`) or the
exponent field (8), then `muldf3PackCost` of the bits below. -/
@[irreducible] def muldf3RoundFiniteCost (hi lo e : BitVec 64) : Nat :=
  if e.slt 1#64 then
    let shift := 1#64 - e
    if 63#64 < shift then 6
    else
      let back := ((e + 63#64) <<< 32) >>> 32
      let sticky := if shl lo back = 0#64 then 0#64 else 1#64
      (if shl lo back = 0#64 then 19 else 18) +
        muldf3PackCost ((shl hi back ||| shr lo shift) ||| sticky)
  else 8 + muldf3PackCost lo

/-- `muldf3Core`'s cost from the join `e + 26` (through the `exit`): the limb product and
the one-bit normalization (48 CUs) or not (44) to `e + 95`, or the overflow return (52,
resp. 49). -/
@[irreducible] def muldf3CoreCost (aExp bExp : BitVec 64) (op : Operands) : Nat :=
  let w := wideMul op.aSig op.bSig
  let e := bExp + aExp + op.scale
  if w.hi &&& 0x10000000000000#64 = 0#64 then
    if (0x7fe#64).slt (e + 0xfffffffffffffc01#64) then 52
    else 48 + muldf3RoundFiniteCost ((w.hi <<< 1) ||| (w.loTop >>> 63)) (w.lo <<< 1)
      (e + 0xfffffffffffffc01#64)
  else
    if (0x7fe#64).slt (e + 0xfffffffffffffc02#64) then 49
    else 44 + muldf3RoundFiniteCost w.hi w.lo (e + 0xfffffffffffffc02#64)

/-- An inline `leading_zeros` of the significand `sig` (`clz64`): 2 CUs for `0` (the
branch), else `swar` (42 for `a`'s, `e + 167`; 41 for `b`'s, `e + 224`). -/
@[irreducible] def muldf3ClzCost (swar : Nat) (sig : BitVec 64) : Nat := if sig = 0#64 then 2 else swar

/-- The special-case block's cost from `e + 77` (through the `exit`), following
`muldf3Front`: the NaN, infinity and zero returns, else the subnormal normalizations and
`muldf3CoreCost`. -/
@[irreducible] def muldf3SpecialCost (a b : BitVec 64) : Nat :=
  let aSig := a &&& 0xfffffffffffff#64
  let bSig := b &&& 0xfffffffffffff#64
  let aAbs := a &&& 0x7fffffffffffffff#64
  let bAbs := b &&& 0x7fffffffffffffff#64
  if 0x7ff0000000000000#64 < aAbs then 9
  else if 0x7ff0000000000000#64 < bAbs then 13
  else if aAbs = 0x7ff0000000000000#64 then (if bAbs = 0#64 then 15 else 19)
  else if bAbs = 0x7ff0000000000000#64 then (if aAbs = 0#64 then 16 else 20)
  else if aAbs = 0#64 then 18
  else if bAbs = 0#64 then 20
  else if aAbs < 0x10000000000000#64 then
    22 + muldf3ClzCost 42 aSig +
      (if bAbs < 0x10000000000000#64 then
        8 + muldf3ClzCost 41 bSig + 8 + muldf3CoreCost (expOf a) (expOf b)
          ⟨normSig aSig, normSig bSig, 12#64 - clz64 aSig - clz64 bSig + 12#64⟩
      else 9 + muldf3CoreCost (expOf a) (expOf b) ⟨normSig aSig, bSig, 12#64 - clz64 aSig⟩)
  else if bAbs < 0x10000000000000#64 then
    23 + muldf3ClzCost 41 bSig + 8 +
      muldf3CoreCost (expOf a) (expOf b) ⟨aSig, normSig bSig, 0#64 - clz64 bSig + 12#64⟩
  else 24 + muldf3CoreCost (expOf a) (expOf b) ⟨aSig, bSig, 0#64⟩

/-- The CUs `__muldf3` uses on `a`, `b` (`muldf3_cu_exact`): the entry, then the
special-case block or the product. -/
@[irreducible] def muldf3CostOf (a b : BitVec 64) : Nat :=
  if ¬ (expSpecial (expOf a) ∨ expSpecial (expOf b)) then
    24 + muldf3CoreCost (expOf a) (expOf b) ⟨a &&& 0xfffffffffffff#64, b &&& 0xfffffffffffff#64, 0#64⟩
  else (if expSpecial (expOf a) then 20 else 24) + muldf3SpecialCost a b

end Builtins.Float.Muldf3
