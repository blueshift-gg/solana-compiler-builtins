import Builtins.Float.Mulsf3.Impl

/-!
# `__mulsf3`: the exact cost of every input

`mulsf3CostOf a b` is the number of CUs the shipped bytecode of `__mulsf3` uses on the
operands `a = r1`, `b = r2` (one per executed instruction, `lddw` included, the `exit`
included), proved in `Builtins/Float/Mulsf3/Exact.lean` (`mulsf3_cu_exact`). It follows
the stages of the transcription `mulsf3Impl` (`Builtins/Float/Mulsf3/Impl.lean`), each
`if` the same test as there, and charges each stage the instructions of the bytecode's
path through it (slots relative to the entry `e`, as in `Builtins/Float/Mulsf3/Annot.lean`):

* the entry: 5 CUs to the special operands' block `e + 40` when `a`'s exponent test fails,
  10 when only `b`'s does, else 29 to the packing test at `e + 29`, then 10 for a normal
  result or the out-of-range block (`mulsfHotHTCost`: 5 for `±∞` or `±0`, 22 for a
  subnormal result, 23 when its shifted-out bits are zero, `mulsfStickyCost`);
* the special operands' block from `e + 40` (`mulsfSpecialCost`): 5 to 20 CUs to a NaN,
  infinity or zero return, else 30 (`a` subnormal) or 32 (`b` subnormal) to the binary
  search at `e + 99`;
* the search from `e + 99` (`mulsfFrom99Cost`): 7 CUs, 3 more for the step by 16 and 2 for
  each of the steps by 8, 4, 2 and 1 it takes (`mulsfNormCost`), then the join `e + 117`;
* the product from the join `e + 117` (`mulsfFrom117Cost`): 9 CUs to its packing test, then
  11 for a normal result or the out-of-range block (`mulsfSubHTCost`: 5 for `±∞`, 6 for
  `±0`, 21 or 22 for a subnormal result).

The arguments of the cost functions carry no `if` (the search's steps are written out),
so that unfolding one stage leaves the next stage's cost on the registers as the symbolic
execution computes them.
-/

namespace Builtins.Float.Mulsf3

/-- The sticky test of a subnormal result (`mulsfSub`): one more CU (the `r1 = 0` the
branch skips otherwise) when the bits shifted out of `p` are zero. -/
@[irreducible] def mulsfStickyCost (p s : BitVec 64) : Nat :=
  if p = Muldf3.shl (Muldf3.shr p s) s then 1 else 0

/-- `mulsfHotHT`'s cost from `e + 58` through the `exit`. -/
@[irreducible] def mulsfHotHTCost (E p : BitVec 64) : Nat :=
  if 0x7d#64 < E then 5
  else if E < 0x66#64 then 5
  else 22 + mulsfStickyCost p (0x7e#64 - E)

/-- `mulsfSubHT`'s cost from `e + 141` through the `exit`. -/
@[irreducible] def mulsfSubHTCost (E p : BitVec 64) : Nat :=
  if (0x7d#64).slt E then 5
  else if 0x18#64 < 0x7e#64 - E then 6
  else 21 + mulsfStickyCost p (0x7e#64 - E)

/-- The packing of two normal operands' product (`mulsfFin mulsfHotHT`) from `e + 30` or
`e + 58`: 10 CUs for a normal result, else `mulsfHotHTCost`. -/
@[irreducible] def mulsfHotFinCost (E p : BitVec 64) : Nat :=
  if 0xfd#64 < E + 0xffffffffffffff82#64 then mulsfHotHTCost E p else 10

/-- From the join `e + 117` through the `exit`: 9 CUs to the packing test, then 11 for a
normal result or `mulsfSubHTCost`. -/
@[irreducible] def mulsfFrom117Cost (m o e1 : BitVec 64) : Nat :=
  9 + (if 0xfd#64 < (m * o) >>> 47 + e1 + 0xffffffffffffff82#64 then
        mulsfSubHTCost ((m * o) >>> 47 + e1) (Muldf3.shr ((m * o) <<< 1) ((m * o) >>> 47))
      else 11)

/-- The search's step by 1 (`e + 114`): 2 CUs if taken. -/
@[irreducible] def mulsfNorm1Cost (m : BitVec 64) : Nat := if 0x7fffff#64 < m then 0 else 2

/-- The steps by 2 and 1 (`e + 110`). -/
@[irreducible] def mulsfNorm2Cost (m : BitVec 64) : Nat :=
  if 0x3fffff#64 < m then mulsfNorm1Cost m else 2 + mulsfNorm1Cost (m <<< 2)

/-- The steps by 4, 2 and 1 (`e + 106`). -/
@[irreducible] def mulsfNorm4Cost (m : BitVec 64) : Nat :=
  if 0xfffff#64 < m then mulsfNorm2Cost m else 2 + mulsfNorm2Cost (m <<< 4)

/-- The steps by 8, 4, 2 and 1 (`e + 103`). -/
@[irreducible] def mulsfNorm8Cost (m : BitVec 64) : Nat :=
  if 0xffff#64 < m then mulsfNorm4Cost m else 2 + mulsfNorm4Cost (m <<< 8)

/-- The steps the search takes beyond its 7 fixed CUs: 3 for the step by 16, 2 for each
other step. -/
@[irreducible] def mulsfNormCost (m : BitVec 64) : Nat :=
  if 0xff#64 < m then mulsfNorm8Cost m else 3 + mulsfNorm8Cost (m <<< 16)

/-- From `e + 99` through the `exit` (`mulsfFrom99`): the search, then the join. -/
@[irreducible] def mulsfFrom99Cost (m es0 e o0 : BitVec 64) : Nat :=
  7 + mulsfNormCost m +
    mulsfFrom117Cost (mulsfNorm m es0 e).1 ((o0 &&& 0x7fffff#64) ||| 0x800000#64)
      (mulsfNorm m es0 e).2

/-- The special operands' block from `e + 40` through the `exit` (`mulsfSpecial`). -/
@[irreducible] def mulsfSpecialCost (a b : BitVec 64) : Nat :=
  if 0x7f800000#64 < a &&& 0x7fffffff#64 then 5
  else if 0x7f800000#64 < b &&& 0x7fffffff#64 then 8
  else if a &&& 0x7fffffff#64 = 0x7f800000#64 then
    (if b &&& 0x7fffffff#64 = 0#64 then 14 else 17)
  else if b &&& 0x7fffffff#64 = 0x7f800000#64 then
    (if a &&& 0x7fffffff#64 = 0#64 then 16 else 20)
  else if a &&& 0x7fffffff#64 = 0#64 then 17
  else if b &&& 0x7fffffff#64 = 0#64 then 19
  else if a &&& 0x7f800000#64 = 0#64 then
    30 + mulsfFrom99Cost (a &&& 0x7fffff#64)
      (((b &&& 0x7f800000#64) + (a &&& 0x7f800000#64)) >>> 23)
      (((b &&& 0x7f800000#64) + (a &&& 0x7f800000#64)) >>> 23 + 0xffffffffffffffff#64) b
  else
    32 + mulsfFrom99Cost (b &&& 0x7fffff#64)
      (((b &&& 0x7f800000#64) + (a &&& 0x7f800000#64)) >>> 23)
      (((b &&& 0x7f800000#64) + (a &&& 0x7f800000#64)) >>> 23 + 0xffffffffffffffff#64) a

/-- The CUs `__mulsf3` uses on `a`, `b` (`mulsf3_cu_exact`). -/
@[irreducible] def mulsf3CostOf (a b : BitVec 64) : Nat :=
  if 0xfd#64 < ((a >>> 23) &&& 0xff#64) + 0xffffffffffffffff#64 then 5 + mulsfSpecialCost a b
  else if 0xfd#64 < ((b >>> 23) &&& 0xff#64) + 0xffffffffffffffff#64 then
    10 + mulsfSpecialCost a b
  else
    29 + mulsfHotFinCost
      (((b >>> 23) &&& 0xff#64) + 0xffffffffffffffff#64 +
          (((a >>> 23) &&& 0xff#64) + 0xffffffffffffffff#64) +
        (((b &&& 0x7fffff#64) ||| 0x800000#64) * ((a &&& 0x7fffff#64) ||| 0x800000#64)) >>> 47)
      (Muldf3.shr
        ((((b &&& 0x7fffff#64) ||| 0x800000#64) * ((a &&& 0x7fffff#64) ||| 0x800000#64)) <<< 1)
        ((((b &&& 0x7fffff#64) ||| 0x800000#64) * ((a &&& 0x7fffff#64) ||| 0x800000#64)) >>> 47))

/-! The cost functions unfolded (`simp` with these rather than with the definitions: the
equation lemmas of an `@[irreducible]` definition with some of these literals hit the
recursion limit). -/

theorem mulsfStickyCost_def (p s : BitVec 64) : mulsfStickyCost p s =
    if p = Muldf3.shl (Muldf3.shr p s) s then 1 else 0 := by
  unfold mulsfStickyCost; rfl

theorem mulsfHotHTCost_def (E p : BitVec 64) : mulsfHotHTCost E p =
    if 0x7d#64 < E then 5
  else if E < 0x66#64 then 5
  else 22 + mulsfStickyCost p (0x7e#64 - E) := by
  unfold mulsfHotHTCost; rfl

theorem mulsfSubHTCost_def (E p : BitVec 64) : mulsfSubHTCost E p =
    if (0x7d#64).slt E then 5
  else if 0x18#64 < 0x7e#64 - E then 6
  else 21 + mulsfStickyCost p (0x7e#64 - E) := by
  unfold mulsfSubHTCost; rfl

theorem mulsfHotFinCost_def (E p : BitVec 64) : mulsfHotFinCost E p =
    if 0xfd#64 < E + 0xffffffffffffff82#64 then mulsfHotHTCost E p else 10 := by
  unfold mulsfHotFinCost; rfl

theorem mulsfFrom117Cost_def (m o e1 : BitVec 64) : mulsfFrom117Cost m o e1 =
    9 + (if 0xfd#64 < (m * o) >>> 47 + e1 + 0xffffffffffffff82#64 then
        mulsfSubHTCost ((m * o) >>> 47 + e1) (Muldf3.shr ((m * o) <<< 1) ((m * o) >>> 47))
      else 11) := by
  unfold mulsfFrom117Cost; rfl

theorem mulsfNorm1Cost_def (m : BitVec 64) : mulsfNorm1Cost m =
    if 0x7fffff#64 < m then 0 else 2 := by
  unfold mulsfNorm1Cost; rfl

theorem mulsfNorm2Cost_def (m : BitVec 64) : mulsfNorm2Cost m =
    if 0x3fffff#64 < m then mulsfNorm1Cost m else 2 + mulsfNorm1Cost (m <<< 2) := by
  unfold mulsfNorm2Cost; rfl

theorem mulsfNorm4Cost_def (m : BitVec 64) : mulsfNorm4Cost m =
    if 0xfffff#64 < m then mulsfNorm2Cost m else 2 + mulsfNorm2Cost (m <<< 4) := by
  unfold mulsfNorm4Cost; rfl

theorem mulsfNorm8Cost_def (m : BitVec 64) : mulsfNorm8Cost m =
    if 0xffff#64 < m then mulsfNorm4Cost m else 2 + mulsfNorm4Cost (m <<< 8) := by
  unfold mulsfNorm8Cost; rfl

theorem mulsfNormCost_def (m : BitVec 64) : mulsfNormCost m =
    if 0xff#64 < m then mulsfNorm8Cost m else 3 + mulsfNorm8Cost (m <<< 16) := by
  unfold mulsfNormCost; rfl

theorem mulsfFrom99Cost_def (m es0 e o0 : BitVec 64) : mulsfFrom99Cost m es0 e o0 =
    7 + mulsfNormCost m +
    mulsfFrom117Cost (mulsfNorm m es0 e).1 ((o0 &&& 0x7fffff#64) ||| 0x800000#64)
      (mulsfNorm m es0 e).2 := by
  unfold mulsfFrom99Cost; rfl

theorem mulsfSpecialCost_def (a b : BitVec 64) : mulsfSpecialCost a b =
    if 0x7f800000#64 < a &&& 0x7fffffff#64 then 5
  else if 0x7f800000#64 < b &&& 0x7fffffff#64 then 8
  else if a &&& 0x7fffffff#64 = 0x7f800000#64 then
    (if b &&& 0x7fffffff#64 = 0#64 then 14 else 17)
  else if b &&& 0x7fffffff#64 = 0x7f800000#64 then
    (if a &&& 0x7fffffff#64 = 0#64 then 16 else 20)
  else if a &&& 0x7fffffff#64 = 0#64 then 17
  else if b &&& 0x7fffffff#64 = 0#64 then 19
  else if a &&& 0x7f800000#64 = 0#64 then
    30 + mulsfFrom99Cost (a &&& 0x7fffff#64)
      (((b &&& 0x7f800000#64) + (a &&& 0x7f800000#64)) >>> 23)
      (((b &&& 0x7f800000#64) + (a &&& 0x7f800000#64)) >>> 23 + 0xffffffffffffffff#64) b
  else
    32 + mulsfFrom99Cost (b &&& 0x7fffff#64)
      (((b &&& 0x7f800000#64) + (a &&& 0x7f800000#64)) >>> 23)
      (((b &&& 0x7f800000#64) + (a &&& 0x7f800000#64)) >>> 23 + 0xffffffffffffffff#64) a := by
  unfold mulsfSpecialCost; rfl

theorem mulsf3CostOf_def (a b : BitVec 64) : mulsf3CostOf a b =
    if 0xfd#64 < ((a >>> 23) &&& 0xff#64) + 0xffffffffffffffff#64 then 5 + mulsfSpecialCost a b
  else if 0xfd#64 < ((b >>> 23) &&& 0xff#64) + 0xffffffffffffffff#64 then
    10 + mulsfSpecialCost a b
  else
    29 + mulsfHotFinCost
      (((b >>> 23) &&& 0xff#64) + 0xffffffffffffffff#64 +
          (((a >>> 23) &&& 0xff#64) + 0xffffffffffffffff#64) +
        (((b &&& 0x7fffff#64) ||| 0x800000#64) * ((a &&& 0x7fffff#64) ||| 0x800000#64)) >>> 47)
      (Muldf3.shr
        ((((b &&& 0x7fffff#64) ||| 0x800000#64) * ((a &&& 0x7fffff#64) ||| 0x800000#64)) <<< 1)
        ((((b &&& 0x7fffff#64) ||| 0x800000#64) * ((a &&& 0x7fffff#64) ||| 0x800000#64)) >>> 47)) := by
  unfold mulsf3CostOf; rfl

end Builtins.Float.Mulsf3
