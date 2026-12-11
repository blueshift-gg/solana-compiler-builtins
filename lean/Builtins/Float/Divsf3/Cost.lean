import Builtins.Float.Divsf3.Impl

/-!
# `__divsf3`: the exact cost of every input

`divsf3CostOf a b` is the number of CUs the shipped bytecode of `__divsf3` uses on the
operands `a = r1`, `b = r2` (one per executed instruction, `lddw` included, the `exit`
included), proved in `Builtins/Float/Divsf3/Exact.lean` (`divsf3_cu_exact`). It follows
the stages of the transcription `divsf3Impl` (`Builtins/Float/Divsf3/Impl.lean`), each `if`
the bytecode's test there, and charges each stage the instructions of its path (slots
relative to the entry `e`, as in `Builtins/Float/Divsf3/Annot.lean`):

* the entry: 15 CUs to the cold path `e + 29` when `a`'s exponent test fails, 16 when only
  `b`'s does, else 16 to the join `e + 17`;
* the join (`divsfTail17Cost`): 1 CU, 3 more when `n < d` doubles `n`, then the tail
  (`divsfTail18Cost`): 11 CUs for a normal result or an overflow, 12 for `±0`, 32 for a
  subnormal result, 33 when its remainder is zero;
* the cold path from `e + 29` (`divsfColdCost`): 8 CUs and the special results of a zero,
  infinite or NaN `a` (`divsfSpecACost`, 3 to 12), 11 and those of `b`
  (`divsfSpecBCost`, 3 to 8), or 12 to `e + 81`;
* from `e + 81` (`divsfRestACost`): 3 CUs to `e + 110` for a normal `a`, else 6, 7 or 9 to
  `e + 101` (the search's first step: by 16, 8 or none), the rest of `a`'s search
  (`divsfNorm4Cost`: 3, and 2 for each step by 4, 2 or 1 it takes), then `e + 110`;
* from `e + 110` (`divsfRestBCost`): 2 CUs to the join for a normal `b`, else 5, 6 or 8 to
  `e + 122` and the rest of `b`'s search (`divsfB122Cost`), whose last step joins the
  tail at `e + 131` (2 CUs, and 1 more when it does not double `n`).

The arguments of the cost functions carry no `if` (the searches' steps are written out).
-/

namespace Builtins.Float.Divsf3

/-- From `e + 18` through the `exit` (`tail18`). -/
@[irreducible] def divsfTail18Cost (xa xb n d : BitVec 64) : Nat :=
  if xa - xb + 0x3f000000#64 < 0x7f000000#64 then 11
  else if (1#64).slt ((xa - xb + 0x3f000000#64).sshiftRight 23) then 11
  else if 25#64 < 1#64 - (xa - xb + 0x3f000000#64).sshiftRight 23 then 12
  else 32 + (if ((n <<< 24) / d * d) &&& 0xffffff#64 = 0#64 then 1 else 0)

/-- From the join `e + 17` through the `exit` (`tail17`). -/
@[irreducible] def divsfTail17Cost (xa xb n d : BitVec 64) : Nat :=
  1 + (if n < d then 3 + divsfTail18Cost xa (xb + 0x800000#64) (n <<< 1) d
       else divsfTail18Cost xa xb n d)

/-- The special results of a zero, infinite or NaN `a` (magnitudes `aa`, `ba`), from
`e + 48` through the `exit`. -/
@[irreducible] def divsfSpecACost (aa ba : BitVec 64) : Nat :=
  if 0x7f800000#64 < aa then 3
  else if 0x7f800000#64 < ba then 4
  else if aa = 0x7f800000#64 then (if ba = 0x7f800000#64 then 6 else 10)
  else if ba = 0x7f800000#64 then 7
  else if aa ≠ 0#64 then 11
  else if ba = 0#64 then 10
  else 12

/-- The special results of a zero, infinite or NaN `b` (`a` finite and nonzero), from
`e + 41` through the `exit`. -/
@[irreducible] def divsfSpecBCost (ba : BitVec 64) : Nat :=
  if 0x7f800000#64 < ba then 3 else if ba = 0x7f800000#64 then 5 else 8

/-- The search's step by 1 on `b` and the join (`e + 128 ..`): `b`'s significand `m`, its
exponent register `x`, `a`'s `xa` and `n`. -/
@[irreducible] def divsfB1Cost (xa n m x : BitVec 64) : Nat :=
  if 0x7fffff#64 < m then divsfTail17Cost xa x n m
  else 2 + (if n < m <<< 1 then 0 else 1) +
    divsfTail17Cost xa (x + 0xffffffffff800000#64) n (m <<< 1)

/-- The steps by 2 and 1 on `b` (`e + 125 ..`). -/
@[irreducible] def divsfB2Cost (xa n m x : BitVec 64) : Nat :=
  if 0x3fffff#64 < m then divsfB1Cost xa n m x
  else 2 + divsfB1Cost xa n (m <<< 2) (x + 0xffffffffff000000#64)

/-- From `e + 122` through the `exit`: the steps by 4, 2 and 1 on `b` (3 CUs, 2 per step
taken) and the tail. -/
@[irreducible] def divsfB122Cost (xa n m x : BitVec 64) : Nat :=
  3 + (if 0xfffff#64 < m then divsfB2Cost xa n m x
       else 2 + divsfB2Cost xa n (m <<< 4) (x + 0xfffffffffe000000#64))

/-- From `e + 110` through the `exit` (`restB`). -/
@[irreducible] def divsfRestBCost (xa n xb d ba : BitVec 64) : Nat :=
  if ba < 0x800000#64 then
    (if 0xff#64 < ba then
      (if 0xffff#64 < ba then 5 + divsfB122Cost xa n ba 0#64
       else 8 + divsfB122Cost xa n (ba <<< 8) 0xfffffffffc000000#64)
     else 6 + divsfB122Cost xa n (ba <<< 16) 0xfffffffff8000000#64)
  else 2 + divsfTail17Cost xa xb n d

/-- The search's steps by 4, 2 and 1 on `a` from `e + 101` (3 CUs, 2 per step taken). -/
@[irreducible] def divsfNorm4Cost (m : BitVec 64) : Nat :=
  3 + (if 0xfffff#64 < m then 0 else 2) +
    (if 0xfffff#64 < m then (if 0x3fffff#64 < m then 0 else 2) +
        (if 0x3fffff#64 < m then (if 0x7fffff#64 < m then 0 else 2)
         else (if 0x7fffff#64 < m <<< 2 then 0 else 2))
     else (if 0x3fffff#64 < m <<< 4 then 0 else 2) +
        (if 0x3fffff#64 < m <<< 4 then (if 0x7fffff#64 < m <<< 4 then 0 else 2)
         else (if 0x7fffff#64 < m <<< 4 <<< 2 then 0 else 2)))

/-- From `e + 101` through the `exit`: the rest of `a`'s search (`norm4` on `m`, `x`), then
`restB`. -/
@[irreducible] def divsfA101Cost (m x xb d ba : BitVec 64) : Nat :=
  divsfNorm4Cost m + divsfRestBCost (norm4 m x).2 (norm4 m x).1 xb d ba

/-- From `e + 81` through the `exit` (`restA`). -/
@[irreducible] def divsfRestACost (xa n xb d aa ba : BitVec 64) : Nat :=
  if aa < 0x800000#64 then
    (if 0xff#64 < aa then
      (if 0xffff#64 < aa then 6 + divsfA101Cost aa 0#64 xb d ba
       else 9 + divsfA101Cost (aa <<< 8) 0xfffffffffc000000#64 xb d ba)
     else 7 + divsfA101Cost (aa <<< 16) 0xfffffffff8000000#64 xb d ba)
  else 3 + divsfRestBCost xa n xb d ba

/-- From `e + 29` through the `exit` (`cold`). -/
@[irreducible] def divsfColdCost (xa xb n d : BitVec 64) : Nat :=
  if xa + n + 0xffffffff80800000#64 < 0xffffffff80800001#64 then
    8 + divsfSpecACost (xa + n) (xb + d)
  else if xb + d + 0xffffffff80800000#64 < 0xffffffff80800001#64 then
    11 + divsfSpecBCost (xb + d)
  else 12 + divsfRestACost xa n xb d (xa + n) (xb + d)

/-- The CUs `__divsf3` uses on `a`, `b` (`divsf3_cu_exact`). -/
@[irreducible] def divsf3CostOf (a b : BitVec 64) : Nat :=
  if 0x7effffff#64 < ex a then 15 + divsfColdCost (ex a) (ex b) (sig a) (sig b)
  else if 0x7effffff#64 < ex b then 16 + divsfColdCost (ex a) (ex b) (sig a) (sig b)
  else 16 + divsfTail17Cost (ex a) (ex b) (sig a) (sig b)

/-! The cost functions unfolded (`simp` with these rather than with the definitions: the
equation lemmas of an `@[irreducible]` definition with some of these literals hit the
recursion limit). -/

theorem divsfTail18Cost_def (xa xb n d : BitVec 64) : divsfTail18Cost xa xb n d =
    if xa - xb + 0x3f000000#64 < 0x7f000000#64 then 11
  else if (1#64).slt ((xa - xb + 0x3f000000#64).sshiftRight 23) then 11
  else if 25#64 < 1#64 - (xa - xb + 0x3f000000#64).sshiftRight 23 then 12
  else 32 + (if ((n <<< 24) / d * d) &&& 0xffffff#64 = 0#64 then 1 else 0) := by
  unfold divsfTail18Cost; rfl

theorem divsfTail17Cost_def (xa xb n d : BitVec 64) : divsfTail17Cost xa xb n d =
    1 + (if n < d then 3 + divsfTail18Cost xa (xb + 0x800000#64) (n <<< 1) d
       else divsfTail18Cost xa xb n d) := by
  unfold divsfTail17Cost; rfl

theorem divsfSpecACost_def (aa ba : BitVec 64) : divsfSpecACost aa ba =
    if 0x7f800000#64 < aa then 3
  else if 0x7f800000#64 < ba then 4
  else if aa = 0x7f800000#64 then (if ba = 0x7f800000#64 then 6 else 10)
  else if ba = 0x7f800000#64 then 7
  else if aa ≠ 0#64 then 11
  else if ba = 0#64 then 10
  else 12 := by
  unfold divsfSpecACost; rfl

theorem divsfSpecBCost_def (ba : BitVec 64) : divsfSpecBCost ba =
    if 0x7f800000#64 < ba then 3 else if ba = 0x7f800000#64 then 5 else 8 := by
  unfold divsfSpecBCost; rfl

theorem divsfB1Cost_def (xa n m x : BitVec 64) : divsfB1Cost xa n m x =
    if 0x7fffff#64 < m then divsfTail17Cost xa x n m
  else 2 + (if n < m <<< 1 then 0 else 1) +
    divsfTail17Cost xa (x + 0xffffffffff800000#64) n (m <<< 1) := by
  unfold divsfB1Cost; rfl

theorem divsfB2Cost_def (xa n m x : BitVec 64) : divsfB2Cost xa n m x =
    if 0x3fffff#64 < m then divsfB1Cost xa n m x
  else 2 + divsfB1Cost xa n (m <<< 2) (x + 0xffffffffff000000#64) := by
  unfold divsfB2Cost; rfl

theorem divsfB122Cost_def (xa n m x : BitVec 64) : divsfB122Cost xa n m x =
    3 + (if 0xfffff#64 < m then divsfB2Cost xa n m x
       else 2 + divsfB2Cost xa n (m <<< 4) (x + 0xfffffffffe000000#64)) := by
  unfold divsfB122Cost; rfl

theorem divsfRestBCost_def (xa n xb d ba : BitVec 64) : divsfRestBCost xa n xb d ba =
    if ba < 0x800000#64 then
    (if 0xff#64 < ba then
      (if 0xffff#64 < ba then 5 + divsfB122Cost xa n ba 0#64
       else 8 + divsfB122Cost xa n (ba <<< 8) 0xfffffffffc000000#64)
     else 6 + divsfB122Cost xa n (ba <<< 16) 0xfffffffff8000000#64)
  else 2 + divsfTail17Cost xa xb n d := by
  unfold divsfRestBCost; rfl

theorem divsfNorm4Cost_def (m : BitVec 64) : divsfNorm4Cost m =
    3 + (if 0xfffff#64 < m then 0 else 2) +
    (if 0xfffff#64 < m then (if 0x3fffff#64 < m then 0 else 2) +
        (if 0x3fffff#64 < m then (if 0x7fffff#64 < m then 0 else 2)
         else (if 0x7fffff#64 < m <<< 2 then 0 else 2))
     else (if 0x3fffff#64 < m <<< 4 then 0 else 2) +
        (if 0x3fffff#64 < m <<< 4 then (if 0x7fffff#64 < m <<< 4 then 0 else 2)
         else (if 0x7fffff#64 < m <<< 4 <<< 2 then 0 else 2))) := by
  unfold divsfNorm4Cost; rfl

theorem divsfA101Cost_def (m x xb d ba : BitVec 64) : divsfA101Cost m x xb d ba =
    divsfNorm4Cost m + divsfRestBCost (norm4 m x).2 (norm4 m x).1 xb d ba := by
  unfold divsfA101Cost; rfl

theorem divsfRestACost_def (xa n xb d aa ba : BitVec 64) : divsfRestACost xa n xb d aa ba =
    if aa < 0x800000#64 then
    (if 0xff#64 < aa then
      (if 0xffff#64 < aa then 6 + divsfA101Cost aa 0#64 xb d ba
       else 9 + divsfA101Cost (aa <<< 8) 0xfffffffffc000000#64 xb d ba)
     else 7 + divsfA101Cost (aa <<< 16) 0xfffffffff8000000#64 xb d ba)
  else 3 + divsfRestBCost xa n xb d ba := by
  unfold divsfRestACost; rfl

theorem divsfColdCost_def (xa xb n d : BitVec 64) : divsfColdCost xa xb n d =
    if xa + n + 0xffffffff80800000#64 < 0xffffffff80800001#64 then
    8 + divsfSpecACost (xa + n) (xb + d)
  else if xb + d + 0xffffffff80800000#64 < 0xffffffff80800001#64 then
    11 + divsfSpecBCost (xb + d)
  else 12 + divsfRestACost xa n xb d (xa + n) (xb + d) := by
  unfold divsfColdCost; rfl

theorem divsf3CostOf_def (a b : BitVec 64) : divsf3CostOf a b =
    if 0x7effffff#64 < ex a then 15 + divsfColdCost (ex a) (ex b) (sig a) (sig b)
  else if 0x7effffff#64 < ex b then 16 + divsfColdCost (ex a) (ex b) (sig a) (sig b)
  else 16 + divsfTail17Cost (ex a) (ex b) (sig a) (sig b) := by
  unfold divsf3CostOf; rfl

end Builtins.Float.Divsf3
