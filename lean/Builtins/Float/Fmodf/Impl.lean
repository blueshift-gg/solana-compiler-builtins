/-!
# `fmodf`: the bytecode, transcribed

`fmodfImpl x y` is the bytecode of `fmodf` (`src/float/fmodf.rs`) written in `BitVec 64`,
branch for branch (each `if` is one of its jumps), so that the layer-1 proof
(`Builtins/Float/Fmodf.lean`) only has to follow the bytecode, and
`Builtins/Float/Fmodf/Math.lean` relates it to the model (`Binary32.fmod`).

* `fmodfStep r my`: one reduction step, `(r << 40) mod my`;
* `fmodfReduce r d my`: the loop and the last step: steps while `d > 39`, then
  `(r << d) mod my`;
* `fmodfNorm r ey sx`: the normalization of a nonzero remainder (the halving steps by 16
  or 8, 4, 2 and 1 count the shift `s` and shift a copy `t`) and the packing:
  `((ey - s) << 23) + t` for a normal result (`s ≤ ey`), else `r << ey`, under `sx`;
* `fmodfTail`: `sx` (a signed zero) for a zero remainder, else `fmodfNorm`.

The operands are the argument registers: only their low halves are read (`x & 0x7fffffff`,
and `x` zero-extended for the sign and the significand).
-/

namespace Builtins.Float

/-- One reduction step: `(r << 40) mod my` (`r <<= 40; r %= my`). -/
def fmodfStep (r my : BitVec 64) : BitVec 64 := (r <<< 40) % my

/-- The reduction: while `d > 39`, a step and `d -= 40`; then `(r << d) mod my`. -/
def fmodfReduce (r d my : BitVec 64) : BitVec 64 :=
  if _h : 0x27#64 < d then fmodfReduce (fmodfStep r my) (d + 0xffffffffffffffd8#64) my
  else (r <<< (d.toNat % 64)) % my
termination_by d.toNat
decreasing_by bv_omega

/-- The normalization and packing of a nonzero remainder `r`, with `y`'s exponent less one
`ey` and the sign `sx`. -/
def fmodfNorm (r ey sx : BitVec 64) : BitVec 64 :=
  let s1 := if 0xff#64 < r then (if 0xffff#64 < r then 0#64 else 0x8#64) else 0x10#64
  let t1 := if 0xff#64 < r then (if 0xffff#64 < r then r else r <<< 8) else r <<< 16
  let s2 := if 0xfffff#64 < t1 then s1 else s1 ||| 0x4#64
  let t2 := if 0xfffff#64 < t1 then t1 else t1 <<< 4
  let s3 := if 0x3fffff#64 < t2 then s2 else s2 + 0x2#64
  let t3 := if 0x3fffff#64 < t2 then t2 else t2 <<< 2
  let s4 := if 0x7fffff#64 < t3 then s3 else s3 + 0x1#64
  let t4 := if 0x7fffff#64 < t3 then t3 else t3 <<< 1
  if ey < s4 then (r <<< (ey.toNat % 64)) ||| sx
  else (((ey - s4) <<< 23) + t4) ||| sx

/-- After the reduction: `sx` for a zero remainder, else the packed result. -/
def fmodfTail (q ey sx : BitVec 64) : BitVec 64 :=
  if q = 0#64 then sx else fmodfNorm q ey sx

/-- The bytecode of `fmodf`, transcribed. -/
def fmodfImpl (x y : BitVec 64) : BitVec 64 :=
  let ux := x &&& 0x7fffffff#64
  let uy := y &&& 0x7fffffff#64
  if 0x7f7fffff#64 < ux then 0x7fc00000#64
  else if (uy + 0xffffffff807fffff#64) <<< 32 >>> 32 < 0x80800000#64 then 0x7fc00000#64
  else
    let xz := x <<< 32 >>> 32
    let sx := xz &&& 0x80000000#64
    if ux < uy then ux ||| sx
    else
      let ey := if 0x7fffff#64 < uy then (uy >>> 23) + 0xffffffffffffffff#64 else 0#64
      let ex := if 0x7fffff#64 < ux then (ux >>> 23) + 0xffffffffffffffff#64 else 0#64
      let my := if 0x7fffff#64 < uy then (uy &&& 0x7fffff#64) ||| 0x800000#64 else uy
      let mx := if 0x7fffff#64 < ux then (xz &&& 0x7fffff#64) ||| 0x800000#64 else ux
      fmodfTail (fmodfReduce mx (ex - ey) my) ey sx

/-- `fmodfReduce` in the loop: a step. -/
theorem fmodfReduce_step {r d my : BitVec 64} (h : 0x27#64 < d) :
    fmodfReduce r d my = fmodfReduce (fmodfStep r my) (d + 0xffffffffffffffd8#64) my := by
  rw [fmodfReduce]; simp [h]

/-- `fmodfReduce` after the loop: the last step. -/
theorem fmodfReduce_last {r d my : BitVec 64} (h : ¬ 0x27#64 < d) :
    fmodfReduce r d my = (r <<< (d.toNat % 64)) % my := by
  rw [fmodfReduce]; simp [h]

end Builtins.Float
