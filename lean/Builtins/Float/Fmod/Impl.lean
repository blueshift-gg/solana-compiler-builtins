
/-!
# `fmod`: the bytecode, transcribed

`fmodImpl x y` is the bytecode of `fmod` (`src/float/fmod.rs`) written in `BitVec 64`,
branch for branch (each `if` is one of its jumps, with the constants the compiler chose),
so that the layer-1 proof (`Builtins/Float/Fmod.lean`) only has to follow the bytecode,
and `Builtins/Float/Fmod/Math.lean` relates it to the model (`Binary64.fmod`).

* `fmodStep r my`: one reduction step, `(r << 11) mod my`; `fmodRound` is eight of them;
* `fmodReduce r d my`: the two loops and the last step: rounds while `d > 87`, steps while
  `d > 10`, then `(r << d) mod my`;
* `fmodNorm r ey sx`: the normalization of a nonzero remainder (six halving steps that
  count the shift `s` and shift a copy `t`) and the packing: `((ey - s) << 52) + t` for a
  normal result (`s ≤ ey`), else `r << ey`, under the sign `sx`;
* `fmodTail`: `sx` (a signed zero) for a zero remainder, else `fmodNorm`.
-/

namespace Builtins.Float

/-- One reduction step: `(r << 11) mod my` (`r <<= 11; r %= my`). -/
def fmodStep (r my : BitVec 64) : BitVec 64 := (r <<< 11) % my

/-- Eight reduction steps (the body of the first loop). -/
def fmodRound (r my : BitVec 64) : BitVec 64 :=
  fmodStep (fmodStep (fmodStep (fmodStep (fmodStep (fmodStep (fmodStep (fmodStep r my) my)
    my) my) my) my) my) my

/-- The reduction: while `d > 87`, a round and `d -= 88`; while `d > 10`, a step and
`d -= 11`; then `(r << d) mod my`. -/
def fmodReduce (r d my : BitVec 64) : BitVec 64 :=
  if _h : 0x57#64 < d then fmodReduce (fmodRound r my) (d + 0xffffffffffffffa8#64) my
  else if _h' : 0xa#64 < d then fmodReduce (fmodStep r my) (d + 0xfffffffffffffff5#64) my
  else (r <<< (d.toNat % 64)) % my
termination_by d.toNat
decreasing_by all_goals bv_omega

/-- The normalization and packing of a nonzero remainder `r`, with `y`'s exponent less one
`ey` and the sign `sx`. -/
def fmodNorm (r ey sx : BitVec 64) : BitVec 64 :=
  let s1 := if 0x1fffff#64 < r then 0#64 else 0x20#64
  let t1 := if 0x1fffff#64 < r then r else r <<< 32
  let s2 := if 0x1fffffffff#64 < t1 then s1 else s1 ||| 0x10#64
  let t2 := if 0x1fffffffff#64 < t1 then t1 else t1 <<< 16
  let s3 := if 0x1fffffffffff#64 < t2 then s2 else s2 + 0x8#64
  let t3 := if 0x1fffffffffff#64 < t2 then t2 else t2 <<< 8
  let s4 := if 0x1ffffffffffff#64 < t3 then s3 else s3 + 0x4#64
  let t4 := if 0x1ffffffffffff#64 < t3 then t3 else t3 <<< 4
  let s5 := if 0x7ffffffffffff#64 < t4 then s4 else s4 + 0x2#64
  let t5 := if 0x7ffffffffffff#64 < t4 then t4 else t4 <<< 2
  let s6 := if 0xfffffffffffff#64 < t5 then s5 else s5 + 0x1#64
  let t6 := if 0xfffffffffffff#64 < t5 then t5 else t5 <<< 1
  if ey < s6 then (r <<< (ey.toNat % 64)) ||| sx
  else ((((ey - s6) <<< 52) + t6) ||| sx)

/-- After the reduction: `sx` for a zero remainder, else the packed result. -/
def fmodTail (q ey sx : BitVec 64) : BitVec 64 :=
  if q = 0#64 then sx else fmodNorm q ey sx

/-- The bytecode of `fmod`, transcribed. -/
def fmodImpl (x y : BitVec 64) : BitVec 64 :=
  let ux := x &&& 0x7fffffffffffffff#64
  let uy := y &&& 0x7fffffffffffffff#64
  if 0x7fefffffffffffff#64 < ux then 0x7ff8000000000000#64
  else if uy + 0x800fffffffffffff#64 < 0x8010000000000000#64 then 0x7ff8000000000000#64
  else if ux < uy then x
  else
    let sx := x &&& 0x8000000000000000#64
    if ux < 0x10000000000000#64 then (ux % uy) ||| sx
    else
      let ey := if 0xfffffffffffff#64 < uy then (uy >>> 52) + 0xffffffffffffffff#64 else 0#64
      let my := if 0xfffffffffffff#64 < uy then
        (uy &&& 0xfffffffffffff#64) ||| 0x10000000000000#64 else uy
      let mx := (ux &&& 0xfffffffffffff#64) ||| 0x10000000000000#64
      fmodTail (fmodReduce mx ((ux >>> 52) + (ey ^^^ 0xffffffffffffffff#64)) my) ey sx

/-- `fmodReduce` in the first loop: a round. -/
theorem fmodReduce_round {r d my : BitVec 64} (h : 0x57#64 < d) :
    fmodReduce r d my = fmodReduce (fmodRound r my) (d + 0xffffffffffffffa8#64) my := by
  rw [fmodReduce]; simp [h]

/-- `fmodReduce` in the second loop: a step. -/
theorem fmodReduce_step {r d my : BitVec 64} (h : ¬ 0x57#64 < d) (h' : 0xa#64 < d) :
    fmodReduce r d my = fmodReduce (fmodStep r my) (d + 0xfffffffffffffff5#64) my := by
  rw [fmodReduce]; simp [h, h']

/-- `fmodReduce` after the loops: the last step. -/
theorem fmodReduce_last {r d my : BitVec 64} (h : ¬ 0x57#64 < d) (h' : ¬ 0xa#64 < d) :
    fmodReduce r d my = (r <<< (d.toNat % 64)) % my := by
  rw [fmodReduce]; simp [h, h']

end Builtins.Float
