import Builtins.Float.Mulsf3.Impl
import Builtins.Float.Divsf3.Impl
import Ieee754.Binary32.Powi

/-!
# `__powisf2`: the transcription

`powisf2Impl a b` is what the bytecode of `src/float/powisf2.rs` computes, in terms of the
transcriptions of its callees (`mulsf3Impl`, `Divsf3.divsf3Impl`), on the argument registers
(`a` with anything in its high half, the `i32` exponent `b` in the low half of the other):
`n = |b|` stays in one register, and the bit `k` the next round takes is the mask
`2^k` in another (`powisfMask k`). The exponent's trailing zero bits square `a`
(`powisfTrail`), its lowest set bit sets `r = a` (`powisfRest`), and the main loop
(`powisfLoop`) squares `a` once per further bit and multiplies `r` by it where the bit is
set, until the mask passes `n`. A negative `b` takes `1 / r`; for `b > 0`, an `r` that is
`a` unmultiplied (`n` a power of two) is zero-extended, a NaN quieted (`powisfQuiet`).

Each loop stops at `k > 32` (`n < 2^32`, so the bytecode's paths never get there): the
recursion is on `33 - k`.
-/

namespace Builtins.Float.Powisf2

open Ieee754.Binary32 (oneBits)

/-- `__mulsf3`'s transcription. -/
abbrev mulI (a b : BitVec 64) : BitVec 64 := mulsf3Impl a b

/-- `__divsf3`'s transcription. -/
abbrev divI (a b : BitVec 64) : BitVec 64 := Divsf3.divsf3Impl a b

/-- `1.0` as the bytecode loads it. -/
abbrev oneReg : BitVec 64 := 0x3f800000#64

/-- The mask of bit `k`. -/
abbrev powisfMask (k : Nat) : BitVec 64 := BitVec.ofNat 64 (2 ^ k)

/-- An unmultiplied `a` returned (`b > 0`, `n` a power of two, `e + 74 .. e + 80`): a NaN
quieted, zero-extended. -/
def powisfQuiet (a : BitVec 64) : BitVec 64 :=
  ((if 0x7f800000#64 < a &&& 0x7fffffff#64 then a ||| 0x400000#64 else a) <<< 32) >>> 32

/-- The main loop from the power `a` of the last bit taken (bit `k - 1`), the accumulator `r`
and `n`: square `a`, multiply `r` by it if bit `k` of `n` is set, and stop after the product
once the mask `2^(k + 1)` passes `n`. -/
def powisfLoop (a r n : BitVec 64) (k : Nat) : BitVec 64 :=
  if 32 < k then r
  else
    let a' := mulI a a
    if n &&& powisfMask k = 0#64 then powisfLoop a' r n (k + 1)
    else if n < powisfMask (k + 1) then mulI r a'
    else powisfLoop a' (mulI r a') n (k + 1)
termination_by 33 - k

/-- From the lowest set bit (`e + 21`, `e + 52`), its power `a`, the next bit `k`: `r = a`
if the mask passes `n` (zero-extended and quieted for `q`, the positive path), else the
main loop. -/
def powisfRest (q : Bool) (a n : BitVec 64) (k : Nat) : BitVec 64 :=
  if n < powisfMask k then (if q then powisfQuiet a else a) else powisfLoop a a n k

/-- The trailing-zero loop (`n` even): square `a` and take bit `k`; zero, again; set, the
rest. -/
def powisfTrail (q : Bool) (a n : BitVec 64) (k : Nat) : BitVec 64 :=
  if 32 < k then a
  else
    let a' := mulI a a
    if n &&& powisfMask k = 0#64 then powisfTrail q a' n (k + 1)
    else powisfRest q a' n (k + 1)
termination_by 33 - k

/-- From `n ≠ 0` and the base `a`: bit 0 of `n` set, the rest from bit 1, else the
trailing-zero loop from bit 1. -/
def powisfStart (q : Bool) (a n : BitVec 64) : BitVec 64 :=
  if n &&& 1#64 = 0#64 then powisfTrail q a n 1 else powisfRest q a n 1

/-- The bytecode's result for the base register `a` and the exponent `b` (an `i32`): `1`
for `b = 0`, else the loops on `n = |b|`, and `1 / r` for a negative `b`. -/
def powisf2Impl (a : BitVec 64) (b : BitVec 32) : BitVec 64 :=
  let n : BitVec 64 := BitVec.ofNat 64 b.toInt.natAbs
  if b.toInt < 0 then divI oneReg (powisfStart false a n)
  else if n = 0#64 then oneReg else powisfStart true a n

/-! ## One round at a time -/

theorem powisfLoop_step {a r n : BitVec 64} {k : Nat} (hk : k ≤ 32) :
    powisfLoop a r n k =
      if n &&& powisfMask k = 0#64 then powisfLoop (mulI a a) r n (k + 1)
      else if n < powisfMask (k + 1) then mulI r (mulI a a)
      else powisfLoop (mulI a a) (mulI r (mulI a a)) n (k + 1) := by
  rw [powisfLoop]; simp only [show ¬ 32 < k by omega, ite_false]

theorem powisfTrail_step {q : Bool} {a n : BitVec 64} {k : Nat} (hk : k ≤ 32) :
    powisfTrail q a n k =
      if n &&& powisfMask k = 0#64 then powisfTrail q (mulI a a) n (k + 1)
      else powisfRest q (mulI a a) n (k + 1) := by
  rw [powisfTrail]; simp only [show ¬ 32 < k by omega, ite_false]

end Builtins.Float.Powisf2
