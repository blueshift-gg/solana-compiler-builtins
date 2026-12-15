import Builtins.Float.Muldf3.Impl
import Builtins.Float.Divdf3.Impl
import Ieee754.Binary64.Powi

/-!
# `__powidf2`: the transcription

`powidf2Impl a b` is what the bytecode of `src/float/powidf2.rs` computes, in terms of the
transcriptions of its callees (`Muldf3.muldf3Impl`, `Divdf3.divdf3Impl`): `n = |b|` stays in
one register, and the bit `k` the next round takes is the mask `2^k` in another
(`powidf2Mask k`). The exponent's trailing zero bits square `a` (`powidf2Trail`), its lowest
set bit sets `r = a` (`powidf2Rest`), and the main loop (`powidf2Loop`) squares `a` once per
further bit and multiplies `r` by it where the bit is set, until the mask passes `n`. A
negative `b` takes `1 / r`.

Each loop stops at `k > 32` (`n < 2^32`, so the bytecode's paths never get there): the
recursion is on `33 - k`.
-/

namespace Builtins.Float.Powidf2

open Ieee754.Binary64 (oneBits)

/-- `__muldf3`'s transcription. -/
abbrev mulI (a b : BitVec 64) : BitVec 64 := Muldf3.muldf3Impl a b

/-- The mask of bit `k`. -/
abbrev powidf2Mask (k : Nat) : BitVec 64 := BitVec.ofNat 64 (2 ^ k)

/-- The main loop from the power `a` of the last bit taken (bit `k - 1`), the accumulator `r`
and `n`: square `a`, multiply `r` by it if bit `k` of `n` is set, and stop after the product
once the mask `2^(k + 1)` passes `n`. -/
def powidf2Loop (a r n : BitVec 64) (k : Nat) : BitVec 64 :=
  if 32 < k then r
  else
    let a' := mulI a a
    if n &&& powidf2Mask k = 0#64 then powidf2Loop a' r n (k + 1)
    else if n < powidf2Mask (k + 1) then mulI r a'
    else powidf2Loop a' (mulI r a') n (k + 1)
termination_by 33 - k

/-- From the lowest set bit, its power `a`, the next bit `k`: `r = a` if the mask passes `n`,
else the main loop. -/
def powidf2Rest (a n : BitVec 64) (k : Nat) : BitVec 64 :=
  if n < powidf2Mask k then a else powidf2Loop a a n k

/-- The trailing-zero loop (`n`'s bits below `k` clear): square `a` and take bit `k`; zero,
again; set, the rest. -/
def powidf2Trail (a n : BitVec 64) (k : Nat) : BitVec 64 :=
  if 32 < k then a
  else
    let a' := mulI a a
    if n &&& powidf2Mask k = 0#64 then powidf2Trail a' n (k + 1)
    else powidf2Rest a' n (k + 1)
termination_by 33 - k

/-- From `n ≠ 0` and the base `a`: bit 0 of `n` set, the rest from bit 1, else the
trailing-zero loop from bit 1. -/
def powidf2Start (a n : BitVec 64) : BitVec 64 :=
  if n &&& 1#64 = 0#64 then powidf2Trail a n 1 else powidf2Rest a n 1

/-- The bytecode's result for the base `a` and the exponent register `b` (its low 32 bits,
an `i32`): `1` for `b = 0`, else the loops on `n = |b|`, and `1 / r` for a negative `b`. -/
def powidf2Impl (a : BitVec 64) (b : BitVec 32) : BitVec 64 :=
  let n : BitVec 64 := BitVec.ofNat 64 b.toInt.natAbs
  if b.toInt < 0 then Divdf3.divdf3Impl oneBits (powidf2Start a n)
  else if n = 0#64 then oneBits else powidf2Start a n

/-! ## One round at a time -/

theorem powidf2Loop_step {a r n : BitVec 64} {k : Nat} (hk : k ≤ 32) :
    powidf2Loop a r n k =
      if n &&& powidf2Mask k = 0#64 then powidf2Loop (mulI a a) r n (k + 1)
      else if n < powidf2Mask (k + 1) then mulI r (mulI a a)
      else powidf2Loop (mulI a a) (mulI r (mulI a a)) n (k + 1) := by
  rw [powidf2Loop]; simp only [show ¬ 32 < k by omega, ite_false]

theorem powidf2Trail_step {a n : BitVec 64} {k : Nat} (hk : k ≤ 32) :
    powidf2Trail a n k =
      if n &&& powidf2Mask k = 0#64 then powidf2Trail (mulI a a) n (k + 1)
      else powidf2Rest (mulI a a) n (k + 1) := by
  rw [powidf2Trail]; simp only [show ¬ 32 < k by omega, ite_false]

end Builtins.Float.Powidf2
