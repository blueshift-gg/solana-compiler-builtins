import Builtins.Float.Muldf3.Impl
import Builtins.Float.Divdf3.Impl
import Ieee754.Binary64.Powi

/-!
# `__powidf2`: the transcription

`powidf2Impl a b` is what the bytecode of `src/float/powidf2.rs` computes, in terms of the
transcriptions of its callees (`Muldf3.muldf3Impl`, `Divdf3.divdf3Impl`): the exponent's
trailing zero bits square `a` (`powidf2Trail`), its lowest set bit sets `r = a`, and the
main loop (`powidf2Loop`) squares `a` once per further bit and multiplies `r` by it where
the bit is set; a negative `b` takes `1 / r`. The registers keep `n` as a `BitVec 64`
(`|b| < 2^32`), which the loops shift right (`n >>> 1`) and test (`n &&& 2`, `n ≤ 1`) as the
bytecode does.
-/

namespace Builtins.Float.Powidf2

open Ieee754.Binary64 (oneBits)

/-- `__muldf3`'s transcription. -/
abbrev mulI (a b : BitVec 64) : BitVec 64 := Muldf3.muldf3Impl a b

/-- The main loop from the power `a`, the accumulator `r` and the bits `n` left, the lowest
one already taken: while `n ≥ 2`, square `a`, multiply `r` by it if bit 1 of `n` is set,
and shift `n`. -/
def powidf2Loop (a r n : BitVec 64) : BitVec 64 :=
  if n ≤ 1#64 then r
  else
    let a' := mulI a a
    powidf2Loop a' (if n &&& 2#64 = 0#64 then r else mulI r a') (n >>> 1)
termination_by n.toNat
decreasing_by
  simp only [BitVec.not_le] at *
  rw [BitVec.toNat_ushiftRight]
  simp only [Nat.shiftRight_eq_div_pow, Nat.pow_one]
  rw [BitVec.lt_def] at *
  simp at *
  omega

/-- The trailing-zero loop: square `a` until the lowest bit of `n` (`≠ 0`) is set, then
`r = a` and the main loop. -/
def powidf2Trail (a n : BitVec 64) : BitVec 64 :=
  if n = 0#64 then a
  else if n &&& 1#64 = 0#64 then powidf2Trail (mulI a a) (n >>> 1)
  else powidf2Loop a a n
termination_by n.toNat
decreasing_by
  rw [BitVec.toNat_ushiftRight]
  simp only [Nat.shiftRight_eq_div_pow, Nat.pow_one]
  have : n.toNat ≠ 0 := fun h => by apply ‹¬n = 0#64›; exact BitVec.eq_of_toNat_eq (by simp [h])
  omega

/-- The bytecode's result for the base `a` and the exponent register `b` (its low 32 bits,
an `i32`): `1` for `b = 0`, else the loops on `n = |b|`, and `1 / r` for a negative `b`. -/
def powidf2Impl (a : BitVec 64) (b : BitVec 32) : BitVec 64 :=
  let n : BitVec 64 := BitVec.ofNat 64 b.toInt.natAbs
  if b.toInt < 0 then Divdf3.divdf3Impl oneBits (powidf2Trail a n)
  else if n = 0#64 then oneBits else powidf2Trail a n

end Builtins.Float.Powidf2
