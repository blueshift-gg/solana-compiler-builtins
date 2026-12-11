import Builtins.Float.F32Conv

/-!
# `__floatundisf`, layer 2: the unsigned conversion from the bytecode's branches

`u64Bits_val`: the three paths of the bytecode's `u64_bits` (the lower search below `2^31`,
the upper search below `2^63`, the halving from `2^63`) are the model's rounding of `x`. Shared
by `__floatundisf` (`Builtins/Float/Floatundisf/General.lean`) and `__floatdisf`
(`Builtins/Float/Floatdisf/General.lean`), which inline it, in a module of its own so that
neither proof depends on the other's code.
-/

namespace Builtins.Float

open Ieee754

/-- `(-1).slt x` is `x < 2^63`. -/
theorem neg_one_slt (x : BitVec 64) : (-1#64).slt x = decide (x.toNat < 2 ^ 63) := by
  rw [BitVec.slt_eq_decide, BitVec.toInt_eq_toNat_cond x]
  simp only [show (-1#64).toInt = -1 from rfl]
  apply decide_eq_decide.2
  split <;> omega

/-- The unsigned conversion, from the bytecode's branches: below `2^31` the lower search,
from `2^63` the halving, in between the upper search, each the model's rounding of `x`
under the sign `s` (`e` the exponent fields under that sign). -/
theorem u64Bits_val (z s : Bool) (x : BitVec 64) (e32 e64 eh : BitVec 64)
    (h32 : e32.toNat = Binary32.signBit s + 157 * 2 ^ 23)
    (h64 : e64.toNat = Binary32.signBit s + 188 * 2 ^ 23)
    (hh : eh.toNat = Binary32.signBit s + 189 * 2 ^ 23) (h0 : x.toNat ≠ 0) :
    (if 0x7fffffff#64 < x then
      if (-1#64).slt x then n64Bits x e64 else n64Half x eh
    else n32Bits z x e32) = (Binary32.roundExact s x.toNat 0).setWidth 64 := by
  have hx := x.isLt
  by_cases h1 : 0x7fffffff#64 < x
  · have h1' : 0x7fffffff < x.toNat := h1
    rw [ite_eq_left h1, neg_one_slt]
    by_cases h2 : x.toNat < 2 ^ 63
    · rw [ite_eq_left (by simp [h2]), n64Bits_val s x e64 h64 (by omega) h2]
    · rw [ite_eq_right (by simp [h2]), n64Half_val s x eh hh (by omega)]
  · have h1' : ¬ 0x7fffffff < x.toNat := h1
    rw [ite_eq_right h1, n32Bits_val z s x e32 h32 h0 (by omega)]

end Builtins.Float
