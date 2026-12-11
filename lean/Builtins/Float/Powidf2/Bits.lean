import Builtins.Float.Powidf2.Impl
import Builtins.Float.Powidf2.Spec

/-!
# `__powidf2`: the exponent register

The bytecode reads the `i32` exponent from the low half of `r2`: its sign as
`(r2 <<< 32).sshiftRight 32 <s 0`, and `n = |b|` as `r2 <<< 32 >>> 32` (`b ≥ 0`) or
`(-r2) <<< 32 >>> 32` (`b < 0`), whose lowest bit is that of `r2` or `-r2`. These lemmas
state each as a function of `b = r2.setWidth 32` alone (`powidf2Abs`), whatever the high
half of `r2`.
-/

namespace Builtins.Float.Powidf2

/-- `|b|` for the exponent register `x` (`b` its low half, an `i32`), as a register. -/
def powidf2Abs (x : BitVec 64) : BitVec 64 := BitVec.ofNat 64 (x.setWidth 32).toInt.natAbs

/-- `b.toInt` from the low half's bits. -/
theorem powidf2_toInt (x : BitVec 64) :
    (x.setWidth 32).toInt = if x.toNat % 2 ^ 32 < 2 ^ 31 then (x.toNat % 2 ^ 32 : Int)
      else (x.toNat % 2 ^ 32 : Int) - 2 ^ 32 := by
  rw [BitVec.toInt_eq_toNat_cond, BitVec.toNat_setWidth]
  split <;> split <;> omega

theorem powidf2_neg_iff (x : BitVec 64) :
    (x.setWidth 32).toInt < 0 ↔ 2 ^ 31 ≤ x.toNat % 2 ^ 32 := by
  rw [powidf2_toInt]
  split <;> omega

theorem powidf2Abs_toNat (x : BitVec 64) :
    (powidf2Abs x).toNat = if x.toNat % 2 ^ 32 < 2 ^ 31 then x.toNat % 2 ^ 32
      else 2 ^ 32 - x.toNat % 2 ^ 32 := by
  unfold powidf2Abs
  rw [BitVec.toNat_ofNat, powidf2_toInt]
  split <;> omega

/-- The sign test of the bytecode. -/
theorem powidf2_slt (x : BitVec 64) :
    ((x <<< 32).sshiftRight 32).slt 0#64 = decide ((x.setWidth 32).toInt < 0) := by
  rw [Bool.eq_iff_iff, BitVec.slt_zero_iff_msb_cond, decide_eq_true_eq, powidf2_neg_iff,
    BitVec.msb_sshiftRight, BitVec.msb_eq_decide, BitVec.toNat_shiftLeft, Nat.shiftLeft_eq]
  simp only [decide_eq_true_eq]
  omega

/-- `n` for `b ≥ 0`. -/
theorem powidf2_shr_pos (x : BitVec 64) (h : ¬ (x.setWidth 32).toInt < 0) :
    x <<< 32 >>> 32 = powidf2Abs x := by
  rw [powidf2_neg_iff] at h
  apply BitVec.eq_of_toNat_eq
  rw [powidf2Abs_toNat, BitVec.toNat_ushiftRight, BitVec.toNat_shiftLeft, Nat.shiftLeft_eq,
    Nat.shiftRight_eq_div_pow]
  split <;> omega

/-- `n` for `b < 0`. -/
theorem powidf2_shr_neg (x : BitVec 64) (h : (x.setWidth 32).toInt < 0) :
    (-x) <<< 32 >>> 32 = powidf2Abs x := by
  rw [powidf2_neg_iff] at h
  apply BitVec.eq_of_toNat_eq
  rw [powidf2Abs_toNat, BitVec.toNat_ushiftRight, BitVec.toNat_shiftLeft, Nat.shiftLeft_eq,
    Nat.shiftRight_eq_div_pow, BitVec.toNat_neg]
  have := x.isLt
  split <;> omega

theorem powidf2Abs_and_one (x : BitVec 64) :
    powidf2Abs x &&& 1#64 = 0#64 ↔ x.toNat % 2 = 0 := by
  rw [← BitVec.toNat_inj, BitVec.toNat_and, powidf2Abs_toNat]
  simp only [BitVec.toNat_ofNat]
  rw [Nat.and_one_is_mod]
  split <;> omega

/-- The parity test, `b ≥ 0`. -/
theorem powidf2_and_one_pos (x : BitVec 64) :
    x &&& 1#64 = 0#64 ↔ powidf2Abs x &&& 1#64 = 0#64 := by
  rw [powidf2Abs_and_one, ← BitVec.toNat_inj, BitVec.toNat_and]
  simp only [BitVec.toNat_ofNat]
  rw [Nat.and_one_is_mod]
  all_goals omega

/-- The parity test, `b < 0`. -/
theorem powidf2_and_one_neg (x : BitVec 64) :
    (-x) &&& 1#64 = 0#64 ↔ powidf2Abs x &&& 1#64 = 0#64 := by
  rw [powidf2Abs_and_one, ← BitVec.toNat_inj, BitVec.toNat_and, BitVec.toNat_neg]
  simp only [BitVec.toNat_ofNat]
  rw [Nat.and_one_is_mod]
  have := x.isLt
  omega

theorem powidf2Abs_ne_zero_of_neg (x : BitVec 64) (h : (x.setWidth 32).toInt < 0) :
    powidf2Abs x ≠ 0#64 := by
  rw [powidf2_neg_iff] at h
  intro h0
  have := congrArg BitVec.toNat h0
  rw [powidf2Abs_toNat] at this
  simp at this
  split at this <;> omega

theorem powidf2Abs_lt (x : BitVec 64) : (powidf2Abs x).toNat ≤ 2 ^ 31 := by
  rw [powidf2Abs_toNat]; split <;> omega

end Builtins.Float.Powidf2

namespace Builtins.Float.Powidf2

open Ieee754.Binary64 (oneBits)

theorem powidf2_and_one_iff (y : BitVec 64) : y &&& 1#64 = 0#64 ↔ y.toNat % 2 = 0 := by
  rw [← BitVec.toNat_inj, BitVec.toNat_and]
  simp only [BitVec.toNat_ofNat]
  rw [Nat.and_one_is_mod]
  all_goals omega

theorem powidf2_and_two_iff (y : BitVec 64) : y &&& 2#64 = 0#64 ↔ y.toNat / 2 % 2 = 0 := by
  rw [← BitVec.toNat_inj, BitVec.toNat_and]
  simp only [BitVec.toNat_ofNat]
  have h1 := Nat.and_div_two_pow (a := y.toNat) (b := 2) (n := 1)
  have h2 := Nat.and_mod_two_pow (a := y.toNat) (b := 2) (n := 1)
  simp only [Nat.pow_one, Nat.div_self (by omega : 0 < 2), Nat.mod_self, Nat.and_one_is_mod,
    Nat.and_zero] at h1 h2
  simp only [Nat.reducePow, Nat.reduceMod]
  omega

theorem powidf2_toNat_shr1 (y : BitVec 64) : (y >>> 1).toNat = y.toNat / 2 := by
  rw [BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow, Nat.pow_one]

theorem powidf2Abs_toNat' (x : BitVec 64) : (powidf2Abs x).toNat = (x.setWidth 32).toInt.natAbs := by
  unfold powidf2Abs
  rw [BitVec.toNat_ofNat]
  apply Nat.mod_eq_of_lt
  have := powidf2Abs_lt x
  rw [powidf2Abs, BitVec.toNat_ofNat] at this
  have h : (x.setWidth 32).toInt.natAbs ≤ 2 ^ 31 := by
    rw [powidf2_toInt]; split <;> omega
  omega

/-! ## Unfolding the transcription one round -/

theorem powidf2Loop_done {a r n : BitVec 64} (h : n ≤ 1#64) : powidf2Loop a r n = r := by
  rw [powidf2Loop]; simp [h]

theorem powidf2Loop_step {a r n : BitVec 64} (h : ¬ n ≤ 1#64) :
    powidf2Loop a r n =
      powidf2Loop (mulI a a) (if n &&& 2#64 = 0#64 then r else mulI r (mulI a a)) (n >>> 1) := by
  rw [powidf2Loop]; simp only [h, ite_false]

theorem powidf2Trail_odd {a n : BitVec 64} (h0 : n ≠ 0#64) (h : ¬ n &&& 1#64 = 0#64) :
    powidf2Trail a n = powidf2Loop a a n := by
  rw [powidf2Trail]; simp [h0, h]

theorem powidf2Trail_even {a n : BitVec 64} (h0 : n ≠ 0#64) (h : n &&& 1#64 = 0#64) :
    powidf2Trail a n = powidf2Trail (mulI a a) (n >>> 1) := by
  rw [powidf2Trail]; simp [h0, h]

/-- `powidf2Impl` on the exponent register `x`. -/
theorem powidf2Impl_reg (a x : BitVec 64) :
    powidf2Impl a (x.setWidth 32) =
      if (x.setWidth 32).toInt < 0 then Divdf3.divdf3Impl oneBits (powidf2Trail a (powidf2Abs x))
      else if powidf2Abs x = 0#64 then oneBits else powidf2Trail a (powidf2Abs x) := rfl

end Builtins.Float.Powidf2

namespace Builtins.Float.Powidf2

/-- `powidf2_shr_pos` after the symbolic execution's `simp` (on `toNat`). -/
theorem powidf2_nat_pos (x : BitVec 64) (h : ¬ (x.setWidth 32).toInt < 0) :
    ((x.toNat <<< 32 % 18446744073709551616) >>> 32) = (powidf2Abs x).toNat := by
  have := congrArg BitVec.toNat (powidf2_shr_pos x h)
  rw [BitVec.toNat_ushiftRight, BitVec.toNat_shiftLeft] at this
  exact this

/-- `powidf2_shr_neg` after the symbolic execution's `simp` (on `toNat`). -/
theorem powidf2_nat_neg (x : BitVec 64) (h : (x.setWidth 32).toInt < 0) :
    ((((18446744073709551616 - x.toNat) % 18446744073709551616) <<< 32 % 18446744073709551616)
      >>> 32) = (powidf2Abs x).toNat := by
  have := congrArg BitVec.toNat (powidf2_shr_neg x h)
  rw [BitVec.toNat_ushiftRight, BitVec.toNat_shiftLeft, BitVec.toNat_neg] at this
  exact this

theorem powidf2Abs_eq_zero_iff (x : BitVec 64) : powidf2Abs x = 0#64 ↔ (powidf2Abs x).toNat = 0 := by
  rw [← BitVec.toNat_inj]; simp

end Builtins.Float.Powidf2

namespace Builtins.Float.Powidf2

/-! ## The parity of `|b|` -/

theorem powidf2Abs_odd {x : BitVec 64} (h : ¬ powidf2Abs x &&& 1#64 = 0#64) :
    (powidf2Abs x).toNat % 2 = 1 := by
  rw [powidf2_and_one_iff] at h; omega

theorem powidf2Abs_even {x : BitVec 64} (h : powidf2Abs x &&& 1#64 = 0#64) :
    (powidf2Abs x).toNat % 2 = 0 := by
  rwa [powidf2_and_one_iff] at h

end Builtins.Float.Powidf2

namespace Builtins.Float.Powidf2

theorem powidf2Loop_done' {a r n : BitVec 64} (h : n < 2#64) : powidf2Loop a r n = r :=
  powidf2Loop_done (by bv_omega)

theorem powidf2Loop_step' {a r n : BitVec 64} (h : 2#64 ≤ n) :
    powidf2Loop a r n =
      powidf2Loop (mulI a a) (if n &&& 2#64 = 0#64 then r else mulI r (mulI a a)) (n >>> 1) :=
  powidf2Loop_step (by bv_omega)

end Builtins.Float.Powidf2

namespace Builtins.Float.Powidf2

/-! ## The loops' rounds, on the bytecode's path conditions -/

theorem powidf2_shr_and_one (n : BitVec 64) : (n >>> 1) &&& 1#64 = 0#64 ↔ n &&& 2#64 = 0#64 := by
  rw [powidf2_and_one_iff, powidf2_and_two_iff, powidf2_toNat_shr1]

theorem powidf2_shr_ne_zero {n : BitVec 64} (h : ¬ n &&& 2#64 = 0#64) : n >>> 1 ≠ 0#64 := by
  rw [powidf2_and_two_iff] at h
  intro h0
  have := congrArg BitVec.toNat h0
  rw [powidf2_toNat_shr1] at this
  simp at this
  omega

theorem powidf2_shr_ne_zero' {n : BitVec 64} (hne : n ≠ 0#64) (hev : n &&& 1#64 = 0#64) :
    n >>> 1 ≠ 0#64 := by
  rw [powidf2_and_one_iff] at hev
  intro h0
  have := congrArg BitVec.toNat h0
  rw [powidf2_toNat_shr1] at this
  apply hne; apply BitVec.eq_of_toNat_eq; simp at this ⊢; omega

/-- A round of the trailing-zero loop that ends it: bit 1 of `n` is set. -/
theorem powidf2Trail_next_odd {a n : BitVec 64} (hne : n ≠ 0#64) (hev : n &&& 1#64 = 0#64)
    (h2 : ¬ n &&& 2#64 = 0#64) :
    powidf2Trail a n = powidf2Loop (mulI a a) (mulI a a) (n >>> 1) := by
  rw [powidf2Trail_even hne hev, powidf2Trail_odd (powidf2_shr_ne_zero h2)
    (by rw [powidf2_shr_and_one]; exact h2)]

theorem powidf2_toNat_shr1' (n : BitVec 64) : n.toNat >>> 1 = (n >>> 1).toNat := by
  rw [powidf2_toNat_shr1, Nat.shiftRight_eq_div_pow, Nat.pow_one]

end Builtins.Float.Powidf2

namespace Builtins.Float.Powidf2

theorem powidf2Loop_done_shr {a r n : BitVec 64} (h : n ≤ 3#64) : powidf2Loop a r (n >>> 1) = r :=
  powidf2Loop_done (by bv_omega)

theorem powidf2_shr_ge {n : BitVec 64} (h : 3#64 < n) : 2#64 ≤ n >>> 1 := by bv_omega

end Builtins.Float.Powidf2
