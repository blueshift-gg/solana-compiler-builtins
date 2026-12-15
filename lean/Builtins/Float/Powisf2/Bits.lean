import Builtins.Float.Powisf2.Impl
import Builtins.Float.Powisf2.Spec

/-!
# `__powisf2`: the exponent register

The bytecode reads the `i32` exponent from the low half of `r2`: its sign as
`(r2 <<< 32).sshiftRight 32 <s 0`, and `n = |b|` as `r2 <<< 32 >>> 32` (`b ≥ 0`) or
`(-r2) <<< 32 >>> 32` (`b < 0`), whose lowest bit is that of `r2` or `-r2`. These lemmas
state each as a function of `b = r2.setWidth 32` alone (`powisf2Abs`), whatever the high
half of `r2`.
-/

namespace Builtins.Float.Powisf2

/-- `|b|` for the exponent register `x` (`b` its low half, an `i32`), as a register. -/
def powisf2Abs (x : BitVec 64) : BitVec 64 := BitVec.ofNat 64 (x.setWidth 32).toInt.natAbs

/-- `b.toInt` from the low half's bits. -/
theorem powisf2_toInt (x : BitVec 64) :
    (x.setWidth 32).toInt = if x.toNat % 2 ^ 32 < 2 ^ 31 then (x.toNat % 2 ^ 32 : Int)
      else (x.toNat % 2 ^ 32 : Int) - 2 ^ 32 := by
  rw [BitVec.toInt_eq_toNat_cond, BitVec.toNat_setWidth]
  split <;> split <;> omega

theorem powisf2_neg_iff (x : BitVec 64) :
    (x.setWidth 32).toInt < 0 ↔ 2 ^ 31 ≤ x.toNat % 2 ^ 32 := by
  rw [powisf2_toInt]
  split <;> omega

theorem powisf2Abs_toNat (x : BitVec 64) :
    (powisf2Abs x).toNat = if x.toNat % 2 ^ 32 < 2 ^ 31 then x.toNat % 2 ^ 32
      else 2 ^ 32 - x.toNat % 2 ^ 32 := by
  unfold powisf2Abs
  rw [BitVec.toNat_ofNat, powisf2_toInt]
  split <;> omega

/-- The sign test of the bytecode. -/
theorem powisf2_slt (x : BitVec 64) :
    ((x <<< 32).sshiftRight 32).slt 0#64 = decide ((x.setWidth 32).toInt < 0) := by
  rw [Bool.eq_iff_iff, BitVec.slt_zero_iff_msb_cond, decide_eq_true_eq, powisf2_neg_iff,
    BitVec.msb_sshiftRight, BitVec.msb_eq_decide, BitVec.toNat_shiftLeft, Nat.shiftLeft_eq]
  simp only [decide_eq_true_eq]
  omega

/-- `n` for `b ≥ 0`. -/
theorem powisf2_shr_pos (x : BitVec 64) (h : ¬ (x.setWidth 32).toInt < 0) :
    x <<< 32 >>> 32 = powisf2Abs x := by
  rw [powisf2_neg_iff] at h
  apply BitVec.eq_of_toNat_eq
  rw [powisf2Abs_toNat, BitVec.toNat_ushiftRight, BitVec.toNat_shiftLeft, Nat.shiftLeft_eq,
    Nat.shiftRight_eq_div_pow]
  split <;> omega

/-- `n` for `b < 0`. -/
theorem powisf2_shr_neg (x : BitVec 64) (h : (x.setWidth 32).toInt < 0) :
    (-x) <<< 32 >>> 32 = powisf2Abs x := by
  rw [powisf2_neg_iff] at h
  apply BitVec.eq_of_toNat_eq
  rw [powisf2Abs_toNat, BitVec.toNat_ushiftRight, BitVec.toNat_shiftLeft, Nat.shiftLeft_eq,
    Nat.shiftRight_eq_div_pow, BitVec.toNat_neg]
  have := x.isLt
  split <;> omega

theorem powisf2Abs_and_one (x : BitVec 64) :
    powisf2Abs x &&& 1#64 = 0#64 ↔ x.toNat % 2 = 0 := by
  rw [← BitVec.toNat_inj, BitVec.toNat_and, powisf2Abs_toNat]
  simp only [BitVec.toNat_ofNat]
  rw [Nat.and_one_is_mod]
  split <;> omega

/-- The parity test, `b ≥ 0`. -/
theorem powisf2_and_one_pos (x : BitVec 64) :
    x &&& 1#64 = 0#64 ↔ powisf2Abs x &&& 1#64 = 0#64 := by
  rw [powisf2Abs_and_one, ← BitVec.toNat_inj, BitVec.toNat_and]
  simp only [BitVec.toNat_ofNat]
  rw [Nat.and_one_is_mod]
  all_goals omega

/-- The parity test, `b < 0`. -/
theorem powisf2_and_one_neg (x : BitVec 64) :
    (-x) &&& 1#64 = 0#64 ↔ powisf2Abs x &&& 1#64 = 0#64 := by
  rw [powisf2Abs_and_one, ← BitVec.toNat_inj, BitVec.toNat_and, BitVec.toNat_neg]
  simp only [BitVec.toNat_ofNat]
  rw [Nat.and_one_is_mod]
  have := x.isLt
  omega

theorem powisf2Abs_ne_zero_of_neg (x : BitVec 64) (h : (x.setWidth 32).toInt < 0) :
    powisf2Abs x ≠ 0#64 := by
  rw [powisf2_neg_iff] at h
  intro h0
  have := congrArg BitVec.toNat h0
  rw [powisf2Abs_toNat] at this
  simp at this
  split at this <;> omega

theorem powisf2Abs_lt (x : BitVec 64) : (powisf2Abs x).toNat ≤ 2 ^ 31 := by
  rw [powisf2Abs_toNat]; split <;> omega

end Builtins.Float.Powisf2

namespace Builtins.Float.Powisf2


theorem powisf2_and_one_iff (y : BitVec 64) : y &&& 1#64 = 0#64 ↔ y.toNat % 2 = 0 := by
  rw [← BitVec.toNat_inj, BitVec.toNat_and]
  simp only [BitVec.toNat_ofNat]
  rw [Nat.and_one_is_mod]
  all_goals omega

theorem powisf2_and_two_iff (y : BitVec 64) : y &&& 2#64 = 0#64 ↔ y.toNat / 2 % 2 = 0 := by
  rw [← BitVec.toNat_inj, BitVec.toNat_and]
  simp only [BitVec.toNat_ofNat]
  have h1 := Nat.and_div_two_pow (a := y.toNat) (b := 2) (n := 1)
  have h2 := Nat.and_mod_two_pow (a := y.toNat) (b := 2) (n := 1)
  simp only [Nat.pow_one, Nat.div_self (by omega : 0 < 2), Nat.mod_self, Nat.and_one_is_mod,
    Nat.and_zero] at h1 h2
  simp only [Nat.reducePow, Nat.reduceMod]
  omega

theorem powisf2_toNat_shr1 (y : BitVec 64) : (y >>> 1).toNat = y.toNat / 2 := by
  rw [BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow, Nat.pow_one]

theorem powisf2Abs_toNat' (x : BitVec 64) : (powisf2Abs x).toNat = (x.setWidth 32).toInt.natAbs := by
  unfold powisf2Abs
  rw [BitVec.toNat_ofNat]
  apply Nat.mod_eq_of_lt
  have := powisf2Abs_lt x
  rw [powisf2Abs, BitVec.toNat_ofNat] at this
  have h : (x.setWidth 32).toInt.natAbs ≤ 2 ^ 31 := by
    rw [powisf2_toInt]; split <;> omega
  omega

end Builtins.Float.Powisf2

namespace Builtins.Float.Powisf2

/-- `powisf2_shr_pos` after the symbolic execution's `simp` (on `toNat`). -/
theorem powisf2_nat_pos (x : BitVec 64) (h : ¬ (x.setWidth 32).toInt < 0) :
    ((x.toNat <<< 32 % 18446744073709551616) >>> 32) = (powisf2Abs x).toNat := by
  have := congrArg BitVec.toNat (powisf2_shr_pos x h)
  rw [BitVec.toNat_ushiftRight, BitVec.toNat_shiftLeft] at this
  exact this

/-- `powisf2_shr_neg` after the symbolic execution's `simp` (on `toNat`). -/
theorem powisf2_nat_neg (x : BitVec 64) (h : (x.setWidth 32).toInt < 0) :
    ((((18446744073709551616 - x.toNat) % 18446744073709551616) <<< 32 % 18446744073709551616)
      >>> 32) = (powisf2Abs x).toNat := by
  have := congrArg BitVec.toNat (powisf2_shr_neg x h)
  rw [BitVec.toNat_ushiftRight, BitVec.toNat_shiftLeft, BitVec.toNat_neg] at this
  exact this

/-! ## The bit mask `2^k` -/

/-- The bit `k` of the mask register `m = 2^k`. -/
def powisfLog (m : BitVec 64) : Nat := m.toNat.log2

theorem powisfMask_toNat {k : Nat} (hk : k < 64) : (powisfMask k).toNat = 2 ^ k := by
  rw [BitVec.toNat_ofNat]; exact Nat.mod_eq_of_lt (Nat.pow_lt_pow_right (by decide) hk)

theorem powisfLog_mask {k : Nat} (hk : k < 64) : powisfLog (powisfMask k) = k := by
  unfold powisfLog; rw [powisfMask_toNat hk, Nat.log2_two_pow]

theorem powisfMask_shl (k : Nat) : powisfMask k <<< 1 = powisfMask (k + 1) := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_shiftLeft, BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.shiftLeft_eq,
    Nat.pow_one, Nat.mod_mul_mod, ← Nat.pow_succ]

theorem powisfMask_two : (2#64 : BitVec 64) = powisfMask 1 := rfl

theorem powisfLog_two : powisfLog 2#64 = 1 := by decide

theorem powisf_and_mask_iff (n : BitVec 64) {k : Nat} (hk : k < 64) :
    n &&& powisfMask k = 0#64 ↔ n.toNat / 2 ^ k % 2 = 0 := by
  rw [← BitVec.toNat_inj, BitVec.toNat_and, powisfMask_toNat hk]
  simp only [BitVec.toNat_ofNat, Nat.zero_mod]
  constructor
  · intro h
    have h' : (n.toNat &&& 2 ^ k).testBit k = (0 : Nat).testBit k := by rw [h]
    rw [Nat.testBit_and, Nat.testBit_two_pow_self, Bool.and_true, Nat.zero_testBit,
      Nat.testBit_eq_decide_div_mod_eq, decide_eq_false_iff_not] at h'
    omega
  · intro h
    apply Nat.eq_of_testBit_eq; intro i
    simp only [Nat.testBit_and, Nat.testBit_two_pow, Nat.zero_testBit]
    by_cases hi : k = i
    · subst hi
      simp only [decide_true, Bool.and_true, Nat.testBit_eq_decide_div_mod_eq,
        decide_eq_false_iff_not]
      omega
    · simp [hi]

theorem powisf_mask_and_iff (n : BitVec 64) {k : Nat} (hk : k < 64) :
    powisfMask k &&& n = 0#64 ↔ n.toNat / 2 ^ k % 2 = 0 := by
  rw [BitVec.and_comm]; exact powisf_and_mask_iff n hk

theorem powisf_lt_mask_iff (n : BitVec 64) {k : Nat} (hk : k < 64) :
    n < powisfMask k ↔ n.toNat < 2 ^ k := by
  rw [BitVec.lt_def, powisfMask_toNat hk]

/-- `2^k ≤ N`, `N < 2^32`: `k < 32`. -/
theorem powisf_k_lt {N k : Nat} (h1 : 2 ^ k ≤ N) (h2 : N < 2 ^ 32) : k < 32 := by
  rcases Nat.lt_or_ge k 32 with hk | hk
  · exact hk
  · have : 2 ^ 32 ≤ 2 ^ k := Nat.pow_le_pow_right (by decide) hk
    omega

/-- A trailing-zero round: bits below `k` and bit `k` clear, so bits below `k + 1` clear. -/
theorem powisf_mod_succ {N k : Nat} (h1 : N % 2 ^ k = 0) (h2 : N / 2 ^ k % 2 = 0) :
    N % 2 ^ (k + 1) = 0 := by
  rw [Nat.pow_succ, Nat.mod_mul]
  rw [h1, h2]; simp

/-- `N ≠ 0` with its bits below `k` clear is at least `2^k`. -/
theorem powisf_le_of_mod {N k : Nat} (h0 : N ≠ 0) (h1 : N % 2 ^ k = 0) : 2 ^ k ≤ N :=
  Nat.le_of_dvd (by omega) (Nat.dvd_of_mod_eq_zero h1)

/-- A zero bit `k` of `N ≥ 2^k`: `N ≥ 2^(k + 1)`. -/
theorem powisf_le_succ {N k : Nat} (h1 : 2 ^ k ≤ N) (h2 : N / 2 ^ k % 2 = 0) :
    2 ^ (k + 1) ≤ N := by
  have hq : 1 ≤ N / 2 ^ k := (Nat.le_div_iff_mul_le (Nat.two_pow_pos k)).2 (by omega)
  have hq2 : 2 ≤ N / 2 ^ k := by omega
  have := (Nat.le_div_iff_mul_le (Nat.two_pow_pos k)).1 hq2
  rw [Nat.pow_succ]; omega

end Builtins.Float.Powisf2

namespace Builtins.Float.Powisf2

theorem powisfMask_one : powisfMask 1 = 2#64 := rfl

end Builtins.Float.Powisf2

namespace Builtins.Float.Powisf2

/-- The bytecode tests `m &&& n`, the transcription `n &&& m`. -/
theorem psf_mask_and_comm (k : Nat) (n : BitVec 64) : powisfMask k &&& n = n &&& powisfMask k :=
  BitVec.and_comm _ _

end Builtins.Float.Powisf2
