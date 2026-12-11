import Builtins.Float.Fmodf.Annot
import Sbpf.Symbolic

/-!
# `fmodf`: the CU bound on the entry's paths

`fmodfCost` (the spec's bound) in the terms of the bytecode's registers at the loop, for
the entry obligation of `Builtins/Float/Fmodf/Layer1.lean`: both operands normal, `x`
normal and `y` subnormal, both subnormal.
-/

namespace Builtins.Float

open Ieee754

theorem fmodf_toNat_abs (a : BitVec 64) :
    (a &&& 0x7fffffff#64).toNat = a.toNat % 2 ^ 31 := by
  rw [BitVec.toNat_and, show (0x7fffffff#64).toNat = 2 ^ 31 - 1 from rfl,
    Nat.and_two_pow_sub_one_eq_mod]

theorem fmodf_biasedExp (x : BitVec 64) :
    Binary32.biasedExp (f32Arg x) = (x &&& 0x7fffffff#64).toNat / 2 ^ 23 := by
  rw [fmodf_toNat_abs, Binary32.biasedExp, f32Arg, BitVec.toNat_setWidth]
  have := x.isLt
  omega

/-- The bound is at least 62: above every early exit. -/
theorem fmodfCost_ge (x y : BitVec 64) : 62 ≤ fmodfCost x y := by
  have := fmodfNormMax_cases (Binary32.biasedExp (f32Arg y) - 1)
  simp only [fmodfCost]
  split <;> split <;> omega

theorem fmodfCost_nn (x y : BitVec 64) (hx : 8388607#64 < x &&& 0x7fffffff#64)
    (hy : 8388607#64 < y &&& 0x7fffffff#64)
    (hle : y &&& 0x7fffffff#64 ≤ x &&& 0x7fffffff#64) :
    fmodfCost x y = 36 + 4 * (((x &&& 0x7fffffff#64) >>> 23 + 0xffffffffffffffff#64 -
        ((y &&& 0x7fffffff#64) >>> 23 + 0xffffffffffffffff#64)).toNat / 40) +
      fmodfNormMax ((y &&& 0x7fffffff#64) >>> 23 + 0xffffffffffffffff#64).toNat := by
  unfold fmodfCost
  rw [fmodf_biasedExp x, fmodf_biasedExp y]
  generalize x &&& 0x7fffffff#64 = u at *
  generalize y &&& 0x7fffffff#64 = v at *
  simp only [BitVec.le_def, BitVec.lt_def, BitVec.toNat_ofNat] at hx hy hle
  have hu := u.isLt
  have hv : v.toNat / 2 ^ 23 ≤ u.toNat / 2 ^ 23 := Nat.div_le_div_right hle
  have h1 : 1 ≤ v.toNat / 2 ^ 23 := (Nat.le_div_iff_mul_le (by decide)).2 (by omega)
  have e1 : ((v >>> 23) + 0xffffffffffffffff#64).toNat = v.toNat / 2 ^ 23 - 1 := by
    rw [Sbpf.toNat_add', BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow, BitVec.toNat_ofNat]
    omega
  have e2 : ((u >>> 23) + 0xffffffffffffffff#64).toNat = u.toNat / 2 ^ 23 - 1 := by
    rw [Sbpf.toNat_add', BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow, BitVec.toNat_ofNat]
    have : 1 ≤ u.toNat / 2 ^ 23 := Nat.le_trans h1 hv
    omega
  rw [BitVec.toNat_sub_of_le (by rw [BitVec.le_def, e1, e2]; omega), e1, e2]
  simp only [show ¬ v.toNat / 2 ^ 23 = 0 by omega, show ¬ u.toNat / 2 ^ 23 = 0 by omega,
    ite_false]

theorem fmodfCost_ns (x y : BitVec 64) (hx : 8388607#64 < x &&& 0x7fffffff#64)
    (hy : y &&& 0x7fffffff#64 ≤ 8388607#64) :
    fmodfCost x y = 38 + 4 * (((x &&& 0x7fffffff#64) >>> 23 + 0xffffffffffffffff#64).toNat / 40) +
      fmodfNormMax (0#64).toNat := by
  unfold fmodfCost
  rw [fmodf_biasedExp x, fmodf_biasedExp y]
  generalize x &&& 0x7fffffff#64 = u at *
  generalize y &&& 0x7fffffff#64 = v at *
  simp only [BitVec.le_def, BitVec.lt_def, BitVec.toNat_ofNat] at hx hy
  have hu := u.isLt
  have e2 : ((u >>> 23) + 0xffffffffffffffff#64).toNat = u.toNat / 2 ^ 23 - 1 := by
    rw [Sbpf.toNat_add', BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow, BitVec.toNat_ofNat]
    have : 1 ≤ u.toNat / 2 ^ 23 := (Nat.le_div_iff_mul_le (by decide)).2 (by omega)
    omega
  rw [e2]
  have : v.toNat / 2 ^ 23 = 0 := (Nat.div_eq_zero_iff_lt (by decide)).2 (by omega)
  have : ¬ u.toNat / 2 ^ 23 = 0 := by
    have : 1 ≤ u.toNat / 2 ^ 23 := (Nat.le_div_iff_mul_le (by decide)).2 (by omega)
    omega
  simp only [*, ite_true, ite_false, BitVec.toNat_ofNat, Nat.zero_sub, Nat.sub_zero, Nat.zero_mod]

theorem fmodfCost_ss (x y : BitVec 64) (hx : x &&& 0x7fffffff#64 ≤ 8388607#64)
    (hy : y &&& 0x7fffffff#64 ≤ 8388607#64) :
    fmodfCost x y = 40 + fmodfNormMax (0#64).toNat := by
  unfold fmodfCost
  rw [fmodf_biasedExp x, fmodf_biasedExp y]
  simp only [BitVec.le_def, BitVec.toNat_ofNat] at hx hy
  have : (x &&& 0x7fffffff#64).toNat / 2 ^ 23 = 0 := (Nat.div_eq_zero_iff_lt (by decide)).2 (by omega)
  have : (y &&& 0x7fffffff#64).toNat / 2 ^ 23 = 0 := (Nat.div_eq_zero_iff_lt (by decide)).2 (by omega)
  simp only [*, ite_true, BitVec.toNat_ofNat, Nat.zero_sub, Nat.sub_zero, Nat.zero_mod]

end Builtins.Float
