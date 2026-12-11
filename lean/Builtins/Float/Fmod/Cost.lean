import Builtins.Float.Fmod.Annot
import Builtins.Float.Fmod.Math
import Sbpf.Symbolic

/-!
# `fmod`: the CU bound on the entry's paths

`fmodCost` (the spec's bound) in the terms of the bytecode's registers at the loops,
for the entry obligation of `Builtins/Float/Fmod.lean`.
-/
open Ieee754.Binary64
namespace Builtins.Float

theorem fmodCost_normal (x y : BitVec 64) (hx : 0x10000000000000#64 ≤ x &&& 0x7fffffffffffffff#64)
    (hy : 0xfffffffffffff#64 < y &&& 0x7fffffffffffffff#64)
    (hle : y &&& 0x7fffffffffffffff#64 ≤ x &&& 0x7fffffffffffffff#64) :
    fmodCost x y = 43 + 18 * ((((x &&& 0x7fffffffffffffff#64) >>> 52) +
        ((((y &&& 0x7fffffffffffffff#64) >>> 52) + 0xffffffffffffffff#64) ^^^ 0xffffffffffffffff#64)).toNat / 88) +
      4 * ((((x &&& 0x7fffffffffffffff#64) >>> 52) +
        ((((y &&& 0x7fffffffffffffff#64) >>> 52) + 0xffffffffffffffff#64) ^^^ 0xffffffffffffffff#64)).toNat % 88 / 11) +
      fmodNormMax (((y &&& 0x7fffffffffffffff#64) >>> 52) + 0xffffffffffffffff#64).toNat := by
  unfold fmodCost
  rw [fmod_biasedExp x, fmod_biasedExp y]
  generalize x &&& 0x7fffffffffffffff#64 = u at *
  generalize y &&& 0x7fffffffffffffff#64 = v at *
  have hu := u.isLt
  simp only [Sbpf.toNat_add', BitVec.toNat_ushiftRight, fmod_toNat_not, BitVec.toNat_ofNat]
  simp only [BitVec.le_def, BitVec.lt_def, BitVec.toNat_ofNat] at hx hy hle
  have h1 : v.toNat >>> 52 = v.toNat / 2 ^ 52 := Nat.shiftRight_eq_div_pow _ _
  have h2 : u.toNat >>> 52 = u.toNat / 2 ^ 52 := Nat.shiftRight_eq_div_pow _ _
  rw [h1, h2]
  have : v.toNat / 2 ^ 52 ≤ u.toNat / 2 ^ 52 := Nat.div_le_div_right hle
  have : 1 ≤ v.toNat / 2 ^ 52 := (Nat.le_div_iff_mul_le (by decide)).2 (by omega)
  have : u.toNat / 2 ^ 52 < 2 ^ 12 := (Nat.div_lt_iff_lt_mul (by decide)).2 (by omega)
  have e1 : (v.toNat / 2 ^ 52 + 18446744073709551615) % 2 ^ 64 = v.toNat / 2 ^ 52 - 1 := by omega
  rw [e1]
  have e2 : (u.toNat / 2 ^ 52 + (2 ^ 64 - 1 - (v.toNat / 2 ^ 52 - 1))) % 2 ^ 64 =
      u.toNat / 2 ^ 52 - 1 - (v.toNat / 2 ^ 52 - 1) := by omega
  rw [e2]
  have : ¬ v.toNat / 2 ^ 52 = 0 := by omega
  simp [this]

theorem fmodCost_sub (x y : BitVec 64) (hx : 0x10000000000000#64 ≤ x &&& 0x7fffffffffffffff#64)
    (hy : y &&& 0x7fffffffffffffff#64 ≤ 0xfffffffffffff#64) :
    fmodCost x y = 45 + 18 * ((((x &&& 0x7fffffffffffffff#64) >>> 52) +
        0xffffffffffffffff#64).toNat / 88) +
      4 * ((((x &&& 0x7fffffffffffffff#64) >>> 52) + 0xffffffffffffffff#64).toNat % 88 / 11) +
      fmodNormMax (0#64).toNat := by
  unfold fmodCost
  rw [fmod_biasedExp x, fmod_biasedExp y]
  generalize x &&& 0x7fffffffffffffff#64 = u at *
  generalize y &&& 0x7fffffffffffffff#64 = v at *
  have hu := u.isLt
  simp only [Sbpf.toNat_add', BitVec.toNat_ushiftRight, BitVec.toNat_ofNat]
  simp only [BitVec.le_def, BitVec.toNat_ofNat] at hx hy
  have h2 : u.toNat >>> 52 = u.toNat / 2 ^ 52 := Nat.shiftRight_eq_div_pow _ _
  rw [h2]
  have : v.toNat / 2 ^ 52 = 0 := (Nat.div_eq_zero_iff_lt (by decide)).2 (by omega)
  have : 1 ≤ u.toNat / 2 ^ 52 := (Nat.le_div_iff_mul_le (by decide)).2 (by omega)
  have : u.toNat / 2 ^ 52 < 2 ^ 12 := (Nat.div_lt_iff_lt_mul (by decide)).2 (by omega)
  have e2 : (u.toNat / 2 ^ 52 + (2 ^ 64 - 1)) % 2 ^ 64 = u.toNat / 2 ^ 52 - 1 := by omega
  simp only [Nat.reduceMod, Nat.reducePow] at e2 ⊢
  rw [e2]
  simp [*]

/-- The bound is at least 72: above every early exit. -/
theorem fmodCost_ge (x y : BitVec 64) : 72 ≤ fmodCost x y := by
  have := fmodNormMax_cases (biasedExp y - 1)
  simp only [fmodCost]
  split <;> omega

end Builtins.Float
