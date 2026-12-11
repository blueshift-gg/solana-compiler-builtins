import Builtins.Float.Sqrt.Impl

/-!
# `sqrt`: the subnormal normalization

`sqrtNorm_spec`: for a positive subnormal significand `0 < x < 2^52`, the binary search
of the bytecode (`sqrtNorm`, five `sqrtNormStep`s by 32, 16, 8, 4 and 2) shifts `x` up by
an even count `k ≤ 62` into `[2^52, 2^54)` and returns `-k` (`sqrtNorm_spec`). Each step
keeps the value in `[2^(54 - s), 2^54)` (`sqrtNormStep_spec`).
-/

namespace Builtins.Float

theorem sqrtNormStep_spec (s : Nat) (T sneg : BitVec 64) (p : BitVec 64 × BitVec 64)
    (X k lo : Nat) (hT : T.toNat + 1 = 2 ^ (54 - s)) (hsneg : sneg = 0#64 - BitVec.ofNat 64 s)
    (hs : s ≤ 54) (hlo : 2 ^ (54 - s) ≤ 2 ^ lo * 2 ^ s)
    (hP : p.1.toNat = X * 2 ^ k) (hP1 : 2 ^ lo ≤ p.1.toNat) (hP2 : p.1.toNat < 2 ^ 54)
    (hE : p.2 = 0#64 - BitVec.ofNat 64 k) :
    ∃ k', (k' = k ∨ k' = k + s) ∧ (sqrtNormStep s T sneg p).1.toNat = X * 2 ^ k' ∧
      2 ^ (54 - s) ≤ (sqrtNormStep s T sneg p).1.toNat ∧
      (sqrtNormStep s T sneg p).1.toNat < 2 ^ 54 ∧
      (sqrtNormStep s T sneg p).2 = 0#64 - BitVec.ofNat 64 k' := by
  have h54 : 2 ^ (54 - s) * 2 ^ s = 2 ^ 54 := by rw [← Nat.pow_add]; congr 1; omega
  have hS := Nat.two_pow_pos s
  unfold sqrtNormStep
  split
  · rename_i hle
    rw [BitVec.le_def] at hle
    have hlt : p.1.toNat * 2 ^ s < 2 ^ 54 := by
      rw [← h54]; exact Nat.mul_lt_mul_of_pos_right (by omega) hS
    have hge : 2 ^ lo * 2 ^ s ≤ p.1.toNat * 2 ^ s := Nat.mul_le_mul_right _ hP1
    have hv : (p.1 <<< s).toNat = p.1.toNat * 2 ^ s := by
      rw [BitVec.toNat_shiftLeft, Nat.shiftLeft_eq]; exact Nat.mod_eq_of_lt (by omega)
    refine ⟨k + s, Or.inr rfl, ?_, ?_, ?_, ?_⟩
    · rw [hv, hP, Nat.pow_add, Nat.mul_assoc]
    · rw [hv]; omega
    · rw [hv]; omega
    · rw [hE, hsneg]
      apply BitVec.eq_of_toNat_eq
      simp only [BitVec.toNat_add, BitVec.toNat_sub, BitVec.toNat_ofNat]
      omega
  · rename_i hle
    rw [BitVec.le_def] at hle
    exact ⟨k, Or.inl rfl, hP, by omega, hP2, hE⟩

theorem sqrtNorm_spec (x : BitVec 64) (h0 : 1 ≤ x.toNat) (h1 : x.toNat < 2 ^ 52) :
    ∃ k, k % 2 = 0 ∧ k ≤ 62 ∧ (sqrtNorm x).1.toNat = x.toNat * 2 ^ k ∧
      2 ^ 52 ≤ (sqrtNorm x).1.toNat ∧ (sqrtNorm x).1.toNat < 2 ^ 54 ∧
      (sqrtNorm x).2 = 0#64 - BitVec.ofNat 64 k := by
  unfold sqrtNorm
  obtain ⟨k1, e1, a1, b1, c1, d1⟩ := sqrtNormStep_spec 32 0x3fffff#64 0xffffffffffffffe0#64 (x, 0#64)
    x.toNat 0 0 (by decide) (by decide) (by decide) (by decide) (by simp) (by simp; omega)
    (by simp; omega) (by simp)
  obtain ⟨k2, e2, a2, b2, c2, d2⟩ := sqrtNormStep_spec 16 0x3fffffffff#64 0xfffffffffffffff0#64 _
    x.toNat k1 22 (by decide) (by decide) (by decide) (by decide) a1 b1 c1 d1
  obtain ⟨k3, e3, a3, b3, c3, d3⟩ := sqrtNormStep_spec 8 0x3fffffffffff#64 0xfffffffffffffff8#64 _
    x.toNat k2 38 (by decide) (by decide) (by decide) (by decide) a2 b2 c2 d2
  obtain ⟨k4, e4, a4, b4, c4, d4⟩ := sqrtNormStep_spec 4 0x3ffffffffffff#64 0xfffffffffffffffc#64 _
    x.toNat k3 46 (by decide) (by decide) (by decide) (by decide) a3 b3 c3 d3
  obtain ⟨k5, e5, a5, b5, c5, d5⟩ := sqrtNormStep_spec 2 0xfffffffffffff#64 0xfffffffffffffffe#64 _
    x.toNat k4 50 (by decide) (by decide) (by decide) (by decide) a4 b4 c4 d4
  exact ⟨k5, by omega, by omega, a5, b5, c5, d5⟩

end Builtins.Float
