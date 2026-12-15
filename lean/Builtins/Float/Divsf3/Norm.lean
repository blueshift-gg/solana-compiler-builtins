import Builtins.Float.Divsf3.Impl
import Builtins.Float.CmpSf
import Builtins.Float.Truncdfsf2Math

/-!
# `__divsf3`, layer 2: the fields and the normalization (proved)

* The register fields as numbers (`toNat_sig`, `toNat_ex`, `toNat_abs`, `toNat_sgn`): with
  `A = a mod 2^31` (the magnitude of the f32 in the low half), `sig a = A mod 2^23 + 2^23`,
  `ex a ≡ (A / 2^23 - 1)·2^23 (mod 2^64)`, their sum is `A`, and `sgn a b` is the sign bit of
  the quotient.
* `norm16_ok`: the binary search normalizes a subnormal significand `0 < m < 2^23`: the
  result is `m·2^k ∈ [2^23, 2^24)` and the exponent register `-k·2^23` (mod `2^64`).
-/

namespace Builtins.Float.Divsf3

open Ieee754

/-! ## Bits -/

theorem and_mask_shift (n w k : Nat) :
    n &&& ((2 ^ w - 1) * 2 ^ k) = n / 2 ^ k % 2 ^ w * 2 ^ k := by
  apply Nat.eq_of_testBit_eq; intro i
  rw [Nat.testBit_and, Nat.testBit_mul_two_pow, Nat.testBit_mul_two_pow]
  by_cases h : k ≤ i
  · simp only [h, decide_true, Bool.true_and, Nat.testBit_two_pow_sub_one, Nat.testBit_mod_two_pow,
      Nat.testBit_div_two_pow, show i - k + k = i by omega]
    cases Nat.testBit n i <;> simp [Bool.and_comm]
  · simp [h]

theorem toNat_expMask (x : BitVec 64) :
    (x &&& 0x7f800000#64).toNat = x.toNat % 2 ^ 31 / 2 ^ 23 * 2 ^ 23 := by
  rw [BitVec.toNat_and, show (0x7f800000#64).toNat = (2 ^ 8 - 1) * 2 ^ 23 from rfl, and_mask_shift]
  congr 1
  rw [show (2 : Nat) ^ 31 = 2 ^ 23 * 2 ^ 8 from rfl, Nat.mod_mul_right_div_self]

theorem toNat_fracMask (x : BitVec 64) : (x &&& 0x7fffff#64).toNat = x.toNat % 2 ^ 23 := by
  rw [BitVec.toNat_and, show (0x7fffff#64).toNat = 2 ^ 23 - 1 from rfl,
    Nat.and_two_pow_sub_one_eq_mod]

/-! ## The fields -/

theorem toNat_sig (x : BitVec 64) : (sig x).toNat = x.toNat % 2 ^ 23 + 2 ^ 23 := by
  unfold sig
  rw [BitVec.toNat_or, toNat_fracMask, show (0x800000#64).toNat = 2 ^ 23 * 1 from rfl,
    Nat.or_comm, ← Nat.two_pow_add_eq_or_of_lt (Nat.mod_lt _ (Nat.two_pow_pos 23))]
  omega

theorem toNat_ex (x : BitVec 64) :
    ((ex x).toNat : Int) = (((x.toNat % 2 ^ 31 / 2 ^ 23 : Nat) : Int) - 1) * 2 ^ 23 % 2 ^ 64 := by
  unfold ex
  rw [BitVec.toNat_add, toNat_expMask]
  have : x.toNat % 2 ^ 31 / 2 ^ 23 < 2 ^ 8 :=
    (Nat.div_lt_iff_lt_mul (Nat.two_pow_pos _)).2 (Nat.mod_lt _ (Nat.two_pow_pos _))
  simp only [BitVec.toNat_ofNat]
  omega

/-- `|a|` as the bytecode rebuilds it: `ex a + sig a`. -/
theorem toNat_abs (x : BitVec 64) : (ex x + sig x).toNat = x.toNat % 2 ^ 31 := by
  have h1 := toNat_ex x
  have h2 := toNat_sig x
  rw [BitVec.toNat_add]
  have : x.toNat % 2 ^ 31 / 2 ^ 23 < 2 ^ 8 :=
    (Nat.div_lt_iff_lt_mul (Nat.two_pow_pos _)).2 (Nat.mod_lt _ (Nat.two_pow_pos _))
  have := (ex x).isLt
  have h3 : x.toNat % 2 ^ 31 = x.toNat % 2 ^ 31 / 2 ^ 23 * 2 ^ 23 + x.toNat % 2 ^ 23 := by
    have := Nat.div_add_mod (x.toNat % 2 ^ 31) (2 ^ 23)
    rw [Nat.mod_mod_of_dvd _ (by decide)] at this
    omega
  omega

theorem sign_f32Arg (x : BitVec 64) :
    Binary32.sign (f32Arg x) = decide (x.toNat / 2 ^ 31 % 2 = 1) := by
  unfold Binary32.sign
  rw [toNat_f32Arg]
  have : x.toNat % 2 ^ 32 = x.toNat / 2 ^ 31 % 2 * 2 ^ 31 + x.toNat % 2 ^ 31 := by
    have := Nat.div_add_mod (x.toNat % 2 ^ 32) (2 ^ 31)
    rw [Nat.mod_mod_of_dvd _ (by decide),
      show (2 : Nat) ^ 32 = 2 ^ 31 * 2 from rfl, Nat.mod_mul_right_div_self] at this
    omega
  have := Nat.mod_lt (x.toNat / 2 ^ 31) (show 0 < 2 by decide)
  have := Nat.mod_lt x.toNat (Nat.two_pow_pos 31)
  by_cases h : x.toNat / 2 ^ 31 % 2 = 1
  · simp only [h, decide_true]; simp only [decide_eq_true_eq]; omega
  · simp only [h, decide_false]; simp only [decide_eq_false_iff_not]; omega

theorem toNat_sgn (a b : BitVec 64) :
    (sgn a b).toNat =
      Binary32.signBit (Binary32.sign (f32Arg a) ^^ Binary32.sign (f32Arg b)) := by
  unfold sgn
  rw [BitVec.toNat_and, BitVec.toNat_xor, sign_f32Arg, sign_f32Arg,
    show (0x80000000#64).toNat = (2 ^ 1 - 1) * 2 ^ 31 from rfl, and_mask_shift]
  have hx : (b.toNat ^^^ a.toNat) / 2 ^ 31 % 2 ^ 1 =
      (b.toNat / 2 ^ 31 % 2 + a.toNat / 2 ^ 31 % 2) % 2 := by
    rw [← Nat.shiftRight_eq_div_pow, Nat.shiftRight_xor_distrib, Nat.shiftRight_eq_div_pow,
      Nat.shiftRight_eq_div_pow, show (2 : Nat) ^ 1 = 2 from rfl]
    generalize b.toNat / 2 ^ 31 = p
    generalize a.toNat / 2 ^ 31 = q
    rw [← Nat.and_one_is_mod, Nat.and_xor_distrib_right, Nat.and_one_is_mod, Nat.and_one_is_mod]
    have := Nat.mod_lt p (show 0 < 2 by decide)
    have := Nat.mod_lt q (show 0 < 2 by decide)
    rcases Nat.mod_two_eq_zero_or_one p with h | h <;>
      rcases Nat.mod_two_eq_zero_or_one q with h' | h' <;> simp [h, h']
  rw [hx]
  rcases Nat.mod_two_eq_zero_or_one (a.toNat / 2 ^ 31) with h | h <;>
    rcases Nat.mod_two_eq_zero_or_one (b.toNat / 2 ^ 31) with h' | h' <;>
    simp [h, h', Binary32.signBit]

/-! ## The binary search -/

/-- `r` is `m` normalized: `m·2^k ∈ [2^23, 2^24)` with the exponent `x0 - k·2^23`. -/
def NormOK (M : Nat) (X0 : Int) (r : BitVec 64 × BitVec 64) : Prop :=
  ∃ k : Nat, r.1.toNat = M * 2 ^ k ∧ 2 ^ 23 ≤ r.1.toNat ∧ r.1.toNat < 2 ^ 24 ∧
    (r.2.toNat : Int) = (X0 - k * 2 ^ 23) % 2 ^ 64

theorem toNat_shl_small {m : BitVec 64} {j : Nat} (h : m.toNat * 2 ^ j < 2 ^ 64) :
    (m <<< j).toNat = m.toNat * 2 ^ j := by
  rw [BitVec.toNat_shiftLeft, Nat.shiftLeft_eq, Nat.mod_eq_of_lt h]

theorem toNat_add_neg {x : BitVec 64} {X : Int} (c : Nat) (hc : c < 2 ^ 63)
    (hx : (x.toNat : Int) = X % 2 ^ 64) :
    ((x + BitVec.ofNat 64 (2 ^ 64 - c)).toNat : Int) = (X - c) % 2 ^ 64 := by
  rw [BitVec.toNat_add, BitVec.toNat_ofNat]
  have := x.isLt
  omega

theorem nok_shift {M j : Nat} {X : Int} {r : BitVec 64 × BitVec 64}
    (h : NormOK (M * 2 ^ j) (X - (j : Int) * 2 ^ 23) r) : NormOK M X r := by
  obtain ⟨k, h1, h2, h3, h4⟩ := h
  refine ⟨j + k, by rw [h1, Nat.pow_add, Nat.mul_assoc], h2, h3, ?_⟩
  rw [h4]; congr 1; push_cast; omega

theorem nok_self {m x : BitVec 64} {M : Nat} {X : Int} (hm : m.toNat = M) (h1 : 2 ^ 23 ≤ M)
    (h2 : M < 2 ^ 24) (hx : (x.toNat : Int) = X % 2 ^ 64) : NormOK M X (m, x) :=
  ⟨0, by simp [hm], by simp only; omega, by simp only; omega, by simpa using hx⟩

theorem toNat_shl {m : BitVec 64} {M j : Nat} (hm : m.toNat = M) (h : M * 2 ^ j < 2 ^ 64) :
    (m <<< j).toNat = M * 2 ^ j := by
  rw [BitVec.toNat_shiftLeft, Nat.shiftLeft_eq, hm, Nat.mod_eq_of_lt h]

theorem toNat_addc {x : BitVec 64} {X : Int} (j : Nat) (hj : j ≤ 16)
    (hx : (x.toNat : Int) = X % 2 ^ 64) :
    ((x + BitVec.ofNat 64 (2 ^ 64 - j * 2 ^ 23)).toNat : Int) = (X - (j : Int) * 2 ^ 23) % 2 ^ 64 := by
  rw [BitVec.toNat_add, BitVec.toNat_ofNat]
  have := x.isLt
  omega

theorem lt_const {m : BitVec 64} {M c : Nat} (hm : m.toNat = M) (hc : c < 2 ^ 64) :
    BitVec.ofNat 64 c < m ↔ c < M := by
  rw [BitVec.lt_def, hm, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hc]

theorem norm1_ok {m x : BitVec 64} {M : Nat} {X : Int} (hm : m.toNat = M) (h1 : 2 ^ 22 ≤ M)
    (h2 : M < 2 ^ 24) (hx : (x.toNat : Int) = X % 2 ^ 64) : NormOK M X (norm1 m x) := by
  unfold norm1
  split
  · rename_i h; rw [lt_const hm (by decide)] at h
    exact nok_self hm (by omega) h2 hx
  · rename_i h; rw [lt_const hm (by decide)] at h
    apply nok_shift (j := 1)
    exact nok_self (toNat_shl hm (by omega)) (by omega) (by omega) (toNat_addc 1 (by decide) hx)

theorem norm2_ok {m x : BitVec 64} {M : Nat} {X : Int} (hm : m.toNat = M) (h1 : 2 ^ 20 ≤ M)
    (h2 : M < 2 ^ 24) (hx : (x.toNat : Int) = X % 2 ^ 64) : NormOK M X (norm2 m x) := by
  unfold norm2
  split
  · rename_i h; rw [lt_const hm (by decide)] at h
    exact norm1_ok hm (by omega) h2 hx
  · rename_i h; rw [lt_const hm (by decide)] at h
    apply nok_shift (j := 2)
    exact norm1_ok (toNat_shl hm (by omega)) (by omega) (by omega) (toNat_addc 2 (by decide) hx)

theorem norm4_ok {m x : BitVec 64} {M : Nat} {X : Int} (hm : m.toNat = M) (h1 : 2 ^ 16 ≤ M)
    (h2 : M < 2 ^ 24) (hx : (x.toNat : Int) = X % 2 ^ 64) : NormOK M X (norm4 m x) := by
  unfold norm4
  split
  · rename_i h; rw [lt_const hm (by decide)] at h
    exact norm2_ok hm (by omega) h2 hx
  · rename_i h; rw [lt_const hm (by decide)] at h
    apply nok_shift (j := 4)
    exact norm2_ok (toNat_shl hm (by omega)) (by omega) (by omega) (toNat_addc 4 (by decide) hx)

theorem norm8_ok {m : BitVec 64} {M : Nat} (hm : m.toNat = M) (h1 : 2 ^ 8 ≤ M)
    (h2 : M < 2 ^ 24) : NormOK M 0 (norm8 m) := by
  unfold norm8
  split
  · rename_i h; rw [lt_const hm (by decide)] at h
    exact norm4_ok hm (by omega) h2 (by simp)
  · rename_i h; rw [lt_const hm (by decide)] at h
    apply nok_shift (j := 8)
    exact norm4_ok (toNat_shl hm (by omega)) (by omega) (by omega) (by simp)

/-- **The binary search.** A subnormal significand `0 < M < 2^23` comes out as
`M·2^k ∈ [2^23, 2^24)` with the exponent register `-k·2^23`. -/
theorem norm16_ok {m : BitVec 64} {M : Nat} (hm : m.toNat = M) (h1 : 1 ≤ M)
    (h2 : M < 2 ^ 24) : NormOK M 0 (norm16 m) := by
  unfold norm16
  split
  · rename_i h; rw [lt_const hm (by decide)] at h
    exact norm8_ok hm (by omega) h2
  · rename_i h; rw [lt_const hm (by decide)] at h
    apply nok_shift (j := 16)
    exact norm4_ok (toNat_shl hm (by omega)) (by omega) (by omega) (by simp)

end Builtins.Float.Divsf3
