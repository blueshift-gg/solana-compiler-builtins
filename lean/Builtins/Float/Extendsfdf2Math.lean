import Ieee754.Binary32
import Builtins.Float.Round
import Builtins.Float.CmpSf

namespace Builtins.Float

/-- The result of the subnormal path, from the normalized significand `m` and the shift `k`. -/
def extTail (a m k : BitVec 64) : BitVec 64 :=
  ((m <<< 29) - (k <<< 52) + 0x3800000000000000#64) ||| (((a &&& 0x7fffffff#64) ^^^ a) <<< 32)

def extSub4 (a m k : BitVec 64) : BitVec 64 :=
  if 0x3fffff#64 < m then
    (if 0x7fffff#64 < m then extTail a m k else extTail a (m <<< 1) (k + 1))
  else extTail a (m <<< 2) (k + 2)

def extSub3 (a m k : BitVec 64) : BitVec 64 :=
  if 0x1fffff#64 < m then extSub4 a m k else extSub4 a (m <<< 3) (k + 3)

def extSub2 (a m k : BitVec 64) : BitVec 64 :=
  if 0x3ffff#64 < m then extSub3 a m k else extSub3 a (m <<< 6) (k + 6)

/-- The bytecode of `__extendsfdf2` (`src/float/extendsfdf2.rs`). -/
def extImpl (a : BitVec 64) : BitVec 64 :=
  if 0x7fffff#64 < a &&& 0x7fffffff#64 then
    (((a &&& 0x7fffffff#64) <<< 29) +
      (if 0x7f7fffff#64 < a &&& 0x7fffffff#64 then 0x7000000000000000#64
       else 0x3800000000000000#64)) ||| (((a &&& 0x7fffffff#64) ^^^ a) <<< 32)
  else if a &&& 0x7fffffff#64 = 0 then 0#64 ||| (((a &&& 0x7fffffff#64) ^^^ a) <<< 32)
  else if 0xfff#64 < a &&& 0x7fffffff#64 then extSub2 a (a &&& 0x7fffffff#64) 0
  else extSub2 a ((a &&& 0x7fffffff#64) <<< 12) 12

end Builtins.Float

namespace Builtins.Float

open Ieee754

/-! ## Bit facts -/

theorem xor_mod_self (x k : Nat) : (x % 2 ^ k) ^^^ x = (x >>> k) <<< k := by
  apply Nat.eq_of_testBit_eq; intro i
  simp only [Nat.testBit_xor, Nat.testBit_mod_two_pow, Nat.testBit_shiftLeft,
    Nat.testBit_shiftRight]
  by_cases h : i < k
  · simp [h, show ¬ k ≤ i by omega]
  · simp [h, show k ≤ i by omega, show k + (i - k) = i by omega]

/-- The sign of the f32 in the low half, moved to bit 63. -/
theorem toNat_signPart (a : BitVec 64) :
    (((a &&& 0x7fffffff#64) ^^^ a) <<< 32).toNat = (f32Arg a).toNat / 2 ^ 31 * 2 ^ 63 := by
  rw [BitVec.toNat_shiftLeft, BitVec.toNat_xor, BitVec.toNat_and,
    show (0x7fffffff#64).toNat = 2 ^ 31 - 1 from rfl, Nat.and_two_pow_sub_one_eq_mod,
    xor_mod_self, Nat.shiftLeft_eq, Nat.shiftLeft_eq, Nat.shiftRight_eq_div_pow, toNat_f32Arg]
  have := a.isLt
  omega

/-- `v ||| s` with `v < 2^63` and `s` the sign at bit 63 is `v + s`. -/
theorem toNat_or_sign (v t : BitVec 64) (c : Nat) (hv : v.toNat < 2 ^ 63)
    (ht : t.toNat = c * 2 ^ 63) : (v ||| t).toNat = v.toNat + c * 2 ^ 63 := by
  rw [BitVec.toNat_or, ht, Nat.or_comm, Nat.mul_comm, ← Nat.two_pow_add_eq_or_of_lt hv]
  omega

theorem signBit64_sign (a : BitVec 64) :
    Binary64.signBit (Binary32.sign (f32Arg a)) = (f32Arg a).toNat / 2 ^ 31 * 2 ^ 63 := by
  have := (f32Arg a).isLt
  unfold Binary64.signBit Binary32.sign
  by_cases h : 2 ^ 31 ≤ (f32Arg a).toNat
  · simp only [h, decide_true, ite_true]; omega
  · simp only [h, decide_false]; simp; omega

/-! ## Exact binary64 values -/

/-- `roundExact` of a value that binary64 represents as a normal: `m` has its leading bit
at `L ≤ 52`, the result exponent `e + L` is in the normal range. -/
theorem roundExact_of_lead (s : Bool) (m L : Nat) (e : Int) (h1 : 2 ^ L ≤ m)
    (h2 : m < 2 ^ (L + 1)) (hL : L ≤ 52) (hlo : 1 ≤ e + L + 1023) (hhi : e + L + 1023 ≤ 2046) :
    Binary64.roundExact s m e =
      BitVec.ofNat 64 (Binary64.signBit s + ((e + L + 1022).toNat * 2 ^ 52 + m * 2 ^ (52 - L))) := by
  have hj : ((52 - L : Nat) : Int) = 52 - L := by omega
  rw [← Binary64.roundExact_mul_pow s m e (52 - L)]
  have hN1 : 2 ^ 52 ≤ m * 2 ^ (52 - L) := by
    rw [show 2 ^ 52 = 2 ^ L * 2 ^ (52 - L) by rw [← Nat.pow_add]; congr 1; omega]
    exact Nat.mul_le_mul_right _ h1
  have hN2 : m * 2 ^ (52 - L) < 2 ^ (52 + 1) := by
    rw [show 2 ^ (52 + 1) = 2 ^ (L + 1) * 2 ^ (52 - L) by rw [← Nat.pow_add]; congr 1; omega]
    exact Nat.mul_lt_mul_of_pos_right h2 (Nat.two_pow_pos _)
  rw [Binary64.roundExact_normal s (N := m * 2 ^ (52 - L)) (P := 52) _ (Nat.le_refl _) hN1 hN2
    (by omega)]
  rw [ite_eq_right (by
    rw [Nat.sub_self, Binary64.shiftRightRNE_zero]
    have : (e - ((52 - L : Nat) : Int) + (52 : Nat) + 1022).toNat ≤ 2045 := by omega
    have := Nat.mul_le_mul_right (2 ^ 52) this
    omega)]
  rw [Nat.sub_self, Binary64.shiftRightRNE_zero,
    show e - ((52 - L : Nat) : Int) + ((52 : Nat) : Int) + 1022 = e + L + 1022 by omega]

/-! ## The decoded f32 -/

section decode
variable (x : Binary32.Bits)

theorem decodeSf_nan (h : 0x7f800000 < x.toNat % 2 ^ 31) : Binary32.decode x = .nan := by
  have := x.isLt
  unfold Binary32.decode Binary32.biasedExp Binary32.fraction
  simp only
  rw [ite_eq_left (by omega), ite_eq_right (by omega)]

theorem decodeSf_inf (h : x.toNat % 2 ^ 31 = 0x7f800000) :
    Binary32.decode x = .inf (Binary32.sign x) := by
  have := x.isLt
  unfold Binary32.decode Binary32.biasedExp Binary32.fraction
  simp only
  rw [ite_eq_left (by omega), ite_eq_left (by omega)]

theorem decodeSf_zero (h : x.toNat % 2 ^ 31 = 0) : Binary32.decode x = .zero (Binary32.sign x) := by
  have := x.isLt
  unfold Binary32.decode Binary32.biasedExp Binary32.fraction
  simp only
  rw [ite_eq_right (by omega), ite_eq_left (by omega), ite_eq_left (by omega)]

theorem decodeSf_sub (h1 : 0 < x.toNat % 2 ^ 31) (h2 : x.toNat % 2 ^ 31 < 2 ^ 23) :
    Binary32.decode x = .finite (Binary32.sign x) (x.toNat % 2 ^ 31) (-149) := by
  have := x.isLt
  unfold Binary32.decode Binary32.biasedExp Binary32.fraction
  simp only
  rw [ite_eq_right (by omega), ite_eq_left (by omega), ite_eq_right (by omega)]
  congr 1; omega

theorem decodeSf_normal (h1 : 2 ^ 23 ≤ x.toNat % 2 ^ 31) (h2 : x.toNat % 2 ^ 31 < 0x7f800000) :
    Binary32.decode x = .finite (Binary32.sign x) (2 ^ 23 + x.toNat % 2 ^ 31 % 2 ^ 23)
      ((x.toNat % 2 ^ 31 / 2 ^ 23 : Nat) - 150) := by
  have := x.isLt
  unfold Binary32.decode Binary32.biasedExp Binary32.fraction
  simp only
  rw [ite_eq_right (by omega), ite_eq_right (by omega)]
  congr 2
  · omega
  · omega

end decode

/-! ## The subnormal path -/

/-- The register `r` is the binary64 bits of the subnormal f32 `n · 2^-149` under the sign
of `a`: `n · 2^k = M` normalized (`2^23 ≤ M < 2^24`), exponent field `896 - k`. -/
def ExtOk (a : BitVec 64) (n : Nat) (r : BitVec 64) : Prop :=
  ∃ k M, M = n * 2 ^ k ∧ k ≤ 23 ∧ 2 ^ 23 ≤ M ∧ M < 2 ^ 24 ∧
    r.toNat = M * 2 ^ 29 + (896 - k) * 2 ^ 52 + (f32Arg a).toNat / 2 ^ 31 * 2 ^ 63

theorem extTail_ok (a m k : BitVec 64) (n : Nat) (hm : m.toNat = n * 2 ^ k.toNat)
    (hm1 : 2 ^ 23 ≤ m.toNat) (hm2 : m.toNat < 2 ^ 24) (hk : k.toNat ≤ 23) :
    ExtOk a n (extTail a m k) := by
  refine ⟨k.toNat, m.toNat, hm, hk, hm1, hm2, ?_⟩
  have hv : ((m <<< 29) - (k <<< 52) + 0x3800000000000000#64).toNat =
      m.toNat * 2 ^ 29 + (896 - k.toNat) * 2 ^ 52 := by
    rw [BitVec.toNat_add, BitVec.toNat_sub, BitVec.toNat_shiftLeft, BitVec.toNat_shiftLeft,
      Nat.shiftLeft_eq, Nat.shiftLeft_eq,
      show (0x3800000000000000#64).toNat = 896 * 2 ^ 52 from rfl]
    generalize m.toNat = x at *
    generalize k.toNat = y at *
    omega
  unfold extTail
  rw [toNat_or_sign _ _ _ (by rw [hv]; omega) (toNat_signPart a), hv]

theorem toNat_shl_small (m : BitVec 64) (j : Nat) (h : m.toNat * 2 ^ j < 2 ^ 64) :
    (m <<< j).toNat = m.toNat * 2 ^ j := by
  rw [BitVec.toNat_shiftLeft, Nat.shiftLeft_eq, Nat.mod_eq_of_lt h]

theorem toNat_add_small (k : BitVec 64) (j : Nat) (h : k.toNat ≤ 23) (hj : j ≤ 23) :
    (k + BitVec.ofNat 64 j).toNat = k.toNat + j := by
  rw [BitVec.toNat_add, BitVec.toNat_ofNat]; omega

theorem extSub4_ok (a m k : BitVec 64) (n : Nat) (hm : m.toNat = n * 2 ^ k.toNat)
    (hm1 : 2 ^ 21 ≤ m.toNat) (hm2 : m.toNat < 2 ^ 24) (hk : k.toNat ≤ 21) :
    ExtOk a n (extSub4 a m k) := by
  have s1 := toNat_shl_small m 1 (by omega)
  have s2 := toNat_shl_small m 2 (by omega)
  have k1 : (k + 1).toNat = k.toNat + 1 := by
    rw [BitVec.toNat_add]; show (k.toNat + 1) % 2 ^ 64 = _; omega
  have k2 : (k + 2).toNat = k.toNat + 2 := by
    rw [BitVec.toNat_add]; show (k.toNat + 2) % 2 ^ 64 = _; omega
  unfold extSub4
  simp only [BitVec.lt_def, show (0x3fffff#64).toNat = 2 ^ 22 - 1 from rfl,
    show (0x7fffff#64).toNat = 2 ^ 23 - 1 from rfl]
  split
  · split
    · exact extTail_ok a m k n hm (by omega) hm2 (by omega)
    · refine extTail_ok a _ _ n ?_ (by omega) (by omega) (by omega)
      rw [s1, k1, hm, Nat.pow_add, Nat.mul_assoc]
  · refine extTail_ok a _ _ n ?_ (by omega) (by omega) (by omega)
    rw [s2, k2, hm, Nat.pow_add, Nat.mul_assoc]

theorem extSub3_ok (a m k : BitVec 64) (n : Nat) (hm : m.toNat = n * 2 ^ k.toNat)
    (hm1 : 2 ^ 18 ≤ m.toNat) (hm2 : m.toNat < 2 ^ 24) (hk : k.toNat ≤ 18) :
    ExtOk a n (extSub3 a m k) := by
  have s3 := toNat_shl_small m 3 (by omega)
  have k3 : (k + 3).toNat = k.toNat + 3 := by
    rw [BitVec.toNat_add]; show (k.toNat + 3) % 2 ^ 64 = _; omega
  unfold extSub3
  simp only [BitVec.lt_def, show (0x1fffff#64).toNat = 2 ^ 21 - 1 from rfl]
  split
  · exact extSub4_ok a m k n hm (by omega) hm2 (by omega)
  · refine extSub4_ok a _ _ n ?_ (by omega) (by omega) (by omega)
    rw [s3, k3, hm, Nat.pow_add, Nat.mul_assoc]

theorem extSub2_ok (a m k : BitVec 64) (n : Nat) (hm : m.toNat = n * 2 ^ k.toNat)
    (hm1 : 2 ^ 12 ≤ m.toNat) (hm2 : m.toNat < 2 ^ 24) (hk : k.toNat ≤ 12) :
    ExtOk a n (extSub2 a m k) := by
  have s6 := toNat_shl_small m 6 (by omega)
  have k6 : (k + 6).toNat = k.toNat + 6 := by
    rw [BitVec.toNat_add]; show (k.toNat + 6) % 2 ^ 64 = _; omega
  unfold extSub2
  simp only [BitVec.lt_def, show (0x3ffff#64).toNat = 2 ^ 18 - 1 from rfl]
  split
  · exact extSub3_ok a m k n hm (by omega) hm2 (by omega)
  · refine extSub3_ok a _ _ n ?_ (by omega) (by omega) (by omega)
    rw [s6, k6, hm, Nat.pow_add, Nat.mul_assoc]

/-! ## `extImpl` is `toBinary64` -/

theorem agrees64_of_toNat (e r : Binary64.Bits) (he : e.toNat % 2 ^ 63 ≤ 0x7ff0000000000000)
    (h : r.toNat = e.toNat) : Binary64.AgreesNaN e r := by
  unfold Binary64.AgreesNaN
  rw [ite_eq_right (by rw [isNaN_iff_bits]; omega)]
  exact BitVec.eq_of_toNat_eq h

/-- Layer 2: the transcription of `__extendsfdf2` is the exact conversion
`Binary32.toBinary64` of the low half, any NaN for a NaN. -/
theorem extImpl_agrees (a : BitVec 64) :
    Binary64.AgreesNaN (Binary32.toBinary64 (f32Arg a)) (extImpl a) := by
  have hx := (f32Arg a).isLt
  have habs := toNat_and_abs32 a
  have hsg := toNat_signPart a
  have hsb := signBit64_sign a
  have hS : (f32Arg a).toNat / 2 ^ 31 ≤ 1 := by omega
  unfold extImpl
  simp only [BitVec.lt_def, habs, show (0x7fffff#64).toNat = 2 ^ 23 - 1 from rfl,
    show (0x7f7fffff#64).toNat = 0x7f7fffff from rfl, show (0xfff#64).toNat = 2 ^ 12 - 1 from rfl]
  unfold Binary32.toBinary64
  by_cases h1 : 2 ^ 23 - 1 < (f32Arg a).toNat % 2 ^ 31
  · rw [ite_eq_left h1]
    by_cases h2 : 0x7f7fffff < (f32Arg a).toNat % 2 ^ 31
    · simp only [h2, ↓reduceIte]
      have hv : (((a &&& 0x7fffffff#64) <<< 29) + 0x7000000000000000#64).toNat =
          (f32Arg a).toNat % 2 ^ 31 * 2 ^ 29 + 1792 * 2 ^ 52 := by
        rw [BitVec.toNat_add, BitVec.toNat_shiftLeft, Nat.shiftLeft_eq, habs,
          show (0x7000000000000000#64).toNat = 1792 * 2 ^ 52 from rfl]
        omega
      have hr := toNat_or_sign _ _ _ (by rw [hv]; omega) hsg
      rw [hv] at hr
      by_cases h3 : 0x7f800000 < (f32Arg a).toNat % 2 ^ 31
      · rw [decodeSf_nan _ h3]
        unfold Binary64.AgreesNaN
        rw [ite_eq_left (by decide), isNaN_iff_bits]
        omega
      · rw [decodeSf_inf _ (by omega)]
        apply agrees64_of_toNat
        · unfold Binary64.infBits; rw [BitVec.toNat_ofNat]; unfold Binary64.signBit; split <;> omega
        · unfold Binary64.infBits; rw [BitVec.toNat_ofNat, hsb]; omega
    · simp only [h2, ↓reduceIte]
      have hv : (((a &&& 0x7fffffff#64) <<< 29) + 0x3800000000000000#64).toNat =
          (f32Arg a).toNat % 2 ^ 31 * 2 ^ 29 + 896 * 2 ^ 52 := by
        rw [BitVec.toNat_add, BitVec.toNat_shiftLeft, Nat.shiftLeft_eq, habs,
          show (0x3800000000000000#64).toNat = 896 * 2 ^ 52 from rfl]
        omega
      have hr := toNat_or_sign _ _ _ (by rw [hv]; omega) hsg
      rw [hv] at hr
      rw [decodeSf_normal _ (by omega) (by omega)]
      simp only
      rw [roundExact_of_lead _ _ 23 _ (by omega) (by omega) (by omega) (by omega) (by omega)]
      have he : ((((f32Arg a).toNat % 2 ^ 31 / 2 ^ 23 : Nat) : Int) - 150 + (23 : Nat) + 1022).toNat =
          (f32Arg a).toNat % 2 ^ 31 / 2 ^ 23 + 895 := by omega
      rw [he]
      apply agrees64_of_toNat
      · rw [BitVec.toNat_ofNat]; unfold Binary64.signBit; split <;> omega
      · rw [BitVec.toNat_ofNat, hsb]; omega
  · rw [ite_eq_right h1]
    by_cases h0 : (a &&& 0x7fffffff#64) = 0
    · rw [ite_eq_left h0]
      have hn : (f32Arg a).toNat % 2 ^ 31 = 0 := by rw [← habs, h0]; rfl
      rw [decodeSf_zero _ hn]
      apply agrees64_of_toNat
      · unfold Binary64.zeroBits; rw [BitVec.toNat_ofNat]; unfold Binary64.signBit; split <;> omega
      · unfold Binary64.zeroBits
        rw [BitVec.toNat_ofNat, hsb, toNat_or_sign 0#64 _ _ (by decide) hsg]
        simp; omega
    · rw [ite_eq_right h0]
      have hn0 : 0 < (f32Arg a).toNat % 2 ^ 31 := by
        rcases Nat.eq_zero_or_pos ((f32Arg a).toNat % 2 ^ 31) with h | h
        · exact absurd (BitVec.eq_of_toNat_eq (by rw [habs, h]; rfl)) h0
        · exact h
      have hok : ExtOk a ((f32Arg a).toNat % 2 ^ 31) (if 2 ^ 12 - 1 < (f32Arg a).toNat % 2 ^ 31 then
          extSub2 a (a &&& 0x7fffffff#64) 0 else extSub2 a ((a &&& 0x7fffffff#64) <<< 12) 12) := by
        split
        · exact extSub2_ok a _ 0 _ (by rw [habs]; simp) (by omega) (by omega) (by decide)
        · have s12 := toNat_shl_small (a &&& 0x7fffffff#64) 12 (by omega)
          rw [habs] at s12
          exact extSub2_ok a _ 12 _ (by rw [s12]; rfl) (by omega) (by omega) (by decide)
      obtain ⟨k, M, hM, hk, hM1, hM2, hr⟩ := hok
      rw [decodeSf_sub _ hn0 (by omega)]
      simp only
      have hlo : 2 ^ (23 - k) ≤ (f32Arg a).toNat % 2 ^ 31 := by
        apply Nat.le_of_mul_le_mul_right (c := 2 ^ k) _ (Nat.two_pow_pos k)
        rw [← Nat.pow_add, show 23 - k + k = 23 by omega, ← hM]; exact hM1
      have hhi : (f32Arg a).toNat % 2 ^ 31 < 2 ^ (23 - k + 1) := by
        apply Nat.lt_of_mul_lt_mul_right (a := 2 ^ k)
        rw [← Nat.pow_add, show 23 - k + 1 + k = 24 by omega, ← hM]; exact hM2
      rw [roundExact_of_lead _ _ (23 - k) _ hlo hhi (by omega) (by omega) (by omega)]
      have he : ((-149 : Int) + ((23 - k : Nat) : Int) + 1022).toNat = 896 - k := by omega
      have hmul : (f32Arg a).toNat % 2 ^ 31 * 2 ^ (52 - (23 - k)) = M * 2 ^ 29 := by
        rw [hM, Nat.mul_assoc, ← Nat.pow_add, show 52 - (23 - k) = k + 29 by omega]
      rw [he, hmul]
      apply agrees64_of_toNat
      · rw [BitVec.toNat_ofNat]; unfold Binary64.signBit; split <;> omega
      · rw [BitVec.toNat_ofNat, hsb, hr]; omega

end Builtins.Float
