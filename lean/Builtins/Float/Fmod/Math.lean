import Builtins.Float.Fmod.Impl
import Builtins.Float.RoundIntMath
import Ieee754.Binary64.Fmod
import Ieee754.Binary64.MinMax
import Sbpf.Symbolic

namespace Builtins.Float

open Ieee754.Binary64

/-! ## Bits -/

theorem fmod_toNat_abs (a : BitVec 64) :
    (a &&& 0x7fffffffffffffff#64).toNat = a.toNat % 2 ^ 63 := by
  rw [BitVec.toNat_and,
    show (0x7fffffffffffffff#64).toNat = 2 ^ 63 - 1 from rfl, Nat.and_two_pow_sub_one_eq_mod]

theorem fmod_toNat_not (a : BitVec 64) :
    (a ^^^ 0xffffffffffffffff#64).toNat = 2 ^ 64 - 1 - a.toNat := by
  rw [show (0xffffffffffffffff#64) = BitVec.allOnes 64 from rfl, BitVec.xor_allOnes, BitVec.toNat_not]

theorem fmod_biasedExp (x : BitVec 64) :
    biasedExp x = (x &&& 0x7fffffffffffffff#64).toNat / 2 ^ 52 := by
  rw [fmod_toNat_abs, biasedExp]; have := x.isLt; omega


theorem fmodStep_toNat (r my : BitVec 64) (hr : r.toNat < 2 ^ 53) :
    (fmodStep r my).toNat = r.toNat * 2 ^ 11 % my.toNat := by
  unfold fmodStep
  rw [BitVec.toNat_umod, BitVec.toNat_shiftLeft, Nat.shiftLeft_eq,
    Nat.mod_eq_of_lt (show r.toNat * 2 ^ 11 < 2 ^ 64 by omega)]

theorem fmodStep_lt (r my : BitVec 64) (hm : 0 < my.toNat) (hm' : my.toNat < 2 ^ 53)
    (hr : r.toNat < 2 ^ 53) : (fmodStep r my).toNat < 2 ^ 53 := by
  rw [fmodStep_toNat r my hr]; exact Nat.lt_of_lt_of_le (Nat.mod_lt _ hm) (by omega)

theorem fmodRound_toNat (r my : BitVec 64) (hm : 0 < my.toNat) (hm' : my.toNat < 2 ^ 53)
    (hr : r.toNat < 2 ^ 53) : (fmodRound r my).toNat = r.toNat * 2 ^ 88 % my.toNat := by
  unfold fmodRound
  have h1 := fmodStep_lt r my hm hm' hr
  have h2 := fmodStep_lt _ my hm hm' h1
  have h3 := fmodStep_lt _ my hm hm' h2
  have h4 := fmodStep_lt _ my hm hm' h3
  have h5 := fmodStep_lt _ my hm hm' h4
  have h6 := fmodStep_lt _ my hm hm' h5
  have h7 := fmodStep_lt _ my hm hm' h6
  rw [fmodStep_toNat _ _ h7, fmodStep_toNat _ _ h6, fmodStep_toNat _ _ h5, fmodStep_toNat _ _ h4,
    fmodStep_toNat _ _ h3, fmodStep_toNat _ _ h2, fmodStep_toNat _ _ h1, fmodStep_toNat _ _ hr]
  simp only [Nat.mod_mul_mod, Nat.mul_assoc, ← Nat.pow_add]

theorem fmodReduce_toNat (r d my : BitVec 64) (hm : 0 < my.toNat) (hm' : my.toNat < 2 ^ 53)
    (hr : r.toNat < 2 ^ 53) : (fmodReduce r d my).toNat = r.toNat * 2 ^ d.toNat % my.toNat := by
  by_cases h1 : 0x57#64 < d
  · rw [fmodReduce_round h1]
    have hd : (d + 0xffffffffffffffa8#64).toNat = d.toNat - 88 := by bv_omega
    have hR := fmodRound_toNat r my hm hm' hr
    rw [fmodReduce_toNat _ _ my hm hm' (by rw [hR]; exact Nat.lt_of_lt_of_le (Nat.mod_lt _ hm) (by omega)),
      hR, hd, Nat.mod_mul_mod, Nat.mul_assoc, ← Nat.pow_add,
      show 88 + (d.toNat - 88) = d.toNat by bv_omega]
  · by_cases h2 : 0xa#64 < d
    · rw [fmodReduce_step h1 h2]
      have hd : (d + 0xfffffffffffffff5#64).toNat = d.toNat - 11 := by bv_omega
      rw [fmodReduce_toNat _ _ my hm hm' (fmodStep_lt r my hm hm' hr),
        fmodStep_toNat r my hr, hd, Nat.mod_mul_mod, Nat.mul_assoc, ← Nat.pow_add,
        show 11 + (d.toNat - 11) = d.toNat by bv_omega]
    · rw [fmodReduce_last h1 h2, BitVec.toNat_umod, BitVec.toNat_shiftLeft, Nat.shiftLeft_eq]
      have hd : d.toNat ≤ 10 := by bv_omega
      rw [Nat.mod_eq_of_lt (show d.toNat < 64 by omega)]
      have : 2 ^ d.toNat ≤ 2 ^ 10 := Nat.pow_le_pow_right (by decide) hd
      have : r.toNat * 2 ^ d.toNat < 2 ^ 64 :=
        Nat.lt_of_le_of_lt (Nat.mul_le_mul_left _ this) (by omega)
      rw [Nat.mod_eq_of_lt this]
termination_by d.toNat
decreasing_by all_goals bv_omega



/-- One halving step of `fmodNorm`, on the values: if `t ≤ thr` (`t < 2^(53-k)`), shift `t`
by `k` and add `k` to `s`. -/
theorem fmodNorm_step (R : Nat) (t s : BitVec 64) (k thr : Nat) (hthr : thr < 2 ^ 64)
    (hk : k < 64) (hmul : (thr + 1) * 2 ^ k ≤ 2 ^ 53)
    (hT : t.toNat = R * 2 ^ s.toNat) (hlo : thr + 1 ≤ t.toNat * 2 ^ k) (hhi : t.toNat < 2 ^ 53)
    (hs : s.toNat + k < 2 ^ 64) :
    (if BitVec.ofNat 64 thr < t then t else t <<< k).toNat =
        R * 2 ^ (if BitVec.ofNat 64 thr < t then s else s + BitVec.ofNat 64 k).toNat ∧
      thr + 1 ≤ (if BitVec.ofNat 64 thr < t then t else t <<< k).toNat ∧
      (if BitVec.ofNat 64 thr < t then t else t <<< k).toNat < 2 ^ 53 ∧
      (if BitVec.ofNat 64 thr < t then s else s + BitVec.ofNat 64 k).toNat ≤ s.toNat + k := by
  by_cases hc : BitVec.ofNat 64 thr < t
  · simp only [hc, ite_true]
    rw [BitVec.lt_def, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hthr] at hc
    exact ⟨hT, by omega, hhi, by omega⟩
  · simp only [hc, ite_false]
    rw [BitVec.lt_def, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hthr] at hc
    have hm : t.toNat * 2 ^ k < 2 ^ 53 := by
      calc t.toNat * 2 ^ k < (thr + 1) * 2 ^ k := Nat.mul_lt_mul_of_pos_right (by omega) (Nat.two_pow_pos k)
        _ ≤ 2 ^ 53 := hmul
    have hk' : k < 2 ^ 64 := by
      have : k < 2 ^ k := Nat.lt_two_pow_self
      have : 2 ^ k ≤ 2 ^ 64 := Nat.pow_le_pow_right (by decide) (by omega)
      omega
    rw [BitVec.toNat_shiftLeft, Nat.shiftLeft_eq, Nat.mod_eq_of_lt (by omega),
      Sbpf.toNat_add', BitVec.toNat_ofNat, Nat.mod_eq_of_lt hk', Nat.mod_eq_of_lt hs, hT,
      Nat.mul_assoc, ← Nat.pow_add]
    refine ⟨rfl, ?_, ?_, by omega⟩
    · rw [Nat.pow_add, ← Nat.mul_assoc, ← hT]; exact hlo
    · rw [Nat.pow_add, ← Nat.mul_assoc, ← hT]; exact hm

/-- `fmodNorm` shifts a nonzero `r < 2^53` left by `S` places to `T ∈ [2^52, 2^53)`
(the halving steps), then packs: `r << ey` if `ey < S`, else `((ey - S) << 52) + T`, under
`sx`. -/
theorem fmodNorm_spec (r ey sx : BitVec 64) (h0 : r.toNat ≠ 0) (h : r.toNat < 2 ^ 53) :
    ∃ S T : BitVec 64, T.toNat = r.toNat * 2 ^ S.toNat ∧ 2 ^ 52 ≤ T.toNat ∧ T.toNat < 2 ^ 53 ∧
      fmodNorm r ey sx =
        if ey < S then r <<< (ey.toNat % 64) ||| sx else (ey - S) <<< 52 + T ||| sx := by
  unfold fmodNorm
  extract_lets s1 t1 s2 t2 s3 t3 s4 t4 s5 t5 s6 t6
  have h1 : t1.toNat = r.toNat * 2 ^ s1.toNat ∧ 2 ^ 21 ≤ t1.toNat ∧ t1.toNat < 2 ^ 53 ∧
      s1.toNat ≤ 32 := by
    simp only [t1, s1]
    by_cases hc : 2097151#64 < r
    · simp only [hc, ite_true]
      rw [BitVec.lt_def, BitVec.toNat_ofNat] at hc
      refine ⟨by simp, by omega, h, by simp⟩
    · simp only [hc, ite_false]
      rw [BitVec.lt_def, BitVec.toNat_ofNat] at hc
      rw [BitVec.toNat_shiftLeft, Nat.shiftLeft_eq,
        Nat.mod_eq_of_lt (show r.toNat * 2 ^ 32 < 2 ^ 64 by omega)]
      refine ⟨by simp, by omega, by omega, by simp⟩
  have e2 : s1 ||| 16#64 = s1 + 16#64 := by simp only [s1]; split <;> decide
  have h2 := fmodNorm_step r.toNat t1 s1 16 137438953471 (by decide) (by decide) (by decide)
    h1.1 (by omega) h1.2.2.1 (by omega)
  have hs2 : s2 = if 137438953471#64 < t1 then s1 else s1 + 16#64 := by simp only [s2, e2]
  rw [← hs2] at h2
  replace h2 : t2.toNat = r.toNat * 2 ^ s2.toNat ∧ 137438953471 + 1 ≤ t2.toNat ∧
    t2.toNat < 2 ^ 53 ∧ s2.toNat ≤ s1.toNat + 16 := h2
  have h3 := fmodNorm_step r.toNat t2 s2 8 35184372088831 (by decide) (by decide) (by decide)
    h2.1 (by omega) h2.2.2.1 (by omega)
  replace h3 : t3.toNat = r.toNat * 2 ^ s3.toNat ∧ 35184372088831 + 1 ≤ t3.toNat ∧
    t3.toNat < 2 ^ 53 ∧ s3.toNat ≤ s2.toNat + 8 := h3
  have h4 := fmodNorm_step r.toNat t3 s3 4 562949953421311 (by decide) (by decide) (by decide)
    h3.1 (by omega) h3.2.2.1 (by omega)
  replace h4 : t4.toNat = r.toNat * 2 ^ s4.toNat ∧ 562949953421311 + 1 ≤ t4.toNat ∧
    t4.toNat < 2 ^ 53 ∧ s4.toNat ≤ s3.toNat + 4 := h4
  have h5 := fmodNorm_step r.toNat t4 s4 2 2251799813685247 (by decide) (by decide) (by decide)
    h4.1 (by omega) h4.2.2.1 (by omega)
  replace h5 : t5.toNat = r.toNat * 2 ^ s5.toNat ∧ 2251799813685247 + 1 ≤ t5.toNat ∧
    t5.toNat < 2 ^ 53 ∧ s5.toNat ≤ s4.toNat + 2 := h5
  have h6 := fmodNorm_step r.toNat t5 s5 1 4503599627370495 (by decide) (by decide) (by decide)
    h5.1 (by omega) h5.2.2.1 (by omega)
  replace h6 : t6.toNat = r.toNat * 2 ^ s6.toNat ∧ 4503599627370495 + 1 ≤ t6.toNat ∧
    t6.toNat < 2 ^ 53 ∧ s6.toNat ≤ s5.toNat + 1 := h6
  exact ⟨s6, t6, h6.1, by omega, h6.2.2.1, rfl⟩



open Ieee754.Binary64

/-- A subnormal (or zero) significand at the quantum `2^-1074` is its own pattern. -/
theorem fmod_roundExact_sub (s : Bool) (m : Nat) (hm : m < 2 ^ 52) :
    roundExact s m (-1074) = BitVec.ofNat 64 (signBit s + m) := by
  by_cases h0 : m = 0
  · subst h0; simp [roundExact, zeroBits]
  have hl : Nat.log2 m < 52 := (Nat.log2_lt h0).2 hm
  have hq : quantum ((Nat.log2 m : Int) + -1074) = -1074 := by unfold quantum; omega
  rw [roundExact_eq_roundMant, ite_eq_right h0, hq]
  have hr : roundMant m (-1074) (-1074) = m := by simp [roundMant]
  rw [hr, ite_eq_right (by omega)]
  unfold pack
  rw [ite_eq_left hm]

/-- `v ||| ±0` adds the sign bit to a pattern below `2^63`. -/
theorem fmod_or_sign (v : BitVec 64) (s : Bool) (hv : v.toNat < 2 ^ 63) :
    v ||| zeroBits s = BitVec.ofNat 64 (v.toNat + signBit s) := by
  cases s
  · simp [zeroBits, signBit]
  · have hz : v &&& 0x8000000000000000#64 = 0#64 := by
      rw [and_sign]
      have : sign v = false := by simp [sign]; omega
      rw [this]; rfl
    rw [show zeroBits true = 0x8000000000000000#64 from rfl, ← BitVec.add_eq_or_of_and_eq_zero _ _ hz]
    apply BitVec.eq_of_toNat_eq
    rw [Sbpf.toNat_add', BitVec.toNat_ofNat, BitVec.toNat_ofNat]
    simp only [signBit, ite_true]

/-- The low 52 bits with the implicit bit: `2^52 + u mod 2^52`. -/
theorem fmod_toNat_sig (u : BitVec 64) :
    ((u &&& 0xfffffffffffff#64) ||| 0x10000000000000#64).toNat = 2 ^ 52 + u.toNat % 2 ^ 52 := by
  rw [BitVec.toNat_or, BitVec.toNat_and,
    show (0xfffffffffffff#64).toNat = 2 ^ 52 - 1 from rfl, Nat.and_two_pow_sub_one_eq_mod,
    show (0x10000000000000#64).toNat = 2 ^ 52 * 1 from rfl,
    Nat.or_comm, ← Nat.two_pow_add_eq_or_of_lt (Nat.mod_lt _ (Nat.two_pow_pos 52))]

/-! ## Decoding by the magnitude `u = x mod 2^63` -/

theorem fmod_sign_eq (x : BitVec 64) : x.toNat = x.toNat / 2 ^ 63 * 2 ^ 63 + x.toNat % 2 ^ 63 := by
  omega

theorem fmod_decode_zero (x : BitVec 64) (h : x.toNat % 2 ^ 63 = 0) :
    decode x = .zero (sign x) := by
  unfold decode biasedExp fraction
  simp only
  rw [ite_eq_right (by omega), ite_eq_left (by omega), ite_eq_left (by omega)]

theorem fmod_decode_sub (x : BitVec 64) (h0 : 0 < x.toNat % 2 ^ 63) (h : x.toNat % 2 ^ 63 < 2 ^ 52) :
    decode x = .finite (sign x) (x.toNat % 2 ^ 63) (-1074) := by
  unfold decode biasedExp fraction
  simp only
  rw [ite_eq_right (by omega), ite_eq_left (by omega), ite_eq_right (by omega)]
  congr 1; omega

theorem fmod_decode_normal (x : BitVec 64) (h1 : 2 ^ 52 ≤ x.toNat % 2 ^ 63)
    (h2 : x.toNat % 2 ^ 63 < 0x7ff0000000000000) :
    decode x = .finite (sign x) (2 ^ 52 + x.toNat % 2 ^ 52)
      ((x.toNat % 2 ^ 63 / 2 ^ 52 : Nat) - 1075) := by
  rw [decode_normal x (by omega) (by omega)]
  congr 2; omega

theorem fmod_decode_inf (x : BitVec 64) (h : x.toNat % 2 ^ 63 = 0x7ff0000000000000) :
    decode x = .inf (sign x) := by
  unfold decode biasedExp fraction
  simp only
  rw [ite_eq_left (by omega), ite_eq_left (by omega)]

theorem fmod_decode_nan (x : BitVec 64) (h : 0x7ff0000000000000 < x.toNat % 2 ^ 63) :
    decode x = .nan := by
  unfold decode biasedExp fraction
  simp only
  rw [ite_eq_left (by omega), ite_eq_right (by omega)]

/-- A finite pattern is the rounding of its decoded value. -/
theorem fmod_roundExact_self_sub (x : BitVec 64)
    (h : x.toNat % 2 ^ 63 < 2 ^ 52) : roundExact (sign x) (x.toNat % 2 ^ 63) (-1074) = x := by
  rw [fmod_roundExact_sub _ _ h]
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_ofNat, signBit_sign]
  have := x.isLt
  omega

theorem fmod_roundExact_self_normal (x : BitVec 64) (h1 : 2 ^ 52 ≤ x.toNat % 2 ^ 63)
    (h2 : x.toNat % 2 ^ 63 < 0x7ff0000000000000) :
    roundExact (sign x) (2 ^ 52 + x.toNat % 2 ^ 52) ((x.toNat % 2 ^ 63 / 2 ^ 52 : Nat) - 1075) = x := by
  rw [roundExact_normal (sign x) (P := 52) _ (by omega) (by omega) (by omega) (by omega),
    Nat.sub_self, shiftRightRNE_zero]
  have hE : (((x.toNat % 2 ^ 63 / 2 ^ 52 : Nat) : Int) - 1075 + ((52 : Nat) : Int) + 1022).toNat =
      x.toNat % 2 ^ 63 / 2 ^ 52 - 1 := by omega
  rw [hE, ite_eq_right_of_eq_false _ _ (eq_false (by omega))]
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_ofNat, signBit_sign]
  have := x.isLt
  omega


/-! ## The tail: `fmodTail` is the model's rounding of the remainder -/

/-- The remainder `q < 2^53` at the exponent `ey - 1074` (`ey ≤ 2045`), packed by
`fmodTail` under the sign of `x`, is the model's (exact) rounding of it, and not a NaN. -/
theorem fmodTail_eq (q ey x : BitVec 64) (hq : q.toNat < 2 ^ 53) (hey : ey.toNat ≤ 2045) :
    fmodTail q ey (x &&& 0x8000000000000000#64) =
        roundExact (sign x) q.toNat ((ey.toNat : Int) - 1074) ∧
      isNaN (roundExact (sign x) q.toNat ((ey.toNat : Int) - 1074)) = false := by
  rw [and_sign]
  by_cases h0 : q = 0#64
  · subst h0
    simp only [fmodTail, ite_true, BitVec.toNat_ofNat, Nat.zero_mod, roundExact, true_and]
    cases sign x <;> decide
  · have h0' : q.toNat ≠ 0 := fun h => h0 (BitVec.eq_of_toNat_eq (by simp [h]))
    obtain ⟨S, T, hT, hT1, hT2, hn⟩ := fmodNorm_spec q ey (zeroBits (sign x)) h0' hq
    simp only [fmodTail, h0, ite_false, hn]
    have hS : S.toNat < 53 := by
      have : 2 ^ S.toNat < 2 ^ 53 := by
        calc 2 ^ S.toNat ≤ q.toNat * 2 ^ S.toNat := Nat.le_mul_of_pos_left _ (by omega)
          _ < 2 ^ 53 := hT ▸ hT2
      exact (Nat.pow_lt_pow_iff_right (by decide)).1 this
    have hsb : signBit (sign x) = 0 ∨ signBit (sign x) = 2 ^ 63 := by
      cases sign x <;> simp [signBit]
    by_cases hc : ey < S
    · rw [ite_eq_left hc]
      rw [BitVec.lt_def] at hc
      have hlt : q.toNat * 2 ^ ey.toNat < 2 ^ 52 := by
        have : q.toNat * 2 ^ ey.toNat * 2 ^ (S.toNat - ey.toNat) = T.toNat := by
          rw [hT, Nat.mul_assoc, ← Nat.pow_add]; congr 2; omega
        have : 2 ≤ 2 ^ (S.toNat - ey.toNat) := by
          calc 2 = 2 ^ 1 := rfl
            _ ≤ 2 ^ (S.toNat - ey.toNat) := Nat.pow_le_pow_right (by decide) (by omega)
        have := Nat.mul_le_mul_left (q.toNat * 2 ^ ey.toNat) this
        omega
      have hsh : (q <<< (ey.toNat % 64)).toNat = q.toNat * 2 ^ ey.toNat := by
        rw [BitVec.toNat_shiftLeft, Nat.shiftLeft_eq, Nat.mod_eq_of_lt (show ey.toNat < 64 by omega),
          Nat.mod_eq_of_lt (by omega)]
      have hr : roundExact (sign x) q.toNat ((ey.toNat : Int) - 1074) =
          BitVec.ofNat 64 (signBit (sign x) + q.toNat * 2 ^ ey.toNat) := by
        rw [← roundExact_mul_pow _ q.toNat _ ey.toNat,
          show ((ey.toNat : Int) - 1074 - (ey.toNat : Int)) = -1074 by omega,
          fmod_roundExact_sub _ _ hlt]
      rw [hr, fmod_or_sign _ _ (by omega), hsh, Nat.add_comm]
      refine ⟨rfl, isNaN_of_le _ ?_⟩
      rw [BitVec.toNat_ofNat]
      rcases hsb with h | h <;> rw [h] <;> omega
    · rw [ite_eq_right hc]
      rw [BitVec.lt_def] at hc
      have hr : roundExact (sign x) q.toNat ((ey.toNat : Int) - 1074) =
          BitVec.ofNat 64 (signBit (sign x) + ((ey.toNat - S.toNat) * 2 ^ 52 + T.toNat)) := by
        rw [← roundExact_mul_pow _ q.toNat _ S.toNat, ← hT,
          roundExact_normal (sign x) (P := 52) _ (by omega) hT1 hT2 (by omega), Nat.sub_self,
          shiftRightRNE_zero,
          show ((ey.toNat : Int) - 1074 - (S.toNat : Int) + ((52 : Nat) : Int) + 1022).toNat =
            ey.toNat - S.toNat by omega,
          ite_eq_right_of_eq_false _ _ (eq_false (by omega))]
      have hv : ((ey - S) <<< 52 + T).toNat = (ey.toNat - S.toNat) * 2 ^ 52 + T.toNat := by
        rw [Sbpf.toNat_add', BitVec.toNat_shiftLeft, Nat.shiftLeft_eq, BitVec.toNat_sub_of_le
          (BitVec.not_lt.mp (by rw [BitVec.lt_def]; omega))]
        rw [Nat.mod_eq_of_lt (show (ey.toNat - S.toNat) * 2 ^ 52 < 2 ^ 64 by omega),
          Nat.mod_eq_of_lt (by omega)]
      rw [hr, fmod_or_sign _ _ (by omega), hv, Nat.add_comm]
      refine ⟨rfl, isNaN_of_le _ ?_⟩
      rw [BitVec.toNat_ofNat]
      rcases hsb with h | h <;> rw [h] <;> omega


/-! ## The model's cases -/

theorem fmod_natAbs_tmod (s t : Bool) (A B : Nat) :
    (signed s A - (signed s A).tdiv (signed t B) * signed t B).natAbs = A % B := by
  rw [show signed s A - (signed s A).tdiv (signed t B) * signed t B =
      (signed s A).tmod (signed t B) by rw [Int.tmod_def, Int.mul_comm], Int.natAbs_tmod]
  cases s <;> cases t <;> simp [signed]

theorem fmod_of_nan_left {x y : Bits} (h : decode x = .nan) : fmod x y = nanBits := by
  unfold fmod; rw [h]

theorem fmod_of_inf_left {x y : Bits} {s : Bool} (h : decode x = .inf s) : fmod x y = nanBits := by
  unfold fmod; rw [h]; cases decode y <;> rfl

theorem fmod_of_nan_right {x y : Bits} (h : decode y = .nan) : fmod x y = nanBits := by
  unfold fmod; rw [h]; cases decode x <;> rfl

theorem fmod_of_zero_right {x y : Bits} {t : Bool} (h : decode y = .zero t) :
    fmod x y = nanBits := by
  unfold fmod; rw [h]; cases decode x <;> rfl

theorem fmod_of_zero_left {x y : Bits} {s : Bool} (h : decode x = .zero s)
    (h1 : decode y ≠ .nan) (h2 : ∀ t, decode y ≠ .zero t) : fmod x y = x := by
  unfold fmod; rw [h]
  cases hy : decode y with
  | nan => exact absurd hy h1
  | zero t => exact absurd hy (h2 t)
  | _ => rfl

theorem fmod_of_inf_right {x y : Bits} {s t : Bool} {m : Nat} {e : Int}
    (hx : decode x = .finite s m e) (hy : decode y = .inf t) : fmod x y = x := by
  unfold fmod; rw [hx, hy]

theorem fmod_of_finite {x y : Bits} {s t : Bool} {mx my : Nat} {ex ey : Int}
    (hx : decode x = .finite s mx ex) (hy : decode y = .finite t my ey) :
    fmod x y = roundExact s ((mx * 2 ^ (ex - min ex ey).toNat) % (my * 2 ^ (ey - min ex ey).toNat))
      (min ex ey) := by
  unfold fmod; rw [hx, hy]; simp only [fmod_natAbs_tmod]

/-- `|x| < |y|` (`y`'s exponent `k` above `x`'s, `x`'s significand below `y`'s scaled):
the remainder is `x`. -/
theorem fmod_of_lt {x y : Bits} {s t : Bool} {mx my : Nat} {ex ey : Int} (k : Nat)
    (hk : ey = ex + k) (hx : decode x = .finite s mx ex) (hy : decode y = .finite t my ey)
    (hlt : mx < my * 2 ^ k) (hself : roundExact s mx ex = x) : fmod x y = x := by
  rw [fmod_of_finite hx hy, show min ex ey = ex by omega, show (ex - ex).toNat = 0 by omega,
    show (ey - ex).toNat = k by omega, Nat.pow_zero, Nat.mul_one, Nat.mod_eq_of_lt hlt, hself]

/-- `|x| ≥ |y|` with `x`'s exponent `k` above `y`'s: the remainder `(mx · 2^k) mod my` at
`y`'s exponent. -/
theorem fmod_of_ge {x y : Bits} {s t : Bool} {mx my : Nat} {ex ey : Int} (k : Nat)
    (hk : ex = ey + k) (hx : decode x = .finite s mx ex) (hy : decode y = .finite t my ey) :
    fmod x y = roundExact s (mx * 2 ^ k % my) ey := by
  rw [fmod_of_finite hx hy, show min ex ey = ey by omega, show (ey - ey).toNat = 0 by omega,
    show (ex - ey).toNat = k by omega, Nat.pow_zero, Nat.mul_one]

theorem fmod_isQuietNaN_nanBits : isQuietNaN nanBits = true := by decide

/-! ## The transcription is the model -/

theorem fmodImpl_agrees (x y : BitVec 64) : AgreesQNaN (fmod x y) (fmodImpl x y) := by
  have hX := x.isLt
  have hY := y.isLt
  have hux := fmod_toNat_abs x
  have huy := fmod_toNat_abs y
  -- a result that is the model's and not a NaN, or the quiet NaN
  have ok : ∀ r, fmod x y = r → isNaN r = false → AgreesQNaN (fmod x y) r := by
    intro r h hn; rw [h]; simp [AgreesQNaN, hn]
  have nan : fmod x y = nanBits → AgreesQNaN (fmod x y) 0x7ff8000000000000#64 := by
    intro h; rw [h]; decide
  simp only [fmodImpl]
  by_cases c1 : 0x7fefffffffffffff#64 < x &&& 0x7fffffffffffffff#64
  · rw [ite_eq_left_of_eq_true _ _ (eq_true c1)]
    rw [BitVec.lt_def, hux] at c1
    apply nan
    by_cases hn : 0x7ff0000000000000 < x.toNat % 2 ^ 63
    · exact fmod_of_nan_left (fmod_decode_nan x hn)
    · exact fmod_of_inf_left (fmod_decode_inf x (by simp only [BitVec.toNat_ofNat] at c1; omega))
  rw [ite_eq_right_of_eq_false _ _ (eq_false c1)]
  rw [BitVec.lt_def, hux] at c1
  simp only [BitVec.toNat_ofNat] at c1
  by_cases c2 : (y &&& 0x7fffffffffffffff#64) + 0x800fffffffffffff#64 < 0x8010000000000000#64
  · rw [ite_eq_left_of_eq_true _ _ (eq_true c2)]
    rw [BitVec.lt_def, Sbpf.toNat_add', huy] at c2
    simp only [BitVec.toNat_ofNat] at c2
    apply nan
    by_cases hz : y.toNat % 2 ^ 63 = 0
    · exact fmod_of_zero_right (fmod_decode_zero y hz)
    · exact fmod_of_nan_right (fmod_decode_nan y (by omega))
  rw [ite_eq_right_of_eq_false _ _ (eq_false c2)]
  rw [BitVec.lt_def, Sbpf.toNat_add', huy] at c2
  simp only [BitVec.toNat_ofNat] at c2
  have hx0 : x.toNat % 2 ^ 63 < 0x7ff0000000000000 := by omega
  have hy0 : 0 < y.toNat % 2 ^ 63 := by omega
  have hy1 : y.toNat % 2 ^ 63 ≤ 0x7ff0000000000000 := by omega
  -- `y`'s decoding when it is finite
  have hdy : y.toNat % 2 ^ 63 < 0x7ff0000000000000 → (y.toNat % 2 ^ 63 < 2 ^ 52 ∧
      decode y = .finite (sign y) (y.toNat % 2 ^ 63) (-1074)) ∨ (2 ^ 52 ≤ y.toNat % 2 ^ 63 ∧
      decode y = .finite (sign y) (2 ^ 52 + y.toNat % 2 ^ 52) ((y.toNat % 2 ^ 63 / 2 ^ 52 : Nat) - 1075)) := by
    intro h
    by_cases hs : y.toNat % 2 ^ 63 < 2 ^ 52
    · exact .inl ⟨hs, fmod_decode_sub y hy0 hs⟩
    · exact .inr ⟨by omega, fmod_decode_normal y (by omega) h⟩
  by_cases c3 : x &&& 0x7fffffffffffffff#64 < y &&& 0x7fffffffffffffff#64
  · -- `|x| < |y|`: `x`
    rw [ite_eq_left_of_eq_true _ _ (eq_true c3)]
    rw [BitVec.lt_def, hux, huy] at c3
    have hxn : isNaN x = false := isNaN_of_le x (by omega)
    apply ok x _ hxn
    by_cases hz : x.toNat % 2 ^ 63 = 0
    · refine fmod_of_zero_left (fmod_decode_zero x hz) ?_ ?_
      · by_cases hi : y.toNat % 2 ^ 63 = 0x7ff0000000000000
        · rw [fmod_decode_inf y hi]; simp
        · rcases hdy (by omega) with ⟨_, h⟩ | ⟨_, h⟩ <;> rw [h] <;> simp
      · intro t
        by_cases hi : y.toNat % 2 ^ 63 = 0x7ff0000000000000
        · rw [fmod_decode_inf y hi]; simp
        · rcases hdy (by omega) with ⟨_, h⟩ | ⟨_, h⟩ <;> rw [h] <;> simp
    by_cases hi : y.toNat % 2 ^ 63 = 0x7ff0000000000000
    · by_cases hs : x.toNat % 2 ^ 63 < 2 ^ 52
      · exact fmod_of_inf_right (fmod_decode_sub x (by omega) hs) (fmod_decode_inf y hi)
      · exact fmod_of_inf_right (fmod_decode_normal x (by omega) hx0) (fmod_decode_inf y hi)
    -- both finite, `|x| < |y|`: the remainder is `x`
    by_cases hs : x.toNat % 2 ^ 63 < 2 ^ 52
    · rcases hdy (by omega) with ⟨_, h⟩ | ⟨h1, h⟩
      · exact fmod_of_lt 0 (by omega) (fmod_decode_sub x (by omega) hs) h (by omega)
          (fmod_roundExact_self_sub x hs)
      · refine fmod_of_lt ((y.toNat % 2 ^ 63 / 2 ^ 52 : Nat) - 1) (by omega)
          (fmod_decode_sub x (by omega) hs) h ?_ (fmod_roundExact_self_sub x hs)
        have := Nat.one_le_two_pow (n := (y.toNat % 2 ^ 63 / 2 ^ 52 : Nat) - 1)
        have := Nat.mul_le_mul_left (2 ^ 52 + y.toNat % 2 ^ 52) this
        omega
    · have h1 : 2 ^ 52 ≤ y.toNat % 2 ^ 63 := by omega
      have h := fmod_decode_normal y h1 (by omega)
      have hle : x.toNat % 2 ^ 63 / 2 ^ 52 ≤ y.toNat % 2 ^ 63 / 2 ^ 52 := Nat.div_le_div_right (by omega)
      refine fmod_of_lt (y.toNat % 2 ^ 63 / 2 ^ 52 - x.toNat % 2 ^ 63 / 2 ^ 52) (by omega)
        (fmod_decode_normal x (by omega) hx0) h ?_ (fmod_roundExact_self_normal x (by omega) hx0)
      by_cases he : y.toNat % 2 ^ 63 / 2 ^ 52 = x.toNat % 2 ^ 63 / 2 ^ 52
      · rw [he, Nat.sub_self, Nat.pow_zero, Nat.mul_one]
        omega
      · have : 2 ≤ 2 ^ (y.toNat % 2 ^ 63 / 2 ^ 52 - x.toNat % 2 ^ 63 / 2 ^ 52) := by
          calc 2 = 2 ^ 1 := rfl
            _ ≤ _ := Nat.pow_le_pow_right (by decide) (by omega)
        have := Nat.mul_le_mul_left (2 ^ 52 + y.toNat % 2 ^ 52) this
        omega
  rw [ite_eq_right_of_eq_false _ _ (eq_false c3)]
  rw [BitVec.lt_def, hux, huy] at c3
  have hfx : x.toNat % 2 ^ 63 % 2 ^ 52 = x.toNat % 2 ^ 52 := by omega
  have hfy : y.toNat % 2 ^ 63 % 2 ^ 52 = y.toNat % 2 ^ 52 := by omega
  by_cases c4 : x &&& 0x7fffffffffffffff#64 < 0x10000000000000#64
  · -- both subnormal: the remainder of the patterns
    rw [ite_eq_left_of_eq_true _ _ (eq_true c4)]
    rw [BitVec.lt_def, hux] at c4
    simp only [BitVec.toNat_ofNat] at c4
    have hm : ((x &&& 0x7fffffffffffffff#64) % (y &&& 0x7fffffffffffffff#64)).toNat =
        x.toNat % 2 ^ 63 % (y.toNat % 2 ^ 63) := by rw [BitVec.toNat_umod, hux, huy]
    have hlt : x.toNat % 2 ^ 63 % (y.toNat % 2 ^ 63) < 2 ^ 52 :=
      Nat.lt_of_le_of_lt (Nat.mod_le _ _) (by omega)
    have hr : fmod x y = BitVec.ofNat 64 (signBit (sign x) + x.toNat % 2 ^ 63 % (y.toNat % 2 ^ 63)) := by
      rw [fmod_of_ge 0 (by omega) (fmod_decode_sub x (by omega) (by omega))
        (fmod_decode_sub y hy0 (by omega)), Nat.pow_zero, Nat.mul_one, fmod_roundExact_sub _ _ hlt]
    rw [and_sign, fmod_or_sign _ _ (by omega), hm, Nat.add_comm]
    apply ok _ hr
    apply isNaN_of_le
    rw [BitVec.toNat_ofNat]
    have : signBit (sign x) = 0 ∨ signBit (sign x) = 2 ^ 63 := by cases sign x <;> simp [signBit]
    rcases this with h | h <;> rw [h] <;> omega
  rw [ite_eq_right_of_eq_false _ _ (eq_false c4)]
  rw [BitVec.lt_def, hux] at c4
  simp only [BitVec.toNat_ofNat] at c4
  have hMX := fmod_toNat_sig (x &&& 0x7fffffffffffffff#64)
  rw [hux, hfx] at hMX
  have hdx := fmod_decode_normal x (by omega) hx0
  have hsh : ((x &&& 0x7fffffffffffffff#64) >>> 52).toNat = x.toNat % 2 ^ 63 / 2 ^ 52 := by
    rw [BitVec.toNat_ushiftRight, hux, Nat.shiftRight_eq_div_pow]
  have hE : 1 ≤ x.toNat % 2 ^ 63 / 2 ^ 52 ∧ x.toNat % 2 ^ 63 / 2 ^ 52 ≤ 2046 := by omega
  by_cases c5 : 0xfffffffffffff#64 < y &&& 0x7fffffffffffffff#64
  · -- `y` normal
    simp only [c5, ite_true]
    rw [BitVec.lt_def, huy] at c5
    simp only [BitVec.toNat_ofNat] at c5
    have hMY := fmod_toNat_sig (y &&& 0x7fffffffffffffff#64)
    rw [huy, hfy] at hMY
    have hdy' := fmod_decode_normal y (by omega) (by omega)
    have hshy : ((y &&& 0x7fffffffffffffff#64) >>> 52).toNat = y.toNat % 2 ^ 63 / 2 ^ 52 := by
      rw [BitVec.toNat_ushiftRight, huy, Nat.shiftRight_eq_div_pow]
    have hF : 1 ≤ y.toNat % 2 ^ 63 / 2 ^ 52 ∧
        y.toNat % 2 ^ 63 / 2 ^ 52 ≤ x.toNat % 2 ^ 63 / 2 ^ 52 :=
      ⟨by omega, Nat.div_le_div_right (by omega)⟩
    have hEY : ((y &&& 0x7fffffffffffffff#64) >>> 52 + 0xffffffffffffffff#64).toNat =
        y.toNat % 2 ^ 63 / 2 ^ 52 - 1 := by
      rw [Sbpf.toNat_add', hshy, BitVec.toNat_ofNat]; omega
    have hD : ((x &&& 0x7fffffffffffffff#64) >>> 52 + ((y &&& 0x7fffffffffffffff#64) >>> 52 +
        0xffffffffffffffff#64 ^^^ 0xffffffffffffffff#64)).toNat =
        x.toNat % 2 ^ 63 / 2 ^ 52 - y.toNat % 2 ^ 63 / 2 ^ 52 := by
      rw [Sbpf.toNat_add', fmod_toNat_not, hEY, hsh]; omega
    generalize hq : fmodReduce _ _ _ = q
    have hqv := fmodReduce_toNat ((x &&& 0x7fffffffffffffff#64) &&& 0xfffffffffffff#64 |||
      0x10000000000000#64) ((x &&& 0x7fffffffffffffff#64) >>> 52 +
        ((y &&& 0x7fffffffffffffff#64) >>> 52 + 0xffffffffffffffff#64 ^^^ 0xffffffffffffffff#64))
      ((y &&& 0x7fffffffffffffff#64) &&& 0xfffffffffffff#64 ||| 0x10000000000000#64)
      (by omega) (by omega) (by omega)
    rw [hq, hMX, hMY, hD] at hqv
    have hqlt : q.toNat < 2 ^ 53 := by
      rw [hqv]; exact Nat.lt_of_lt_of_le (Nat.mod_lt _ (by omega)) (by omega)
    obtain ⟨h1, h2⟩ := fmodTail_eq q ((y &&& 0x7fffffffffffffff#64) >>> 52 + 0xffffffffffffffff#64)
      x hqlt (by omega)
    rw [h1]
    apply ok _ _ h2
    rw [fmod_of_ge (x.toNat % 2 ^ 63 / 2 ^ 52 - y.toNat % 2 ^ 63 / 2 ^ 52) (by omega) hdx hdy', hqv,
      hEY, show (((y.toNat % 2 ^ 63 / 2 ^ 52 - 1 : Nat) : Int) - 1074) =
        ((y.toNat % 2 ^ 63 / 2 ^ 52 : Nat) : Int) - 1075 by omega]
  · -- `y` subnormal
    simp only [c5, ite_false]
    rw [BitVec.lt_def, huy] at c5
    simp only [BitVec.toNat_ofNat] at c5
    have hdy' := fmod_decode_sub y hy0 (by omega)
    have hD : ((x &&& 0x7fffffffffffffff#64) >>> 52 + (0#64 ^^^ 0xffffffffffffffff#64)).toNat =
        x.toNat % 2 ^ 63 / 2 ^ 52 - 1 := by
      rw [Sbpf.toNat_add', fmod_toNat_not, hsh]; simp only [BitVec.toNat_ofNat]; omega
    generalize hq : fmodReduce _ _ _ = q
    have hqv := fmodReduce_toNat ((x &&& 0x7fffffffffffffff#64) &&& 0xfffffffffffff#64 |||
      0x10000000000000#64) ((x &&& 0x7fffffffffffffff#64) >>> 52 + (0#64 ^^^ 0xffffffffffffffff#64))
      (y &&& 0x7fffffffffffffff#64) (by omega) (by omega) (by omega)
    rw [hq, hMX, huy, hD] at hqv
    have hqlt : q.toNat < 2 ^ 53 := by
      rw [hqv]; exact Nat.lt_of_lt_of_le (Nat.mod_lt _ (by omega)) (by omega)
    obtain ⟨h1, h2⟩ := fmodTail_eq q 0#64 x hqlt (by decide)
    rw [h1]
    apply ok _ _ h2
    rw [fmod_of_ge (x.toNat % 2 ^ 63 / 2 ^ 52 - 1) (by omega) hdx hdy', hqv]
    congr 1

end Builtins.Float
