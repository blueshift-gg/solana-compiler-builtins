import Builtins.Float.Fmodf.Impl
import Builtins.Float.Fmodf.Spec
import Builtins.Float.Extendsfdf2Math
import Ieee754.Binary32.Fmod
import Sbpf.Symbolic

/-!
# `fmodf`, layer 2: the transcription is the model

`fmodfImpl_agrees`: for every pair of argument registers, `fmodfImpl x y` is below `2^32`
and its low half is `Binary32.fmod` of the low halves (`Ieee754/Binary32/Fmod.lean`), a
quiet NaN where the model is a NaN (`fmodfAgrees`). The binary32 twin of
`Builtins/Float/Fmod/Math.lean`:

* `fmodfReduce_toNat`: the loop computes `mx · 2^d mod my`;
* `fmodfNorm_spec`: the halving steps shift a nonzero `r < 2^24` to `T ∈ [2^23, 2^24)`;
* `fmodf_roundExact`: the model's rounding of the remainder `q · 2^(ey - 149)`, exact;
* `fmodfTail_eq`: the packing is that rounding, under the sign;
* the model's cases (`fmodf_of_*`) and the case analysis of `fmodfImpl`.
-/

namespace Builtins.Float

open Ieee754
open Ieee754.Binary64 (signed log2_eq_of_bounds log2_bounds)

/-! ## Bits -/

theorem fmodf_and_bit31 (z : Nat) (hz : z < 2 ^ 32) : z &&& 2 ^ 31 = z / 2 ^ 31 * 2 ^ 31 := by
  rw [← Nat.shiftRight_eq_div_pow, ← Nat.shiftLeft_eq]
  apply Nat.eq_of_testBit_eq; intro i
  simp only [Nat.testBit_and, Nat.testBit_two_pow, Nat.testBit_shiftLeft, Nat.testBit_shiftRight]
  by_cases h : i = 31
  · subst h; simp
  · by_cases h2 : 31 ≤ i
    · have : z.testBit (31 + (i - 31)) = false := by
        apply Nat.testBit_lt_two_pow
        calc z < 2 ^ 32 := hz
          _ ≤ 2 ^ (31 + (i - 31)) := Nat.pow_le_pow_right (by decide) (by omega)
      rw [show 31 + (i - 31) = i by omega] at this
      simp [h2, this, show ¬ (31 = i) by omega]
    · simp [h2, show ¬ (31 = i) by omega]

theorem fmodf_sx (x : BitVec 64) :
    ((x <<< 32 >>> 32) &&& 0x80000000#64).toNat = Binary32.signBit (Binary32.sign (f32Arg x)) := by
  have hz : (x <<< 32 >>> 32).toNat = x.toNat % 2 ^ 32 := by
    rw [BitVec.toNat_ushiftRight, BitVec.toNat_shiftLeft, Nat.shiftLeft_eq, Nat.shiftRight_eq_div_pow]
    have := x.isLt
    rw [show (2 : Nat) ^ 64 = 2 ^ 32 * 2 ^ 32 by decide, Nat.mod_mul_right_div_self, Nat.mul_div_cancel _ (by decide)]
  rw [BitVec.toNat_and, show (0x80000000#64).toNat = 2 ^ 31 from rfl, hz,
    fmodf_and_bit31 _ (Nat.mod_lt _ (by decide))]
  unfold Binary32.signBit Binary32.sign
  rw [toNat_f32Arg]
  by_cases h : 2 ^ 31 ≤ x.toNat % 2 ^ 32
  · simp only [h, decide_true, ite_true]; omega
  · simp only [h, decide_false, Bool.false_eq_true, ite_false]; omega

theorem fmodf_toNat_abs (a : BitVec 64) :
    (a &&& 0x7fffffff#64).toNat = a.toNat % 2 ^ 31 := by
  rw [BitVec.toNat_and, show (0x7fffffff#64).toNat = 2 ^ 31 - 1 from rfl,
    Nat.and_two_pow_sub_one_eq_mod]

theorem fmodf_signBit (s : Bool) : Binary32.signBit s = 0 ∨ Binary32.signBit s = 2 ^ 31 := by
  cases s <;> simp [Binary32.signBit]

/-- `v ||| sx` with `v < 2^31` adds the sign bit. -/
theorem fmodf_or_sign (v x : BitVec 64) (hv : v.toNat < 2 ^ 31) :
    (v ||| ((x <<< 32 >>> 32) &&& 0x80000000#64)).toNat =
      v.toNat + Binary32.signBit (Binary32.sign (f32Arg x)) := by
  rw [BitVec.toNat_or, fmodf_sx]
  rcases fmodf_signBit (Binary32.sign (f32Arg x)) with h | h <;> rw [h]
  · simp
  · rw [Nat.or_comm, show (2 : Nat) ^ 31 = 2 ^ 31 * 1 by rfl, ← Nat.two_pow_add_eq_or_of_lt hv]
    omega

/-- The low 23 bits with the implicit bit: `2^23 + u mod 2^23`. -/
theorem fmodf_toNat_sig (u : BitVec 64) :
    ((u &&& 0x7fffff#64) ||| 0x800000#64).toNat = 2 ^ 23 + u.toNat % 2 ^ 23 := by
  rw [BitVec.toNat_or, BitVec.toNat_and,
    show (0x7fffff#64).toNat = 2 ^ 23 - 1 from rfl, Nat.and_two_pow_sub_one_eq_mod,
    show (0x800000#64).toNat = 2 ^ 23 * 1 from rfl,
    Nat.or_comm, ← Nat.two_pow_add_eq_or_of_lt (Nat.mod_lt _ (Nat.two_pow_pos 23))]

theorem fmodf_xz (x : BitVec 64) : (x <<< 32 >>> 32).toNat = x.toNat % 2 ^ 32 := by
  rw [BitVec.toNat_ushiftRight, BitVec.toNat_shiftLeft, Nat.shiftLeft_eq, Nat.shiftRight_eq_div_pow]
  rw [show (2 : Nat) ^ 64 = 2 ^ 32 * 2 ^ 32 by decide, Nat.mod_mul_right_div_self,
    Nat.mul_div_cancel _ (by decide)]

/-! ## The reduction -/

theorem fmodfStep_toNat (r my : BitVec 64) (hr : r.toNat < 2 ^ 24) :
    (fmodfStep r my).toNat = r.toNat * 2 ^ 40 % my.toNat := by
  unfold fmodfStep
  rw [BitVec.toNat_umod, BitVec.toNat_shiftLeft, Nat.shiftLeft_eq,
    Nat.mod_eq_of_lt (show r.toNat * 2 ^ 40 < 2 ^ 64 by omega)]

theorem fmodfReduce_toNat (r d my : BitVec 64) (hm : 0 < my.toNat) (hm' : my.toNat < 2 ^ 24)
    (hr : r.toNat < 2 ^ 24) : (fmodfReduce r d my).toNat = r.toNat * 2 ^ d.toNat % my.toNat := by
  by_cases h1 : 0x27#64 < d
  · rw [fmodfReduce_step h1]
    have hd : (d + 0xffffffffffffffd8#64).toNat = d.toNat - 40 := by bv_omega
    have hS := fmodfStep_toNat r my hr
    rw [fmodfReduce_toNat _ _ my hm hm' (by rw [hS]; exact Nat.lt_of_lt_of_le (Nat.mod_lt _ hm) (by omega)),
      hS, hd, Nat.mod_mul_mod, Nat.mul_assoc, ← Nat.pow_add,
      show 40 + (d.toNat - 40) = d.toNat by bv_omega]
  · rw [fmodfReduce_last h1, BitVec.toNat_umod, BitVec.toNat_shiftLeft, Nat.shiftLeft_eq]
    have hd : d.toNat ≤ 39 := by bv_omega
    rw [Nat.mod_eq_of_lt (show d.toNat < 64 by omega)]
    have : 2 ^ d.toNat ≤ 2 ^ 39 := Nat.pow_le_pow_right (by decide) hd
    have : r.toNat * 2 ^ d.toNat < 2 ^ 64 :=
      Nat.lt_of_le_of_lt (Nat.mul_le_mul_left _ this) (by omega)
    rw [Nat.mod_eq_of_lt this]
termination_by d.toNat
decreasing_by bv_omega

/-! ## The normalization -/

/-- One halving step of `fmodfNorm`, on the values (as `fmodNorm_step`, below `2^24`). -/
theorem fmodfNorm_step (R : Nat) (t s : BitVec 64) (k thr : Nat) (hthr : thr < 2 ^ 64)
    (hk : k < 64) (hmul : (thr + 1) * 2 ^ k ≤ 2 ^ 24)
    (hT : t.toNat = R * 2 ^ s.toNat) (hlo : thr + 1 ≤ t.toNat * 2 ^ k) (hhi : t.toNat < 2 ^ 24)
    (hs : s.toNat + k < 2 ^ 64) :
    (if BitVec.ofNat 64 thr < t then t else t <<< k).toNat =
        R * 2 ^ (if BitVec.ofNat 64 thr < t then s else s + BitVec.ofNat 64 k).toNat ∧
      thr + 1 ≤ (if BitVec.ofNat 64 thr < t then t else t <<< k).toNat ∧
      (if BitVec.ofNat 64 thr < t then t else t <<< k).toNat < 2 ^ 24 ∧
      (if BitVec.ofNat 64 thr < t then s else s + BitVec.ofNat 64 k).toNat ≤ s.toNat + k := by
  by_cases hc : BitVec.ofNat 64 thr < t
  · simp only [hc, ite_true]
    rw [BitVec.lt_def, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hthr] at hc
    exact ⟨hT, by omega, hhi, by omega⟩
  · simp only [hc, ite_false]
    rw [BitVec.lt_def, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hthr] at hc
    have hm : t.toNat * 2 ^ k < 2 ^ 24 := by
      calc t.toNat * 2 ^ k < (thr + 1) * 2 ^ k := Nat.mul_lt_mul_of_pos_right (by omega) (Nat.two_pow_pos k)
        _ ≤ 2 ^ 24 := hmul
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

/-- `fmodfNorm` shifts a nonzero `r < 2^24` left by `S` places to `T ∈ [2^23, 2^24)`, then
packs: `r << ey` if `ey < S`, else `((ey - S) << 23) + T`, under `sx`. -/
theorem fmodfNorm_spec (r ey sx : BitVec 64) (h0 : r.toNat ≠ 0) (h : r.toNat < 2 ^ 24) :
    ∃ S T : BitVec 64, T.toNat = r.toNat * 2 ^ S.toNat ∧ 2 ^ 23 ≤ T.toNat ∧ T.toNat < 2 ^ 24 ∧
      fmodfNorm r ey sx =
        if ey < S then r <<< (ey.toNat % 64) ||| sx else (ey - S) <<< 23 + T ||| sx := by
  unfold fmodfNorm
  extract_lets s1 t1 s2 t2 s3 t3 s4 t4
  have h1 : t1.toNat = r.toNat * 2 ^ s1.toNat ∧ 2 ^ 16 ≤ t1.toNat ∧ t1.toNat < 2 ^ 24 ∧
      s1.toNat ≤ 16 ∧ (s1 = 0#64 ∨ s1 = 8#64 ∨ s1 = 16#64) := by
    simp only [t1, s1]
    by_cases hc : 255#64 < r
    · simp only [hc, ite_true]
      rw [BitVec.lt_def, BitVec.toNat_ofNat] at hc
      by_cases hc' : 65535#64 < r
      · simp only [hc', ite_true]
        rw [BitVec.lt_def, BitVec.toNat_ofNat] at hc'
        refine ⟨by simp, by omega, h, by simp, by simp⟩
      · simp only [hc', ite_false]
        rw [BitVec.lt_def, BitVec.toNat_ofNat] at hc'
        rw [BitVec.toNat_shiftLeft, Nat.shiftLeft_eq,
          Nat.mod_eq_of_lt (show r.toNat * 2 ^ 8 < 2 ^ 64 by omega)]
        refine ⟨by simp, by omega, by omega, by simp, by simp⟩
    · simp only [hc, ite_false]
      rw [BitVec.lt_def, BitVec.toNat_ofNat] at hc
      rw [BitVec.toNat_shiftLeft, Nat.shiftLeft_eq,
        Nat.mod_eq_of_lt (show r.toNat * 2 ^ 16 < 2 ^ 64 by omega)]
      refine ⟨by simp, by omega, by omega, by simp, by simp⟩
  have e2 : s1 ||| 4#64 = s1 + 4#64 := by
    rcases h1.2.2.2.2 with h | h | h <;> rw [h] <;> decide
  have h2 := fmodfNorm_step r.toNat t1 s1 4 1048575 (by decide) (by decide) (by decide)
    h1.1 (by omega) h1.2.2.1 (by omega)
  have hs2 : s2 = if 1048575#64 < t1 then s1 else s1 + 4#64 := by simp only [s2, e2]
  rw [← hs2] at h2
  replace h2 : t2.toNat = r.toNat * 2 ^ s2.toNat ∧ 1048575 + 1 ≤ t2.toNat ∧
    t2.toNat < 2 ^ 24 ∧ s2.toNat ≤ s1.toNat + 4 := h2
  have h3 := fmodfNorm_step r.toNat t2 s2 2 4194303 (by decide) (by decide) (by decide)
    h2.1 (by omega) h2.2.2.1 (by omega)
  replace h3 : t3.toNat = r.toNat * 2 ^ s3.toNat ∧ 4194303 + 1 ≤ t3.toNat ∧
    t3.toNat < 2 ^ 24 ∧ s3.toNat ≤ s2.toNat + 2 := h3
  have h4 := fmodfNorm_step r.toNat t3 s3 1 8388607 (by decide) (by decide) (by decide)
    h3.1 (by omega) h3.2.2.1 (by omega)
  replace h4 : t4.toNat = r.toNat * 2 ^ s4.toNat ∧ 8388607 + 1 ≤ t4.toNat ∧
    t4.toNat < 2 ^ 24 ∧ s4.toNat ≤ s3.toNat + 1 := h4
  exact ⟨s4, t4, h4.1, by omega, h4.2.2.1, rfl⟩

/-! ## The model's rounding of the remainder -/

/-- The exact binary32 rounding of `q · 2^(ey - 149)` (`0 < q`, `q · 2^S ∈ [2^23, 2^24)`,
`ey ≤ 253`): a subnormal `q · 2^ey` if `ey < S`, else the normal `(ey - S) · 2^23 + q · 2^S`
(the implicit bit adding one to the exponent field). -/
theorem fmodf_roundExact (s : Bool) (q ey S : Nat) (hq : q ≠ 0) (h1 : 2 ^ 23 ≤ q * 2 ^ S)
    (h2 : q * 2 ^ S < 2 ^ 24) (hey : ey ≤ 253) :
    Binary32.roundExact s q ((ey : Int) - 149) =
      if ey < S then BitVec.ofNat 32 (Binary32.signBit s + q * 2 ^ ey)
      else BitVec.ofNat 32 (Binary32.signBit s + ((ey - S) * 2 ^ 23 + q * 2 ^ S)) := by
  have hlog : Nat.log2 (q * 2 ^ S) = 23 := log2_eq_of_bounds h1 h2
  rw [Binary64.log2_mul_pow hq] at hlog
  have hS : S ≤ 23 := by omega
  unfold Binary32.roundExact
  rw [ite_eq_right hq]
  by_cases hc : ey < S
  · rw [ite_eq_left hc]
    have hqt : Binary32.quantum ((Nat.log2 q : Int) + ((ey : Int) - 149)) = -149 := by
      unfold Binary32.quantum; omega
    simp only [hqt]
    have hlt : q * 2 ^ ey < 2 ^ 23 := by
      have : q * 2 ^ ey * 2 ^ (S - ey) = q * 2 ^ S := by
        rw [Nat.mul_assoc, ← Nat.pow_add]; congr 2; omega
      have : 2 ≤ 2 ^ (S - ey) := by
        calc 2 = 2 ^ 1 := rfl
          _ ≤ 2 ^ (S - ey) := Nat.pow_le_pow_right (by decide) (by omega)
      have := Nat.mul_le_mul_left (q * 2 ^ ey) this
      omega
    simp only [show ((-149 : Int) ≤ (ey : Int) - 149) by omega, ite_true,
      show ((ey : Int) - 149 - -149).toNat = ey by omega]
    rw [ite_eq_right (show ¬ q * 2 ^ ey = 2 ^ 24 by omega)]
    unfold Binary32.pack
    rw [ite_eq_left hlt]
  · rw [ite_eq_right hc]
    have hqt : Binary32.quantum ((Nat.log2 q : Int) + ((ey : Int) - 149)) = (ey : Int) - S - 149 := by
      unfold Binary32.quantum; omega
    simp only [hqt]
    simp only [show ((ey : Int) - S - 149 ≤ (ey : Int) - 149) by omega, ite_true,
      show ((ey : Int) - 149 - ((ey : Int) - S - 149)).toNat = S by omega]
    rw [ite_eq_right (show ¬ q * 2 ^ S = 2 ^ 24 by omega)]
    unfold Binary32.pack
    rw [ite_eq_right (by omega), ite_eq_right (by omega)]
    have : ((ey : Int) - S - 149 + 150).toNat = ey - S + 1 := by omega
    rw [this]
    have : (ey - S + 1) * 2 ^ 23 = (ey - S) * 2 ^ 23 + 2 ^ 23 := by rw [Nat.add_mul, Nat.one_mul]
    exact congrArg (BitVec.ofNat 32) (by omega)

theorem fmodf_isNaN_ofNat (v : Nat) (h : v % 2 ^ 31 < 0x7f800000) :
    Binary32.isNaN (BitVec.ofNat 32 v) = false := by
  unfold Binary32.isNaN Binary32.decode Binary32.biasedExp Binary32.fraction
  simp only [BitVec.toNat_ofNat]
  rw [ite_eq_right (by omega)]
  split <;> (try split) <;> simp

/-- The remainder `q < 2^24` at the exponent `ey - 149` (`ey ≤ 253`), packed by `fmodfTail`
under the sign of `x`: a pattern below `2^32` whose low half is the model's (exact)
rounding of it, not a NaN. -/
theorem fmodfTail_eq (q ey x : BitVec 64) (hq : q.toNat < 2 ^ 24) (hey : ey.toNat ≤ 253) :
    ∃ v : Nat, v < 2 ^ 32 ∧
      (fmodfTail q ey ((x <<< 32 >>> 32) &&& 0x80000000#64)).toNat = v ∧
      BitVec.ofNat 32 v = Binary32.roundExact (Binary32.sign (f32Arg x)) q.toNat ((ey.toNat : Int) - 149) ∧
      Binary32.isNaN (BitVec.ofNat 32 v) = false := by
  have hsb := fmodf_signBit (Binary32.sign (f32Arg x))
  by_cases h0 : q = 0#64
  · subst h0
    refine ⟨Binary32.signBit (Binary32.sign (f32Arg x)), by omega, ?_, ?_, ?_⟩
    · simp only [fmodfTail, ite_true]; exact fmodf_sx x
    · simp [Binary32.roundExact, Binary32.zeroBits]
    · apply fmodf_isNaN_ofNat; omega
  · have h0' : q.toNat ≠ 0 := fun h => h0 (BitVec.eq_of_toNat_eq (by simp [h]))
    obtain ⟨S, T, hT, hT1, hT2, hn⟩ :=
      fmodfNorm_spec q ey ((x <<< 32 >>> 32) &&& 0x80000000#64) h0' hq
    simp only [fmodfTail, h0, ite_false, hn]
    have hS : S.toNat < 24 := by
      have : 2 ^ S.toNat < 2 ^ 24 := by
        calc 2 ^ S.toNat ≤ q.toNat * 2 ^ S.toNat := Nat.le_mul_of_pos_left _ (by omega)
          _ < 2 ^ 24 := hT ▸ hT2
      exact (Nat.pow_lt_pow_iff_right (by decide)).1 this
    rw [fmodf_roundExact _ q.toNat ey.toNat S.toNat h0' (hT ▸ hT1) (hT ▸ hT2) hey]
    by_cases hc : ey < S
    · rw [ite_eq_left hc]
      rw [BitVec.lt_def] at hc
      rw [ite_eq_left hc]
      have hlt : q.toNat * 2 ^ ey.toNat < 2 ^ 23 := by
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
      refine ⟨_, ?_, fmodf_or_sign _ x (by omega), ?_, fmodf_isNaN_ofNat _ ?_⟩
      · rw [hsh]; omega
      · rw [hsh, Nat.add_comm]
      · rw [hsh]; omega
    · rw [ite_eq_right hc]
      rw [BitVec.lt_def] at hc
      rw [ite_eq_right hc]
      have hv : ((ey - S) <<< 23 + T).toNat = (ey.toNat - S.toNat) * 2 ^ 23 + T.toNat := by
        rw [Sbpf.toNat_add', BitVec.toNat_shiftLeft, Nat.shiftLeft_eq, BitVec.toNat_sub_of_le
          (BitVec.not_lt.mp (by rw [BitVec.lt_def]; omega))]
        rw [Nat.mod_eq_of_lt (show (ey.toNat - S.toNat) * 2 ^ 23 < 2 ^ 64 by omega),
          Nat.mod_eq_of_lt (by omega)]
      refine ⟨_, ?_, fmodf_or_sign _ x (by omega), ?_, fmodf_isNaN_ofNat _ ?_⟩
      · rw [hv]; omega
      · rw [hv, hT, Nat.add_comm]
      · rw [hv]; omega

/-! ## The model's cases -/

theorem fmodf_natAbs_tmod (s t : Bool) (A B : Nat) :
    (signed s A - (signed s A).tdiv (signed t B) * signed t B).natAbs = A % B := by
  rw [show signed s A - (signed s A).tdiv (signed t B) * signed t B =
      (signed s A).tmod (signed t B) by rw [Int.tmod_def, Int.mul_comm], Int.natAbs_tmod]
  cases s <;> cases t <;> simp [signed]

section
variable {x y : Binary32.Bits}

theorem fmodf_of_nan_left (h : Binary32.decode x = .nan) : Binary32.fmod x y = Binary32.nanBits := by
  unfold Binary32.fmod; rw [h]

theorem fmodf_of_inf_left {s : Bool} (h : Binary32.decode x = .inf s) :
    Binary32.fmod x y = Binary32.nanBits := by
  unfold Binary32.fmod; rw [h]; cases Binary32.decode y <;> rfl

theorem fmodf_of_nan_right (h : Binary32.decode y = .nan) : Binary32.fmod x y = Binary32.nanBits := by
  unfold Binary32.fmod; rw [h]; cases Binary32.decode x <;> rfl

theorem fmodf_of_zero_right {t : Bool} (h : Binary32.decode y = .zero t) :
    Binary32.fmod x y = Binary32.nanBits := by
  unfold Binary32.fmod; rw [h]; cases Binary32.decode x <;> rfl

theorem fmodf_of_zero_left {s : Bool} (h : Binary32.decode x = .zero s)
    (h1 : Binary32.decode y ≠ .nan) (h2 : ∀ t, Binary32.decode y ≠ .zero t) : Binary32.fmod x y = x := by
  unfold Binary32.fmod; rw [h]
  cases hy : Binary32.decode y with
  | nan => exact absurd hy h1
  | zero t => exact absurd hy (h2 t)
  | _ => rfl

theorem fmodf_of_inf_right {s t : Bool} {m : Nat} {e : Int}
    (hx : Binary32.decode x = .finite s m e) (hy : Binary32.decode y = .inf t) :
    Binary32.fmod x y = x := by
  unfold Binary32.fmod; rw [hx, hy]

theorem fmodf_of_finite {s t : Bool} {mx my : Nat} {ex ey : Int}
    (hx : Binary32.decode x = .finite s mx ex) (hy : Binary32.decode y = .finite t my ey) :
    Binary32.fmod x y = Binary32.roundExact s
      ((mx * 2 ^ (ex - min ex ey).toNat) % (my * 2 ^ (ey - min ex ey).toNat)) (min ex ey) := by
  unfold Binary32.fmod; rw [hx, hy]; simp only [fmodf_natAbs_tmod]

theorem fmodf_of_lt {s t : Bool} {mx my : Nat} {ex ey : Int} (k : Nat)
    (hk : ey = ex + k) (hx : Binary32.decode x = .finite s mx ex)
    (hy : Binary32.decode y = .finite t my ey)
    (hlt : mx < my * 2 ^ k) (hself : Binary32.roundExact s mx ex = x) : Binary32.fmod x y = x := by
  rw [fmodf_of_finite hx hy, show min ex ey = ex by omega, show (ex - ex).toNat = 0 by omega,
    show (ey - ex).toNat = k by omega, Nat.pow_zero, Nat.mul_one, Nat.mod_eq_of_lt hlt, hself]

theorem fmodf_of_ge {s t : Bool} {mx my : Nat} {ex ey : Int} (k : Nat)
    (hk : ex = ey + k) (hx : Binary32.decode x = .finite s mx ex)
    (hy : Binary32.decode y = .finite t my ey) :
    Binary32.fmod x y = Binary32.roundExact s (mx * 2 ^ k % my) ey := by
  rw [fmodf_of_finite hx hy, show min ex ey = ey by omega, show (ey - ey).toNat = 0 by omega,
    show (ex - ey).toNat = k by omega, Nat.pow_zero, Nat.mul_one]

end

/-- A finite pattern is the rounding of its decoded value. -/
theorem fmodf_self_sub (a : Binary32.Bits) (h0 : 0 < a.toNat % 2 ^ 31) (h : a.toNat % 2 ^ 31 < 2 ^ 23) :
    Binary32.roundExact (Binary32.sign a) (a.toNat % 2 ^ 31) (-149) = a := by
  have hq : a.toNat % 2 ^ 31 ≠ 0 := by omega
  obtain ⟨hl1, hl2⟩ := log2_bounds hq
  have hL : Nat.log2 (a.toNat % 2 ^ 31) < 23 := (Nat.log2_lt hq).2 h
  have h1 : 2 ^ 23 ≤ a.toNat % 2 ^ 31 * 2 ^ (23 - Nat.log2 (a.toNat % 2 ^ 31)) := by
    calc 2 ^ 23 = 2 ^ Nat.log2 (a.toNat % 2 ^ 31) * 2 ^ (23 - Nat.log2 (a.toNat % 2 ^ 31)) := by
          rw [← Nat.pow_add]; congr 1; omega
      _ ≤ _ := Nat.mul_le_mul_right _ hl1
  have h2 : a.toNat % 2 ^ 31 * 2 ^ (23 - Nat.log2 (a.toNat % 2 ^ 31)) < 2 ^ 24 := by
    calc a.toNat % 2 ^ 31 * 2 ^ (23 - Nat.log2 (a.toNat % 2 ^ 31))
        < 2 ^ (Nat.log2 (a.toNat % 2 ^ 31) + 1) * 2 ^ (23 - Nat.log2 (a.toNat % 2 ^ 31)) :=
          Nat.mul_lt_mul_of_pos_right hl2 (Nat.two_pow_pos _)
      _ = 2 ^ 24 := by rw [← Nat.pow_add]; congr 1; omega
  have := fmodf_roundExact (Binary32.sign a) _ 0 _ hq h1 h2 (by omega)
  rw [show ((0 : Nat) : Int) - 149 = -149 by rfl, ite_eq_left (by omega)] at this
  rw [this]
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_ofNat]
  unfold Binary32.signBit Binary32.sign
  have := a.isLt
  by_cases hs : 2 ^ 31 ≤ a.toNat
  · simp only [hs, decide_true, ite_true]; omega
  · simp only [hs, decide_false, Bool.false_eq_true, ite_false]; omega

theorem fmodf_self_normal (a : Binary32.Bits) (h1 : 2 ^ 23 ≤ a.toNat % 2 ^ 31)
    (h2 : a.toNat % 2 ^ 31 < 0x7f800000) :
    Binary32.roundExact (Binary32.sign a) (2 ^ 23 + a.toNat % 2 ^ 31 % 2 ^ 23)
      ((a.toNat % 2 ^ 31 / 2 ^ 23 : Nat) - 150) = a := by
  have := fmodf_roundExact (Binary32.sign a) (2 ^ 23 + a.toNat % 2 ^ 31 % 2 ^ 23)
    (a.toNat % 2 ^ 31 / 2 ^ 23 - 1) 0 (by omega) (by simp) (by simp; omega) (by omega)
  rw [show (((a.toNat % 2 ^ 31 / 2 ^ 23 - 1 : Nat) : Int) - 149) =
      ((a.toNat % 2 ^ 31 / 2 ^ 23 : Nat) : Int) - 150 by omega, ite_eq_right (by omega)] at this
  rw [this]
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_ofNat]
  unfold Binary32.signBit Binary32.sign
  have := a.isLt
  by_cases hs : 2 ^ 31 ≤ a.toNat
  · simp only [hs, decide_true, ite_true]; omega
  · simp only [hs, decide_false, Bool.false_eq_true, ite_false]; omega

theorem fmodf_f32Arg_ofNat (r : BitVec 64) : f32Arg r = BitVec.ofNat 32 r.toNat := by
  apply BitVec.eq_of_toNat_eq; rw [toNat_f32Arg, BitVec.toNat_ofNat]

/-! ## The transcription is the model -/

theorem fmodfImpl_agrees (x y : BitVec 64) :
    (fmodfImpl x y).toNat < 2 ^ 32 ∧
      fmodfAgrees (Binary32.fmod (f32Arg x) (f32Arg y)) (f32Arg (fmodfImpl x y)) := by
  have hX := x.isLt
  have hY := y.isLt
  have hux := fmodf_toNat_abs x
  have huy := fmodf_toNat_abs y
  have hax : (f32Arg x).toNat = x.toNat % 2 ^ 32 := toNat_f32Arg x
  have hay : (f32Arg y).toNat = y.toNat % 2 ^ 32 := toNat_f32Arg y
  have hax' : (f32Arg x).toNat % 2 ^ 31 = x.toNat % 2 ^ 31 := by rw [hax]; omega
  have hay' : (f32Arg y).toNat % 2 ^ 31 = y.toNat % 2 ^ 31 := by rw [hay]; omega
  -- a result that is the model's and not a NaN
  have ok : ∀ (r : BitVec 64) v, r.toNat = v → v < 2 ^ 32 →
      Binary32.fmod (f32Arg x) (f32Arg y) = BitVec.ofNat 32 v →
      Binary32.isNaN (BitVec.ofNat 32 v) = false →
      r.toNat < 2 ^ 32 ∧ fmodfAgrees (Binary32.fmod (f32Arg x) (f32Arg y)) (f32Arg r) := by
    intro r v hv hlt hm hn
    refine ⟨hv ▸ hlt, ?_⟩
    rw [fmodf_f32Arg_ofNat r, hv, hm]; simp [fmodfAgrees, hn]
  have nan : Binary32.fmod (f32Arg x) (f32Arg y) = Binary32.nanBits →
      (0x7fc00000#64 : BitVec 64).toNat < 2 ^ 32 ∧
        fmodfAgrees (Binary32.fmod (f32Arg x) (f32Arg y)) (f32Arg 0x7fc00000#64) := by
    intro h; rw [h]; decide
  simp only [fmodfImpl]
  by_cases c1 : 0x7f7fffff#64 < x &&& 0x7fffffff#64
  · rw [ite_eq_left_of_eq_true _ _ (eq_true c1)]
    rw [BitVec.lt_def, hux] at c1
    simp only [BitVec.toNat_ofNat] at c1
    apply nan
    by_cases hn : 0x7f800000 < x.toNat % 2 ^ 31
    · exact fmodf_of_nan_left (decodeSf_nan _ (by omega))
    · exact fmodf_of_inf_left (decodeSf_inf _ (by omega))
  rw [ite_eq_right_of_eq_false _ _ (eq_false c1)]
  rw [BitVec.lt_def, hux] at c1
  simp only [BitVec.toNat_ofNat] at c1
  have hz : ∀ z : BitVec 64, (z <<< 32 >>> 32).toNat = z.toNat % 2 ^ 32 := fmodf_xz
  by_cases c2 : ((y &&& 0x7fffffff#64) + 0xffffffff807fffff#64) <<< 32 >>> 32 < 0x80800000#64
  · rw [ite_eq_left_of_eq_true _ _ (eq_true c2)]
    rw [BitVec.lt_def, hz, Sbpf.toNat_add', huy] at c2
    simp only [BitVec.toNat_ofNat] at c2
    apply nan
    by_cases h0 : y.toNat % 2 ^ 31 = 0
    · exact fmodf_of_zero_right (decodeSf_zero _ (by omega))
    · exact fmodf_of_nan_right (decodeSf_nan _ (by omega))
  rw [ite_eq_right_of_eq_false _ _ (eq_false c2)]
  rw [BitVec.lt_def, hz, Sbpf.toNat_add', huy] at c2
  simp only [BitVec.toNat_ofNat] at c2
  have hy0 : 0 < y.toNat % 2 ^ 31 := by omega
  have hy1 : y.toNat % 2 ^ 31 ≤ 0x7f800000 := by omega
  have hx0 : x.toNat % 2 ^ 31 < 0x7f800000 := by omega
  have hsb := fmodf_signBit (Binary32.sign (f32Arg x))
  have hsbv : Binary32.signBit (Binary32.sign (f32Arg x)) + x.toNat % 2 ^ 31 = x.toNat % 2 ^ 32 := by
    unfold Binary32.signBit Binary32.sign; rw [hax]
    by_cases hs : 2 ^ 31 ≤ x.toNat % 2 ^ 32
    · simp only [hs, decide_true, ite_true]; omega
    · simp only [hs, decide_false, Bool.false_eq_true, ite_false]; omega
  have hdy : y.toNat % 2 ^ 31 < 0x7f800000 → (y.toNat % 2 ^ 31 < 2 ^ 23 ∧
      Binary32.decode (f32Arg y) = .finite (Binary32.sign (f32Arg y)) (y.toNat % 2 ^ 31) (-149)) ∨
      (2 ^ 23 ≤ y.toNat % 2 ^ 31 ∧ Binary32.decode (f32Arg y) = .finite (Binary32.sign (f32Arg y))
        (2 ^ 23 + y.toNat % 2 ^ 31 % 2 ^ 23) ((y.toNat % 2 ^ 31 / 2 ^ 23 : Nat) - 150)) := by
    intro h
    by_cases hs : y.toNat % 2 ^ 31 < 2 ^ 23
    · exact .inl ⟨hs, by rw [decodeSf_sub _ (by omega) (by omega), hay']⟩
    · exact .inr ⟨by omega, by rw [decodeSf_normal _ (by omega) (by omega), hay']⟩
  have hdxs : 0 < x.toNat % 2 ^ 31 → x.toNat % 2 ^ 31 < 2 ^ 23 →
      Binary32.decode (f32Arg x) = .finite (Binary32.sign (f32Arg x)) (x.toNat % 2 ^ 31) (-149) := by
    intro h0 h; rw [decodeSf_sub _ (by omega) (by omega), hax']
  have hdxn : 2 ^ 23 ≤ x.toNat % 2 ^ 31 →
      Binary32.decode (f32Arg x) = .finite (Binary32.sign (f32Arg x))
        (2 ^ 23 + x.toNat % 2 ^ 31 % 2 ^ 23) ((x.toNat % 2 ^ 31 / 2 ^ 23 : Nat) - 150) := by
    intro h; rw [decodeSf_normal _ (by omega) (by omega), hax']
  by_cases c3 : x &&& 0x7fffffff#64 < y &&& 0x7fffffff#64
  · -- `|x| < |y|`: `x`
    rw [ite_eq_left_of_eq_true _ _ (eq_true c3)]
    rw [BitVec.lt_def, hux, huy] at c3
    have hv := fmodf_or_sign (x &&& 0x7fffffff#64) x (by omega)
    rw [hux] at hv
    have hself : f32Arg x = BitVec.ofNat 32 (x.toNat % 2 ^ 31 + Binary32.signBit (Binary32.sign (f32Arg x))) := by
      apply BitVec.eq_of_toNat_eq; rw [hax, BitVec.toNat_ofNat]; omega
    refine ok _ _ hv (by omega) ?_ ?_
    · rw [← hself]
      by_cases hz0 : x.toNat % 2 ^ 31 = 0
      · refine fmodf_of_zero_left (decodeSf_zero _ (by omega)) ?_ ?_
        · by_cases hi : y.toNat % 2 ^ 31 = 0x7f800000
          · rw [decodeSf_inf _ (by omega)]; simp
          · rcases hdy (by omega) with ⟨_, h⟩ | ⟨_, h⟩ <;> rw [h] <;> simp
        · intro t
          by_cases hi : y.toNat % 2 ^ 31 = 0x7f800000
          · rw [decodeSf_inf _ (by omega)]; simp
          · rcases hdy (by omega) with ⟨_, h⟩ | ⟨_, h⟩ <;> rw [h] <;> simp
      by_cases hi : y.toNat % 2 ^ 31 = 0x7f800000
      · by_cases hs : x.toNat % 2 ^ 31 < 2 ^ 23
        · exact fmodf_of_inf_right (hdxs (by omega) hs) (decodeSf_inf _ (by omega))
        · exact fmodf_of_inf_right (hdxn (by omega)) (decodeSf_inf _ (by omega))
      by_cases hs : x.toNat % 2 ^ 31 < 2 ^ 23
      · have hself' := fmodf_self_sub (f32Arg x) (by omega) (by omega)
        rw [hax'] at hself'
        rcases hdy (by omega) with ⟨_, h⟩ | ⟨h1, h⟩
        · exact fmodf_of_lt 0 (by omega) (hdxs (by omega) hs) h (by omega) hself'
        · refine fmodf_of_lt ((y.toNat % 2 ^ 31 / 2 ^ 23 : Nat) - 1) (by omega)
            (hdxs (by omega) hs) h ?_ hself'
          have := Nat.one_le_two_pow (n := (y.toNat % 2 ^ 31 / 2 ^ 23 : Nat) - 1)
          have := Nat.mul_le_mul_left (2 ^ 23 + y.toNat % 2 ^ 31 % 2 ^ 23) this
          omega
      · have h1 : 2 ^ 23 ≤ y.toNat % 2 ^ 31 := by omega
        have hself' := fmodf_self_normal (f32Arg x) (by omega) (by omega)
        rw [hax'] at hself'
        rcases hdy (by omega) with ⟨h1', _⟩ | ⟨_, h⟩
        · omega
        have hle : x.toNat % 2 ^ 31 / 2 ^ 23 ≤ y.toNat % 2 ^ 31 / 2 ^ 23 :=
          Nat.div_le_div_right (by omega)
        refine fmodf_of_lt (y.toNat % 2 ^ 31 / 2 ^ 23 - x.toNat % 2 ^ 31 / 2 ^ 23) (by omega)
          (hdxn (by omega)) h ?_ hself'
        by_cases he : y.toNat % 2 ^ 31 / 2 ^ 23 = x.toNat % 2 ^ 31 / 2 ^ 23
        · rw [he, Nat.sub_self, Nat.pow_zero, Nat.mul_one]
          omega
        · have : 2 ≤ 2 ^ (y.toNat % 2 ^ 31 / 2 ^ 23 - x.toNat % 2 ^ 31 / 2 ^ 23) := by
            calc 2 = 2 ^ 1 := rfl
              _ ≤ _ := Nat.pow_le_pow_right (by decide) (by omega)
          have := Nat.mul_le_mul_left (2 ^ 23 + y.toNat % 2 ^ 31 % 2 ^ 23) this
          omega
    · apply fmodf_isNaN_ofNat; omega
  rw [ite_eq_right_of_eq_false _ _ (eq_false c3)]
  rw [BitVec.lt_def, hux, huy] at c3
  have hxz := fmodf_xz x
  -- `ux >>> 23 + (-1)`, `uy >>> 23 + (-1)`: the exponents less one
  have hex : 0x7fffff#64 < x &&& 0x7fffffff#64 →
      ((x &&& 0x7fffffff#64) >>> 23 + 0xffffffffffffffff#64).toNat = x.toNat % 2 ^ 31 / 2 ^ 23 - 1 := by
    intro h
    rw [BitVec.lt_def, hux] at h
    simp only [BitVec.toNat_ofNat] at h
    rw [Sbpf.toNat_add', BitVec.toNat_ushiftRight, hux, Nat.shiftRight_eq_div_pow, BitVec.toNat_ofNat]
    have : 1 ≤ x.toNat % 2 ^ 31 / 2 ^ 23 := (Nat.le_div_iff_mul_le (by decide)).2 (by omega)
    omega
  have hey : 0x7fffff#64 < y &&& 0x7fffffff#64 →
      ((y &&& 0x7fffffff#64) >>> 23 + 0xffffffffffffffff#64).toNat = y.toNat % 2 ^ 31 / 2 ^ 23 - 1 := by
    intro h
    rw [BitVec.lt_def, huy] at h
    simp only [BitVec.toNat_ofNat] at h
    rw [Sbpf.toNat_add', BitVec.toNat_ushiftRight, huy, Nat.shiftRight_eq_div_pow, BitVec.toNat_ofNat]
    have : 1 ≤ y.toNat % 2 ^ 31 / 2 ^ 23 := (Nat.le_div_iff_mul_le (by decide)).2 (by omega)
    omega
  have hmx : (((x <<< 32 >>> 32) &&& 0x7fffff#64) ||| 0x800000#64).toNat =
      2 ^ 23 + x.toNat % 2 ^ 31 % 2 ^ 23 := by
    rw [fmodf_toNat_sig, hxz]; omega
  have hmy : (((y &&& 0x7fffffff#64) &&& 0x7fffff#64) ||| 0x800000#64).toNat =
      2 ^ 23 + y.toNat % 2 ^ 31 % 2 ^ 23 := by
    rw [fmodf_toNat_sig, huy]
  have hE : x.toNat % 2 ^ 31 / 2 ^ 23 ≤ 254 := by omega
  by_cases c4 : 0x7fffff#64 < x &&& 0x7fffffff#64
  · have hex' := hex c4
    rw [BitVec.lt_def, hux] at c4
    simp only [BitVec.toNat_ofNat] at c4
    simp only [show (0x7fffff#64 < x &&& 0x7fffffff#64) by rw [BitVec.lt_def, hux]; simp; omega,
      ite_true]
    by_cases c5 : 0x7fffff#64 < y &&& 0x7fffffff#64
    · -- both normal
      have hey' := hey c5
      simp only [c5, ite_true]
      rw [BitVec.lt_def, huy] at c5
      simp only [BitVec.toNat_ofNat] at c5
      have hF : 1 ≤ y.toNat % 2 ^ 31 / 2 ^ 23 ∧ y.toNat % 2 ^ 31 / 2 ^ 23 ≤ x.toNat % 2 ^ 31 / 2 ^ 23 :=
        ⟨(Nat.le_div_iff_mul_le (by decide)).2 (by omega), Nat.div_le_div_right (by omega)⟩
      have hD : ((x &&& 0x7fffffff#64) >>> 23 + 0xffffffffffffffff#64 -
          ((y &&& 0x7fffffff#64) >>> 23 + 0xffffffffffffffff#64)).toNat =
          x.toNat % 2 ^ 31 / 2 ^ 23 - y.toNat % 2 ^ 31 / 2 ^ 23 := by
        rw [BitVec.toNat_sub_of_le (by rw [BitVec.le_def, hex', hey']; omega), hex', hey']; omega
      generalize hq : fmodfReduce _ _ _ = q
      have hqv := fmodfReduce_toNat (((x <<< 32 >>> 32) &&& 0x7fffff#64) ||| 0x800000#64)
        ((x &&& 0x7fffffff#64) >>> 23 + 0xffffffffffffffff#64 -
          ((y &&& 0x7fffffff#64) >>> 23 + 0xffffffffffffffff#64))
        (((y &&& 0x7fffffff#64) &&& 0x7fffff#64) ||| 0x800000#64) (by omega) (by omega) (by omega)
      rw [hq, hmx, hmy, hD] at hqv
      have hqlt : q.toNat < 2 ^ 24 := by
        rw [hqv]; exact Nat.lt_of_lt_of_le (Nat.mod_lt _ (by omega)) (by omega)
      obtain ⟨v, hv1, hv2, hv3, hv4⟩ := fmodfTail_eq q
        ((y &&& 0x7fffffff#64) >>> 23 + 0xffffffffffffffff#64) x hqlt (by omega)
      refine ok _ v hv2 hv1 ?_ hv4
      rw [hv3]
      rcases hdy (by omega) with ⟨_, _⟩ | ⟨_, h⟩
      · omega
      rw [fmodf_of_ge (x.toNat % 2 ^ 31 / 2 ^ 23 - y.toNat % 2 ^ 31 / 2 ^ 23) (by omega)
          (hdxn (by omega)) h, hqv, hey',
        show (((y.toNat % 2 ^ 31 / 2 ^ 23 - 1 : Nat) : Int) - 149) =
          ((y.toNat % 2 ^ 31 / 2 ^ 23 : Nat) : Int) - 150 by omega]
    · -- `x` normal, `y` subnormal
      simp only [c5, ite_false]
      rw [BitVec.lt_def, huy] at c5
      simp only [BitVec.toNat_ofNat] at c5
      have hD : ((x &&& 0x7fffffff#64) >>> 23 + 0xffffffffffffffff#64 - 0#64).toNat =
          x.toNat % 2 ^ 31 / 2 ^ 23 - 1 := by
        rw [BitVec.sub_zero, hex']
      generalize hq : fmodfReduce _ _ _ = q
      have hqv := fmodfReduce_toNat (((x <<< 32 >>> 32) &&& 0x7fffff#64) ||| 0x800000#64)
        ((x &&& 0x7fffffff#64) >>> 23 + 0xffffffffffffffff#64 - 0#64)
        (y &&& 0x7fffffff#64) (by omega) (by omega) (by omega)
      rw [hq, hmx, huy, hD] at hqv
      have hqlt : q.toNat < 2 ^ 24 := by
        rw [hqv]; exact Nat.lt_of_lt_of_le (Nat.mod_lt _ (by omega)) (by omega)
      obtain ⟨v, hv1, hv2, hv3, hv4⟩ := fmodfTail_eq q 0#64 x hqlt (by decide)
      refine ok _ v hv2 hv1 ?_ hv4
      rw [hv3]
      rcases hdy (by omega) with ⟨_, h⟩ | ⟨_, _⟩
      · rw [fmodf_of_ge (x.toNat % 2 ^ 31 / 2 ^ 23 - 1) (by omega) (hdxn (by omega)) h, hqv]
        rfl
      · omega
  · -- both subnormal
    rw [BitVec.lt_def, hux] at c4
    simp only [BitVec.toNat_ofNat] at c4
    have c5 : ¬ 0x7fffff#64 < y &&& 0x7fffffff#64 := by
      rw [BitVec.lt_def, huy]; simp; omega
    simp only [show ¬ (0x7fffff#64 < x &&& 0x7fffffff#64) by rw [BitVec.lt_def, hux]; simp; omega,
      c5, ite_false, BitVec.sub_self]
    generalize hq : fmodfReduce _ _ _ = q
    have hqv := fmodfReduce_toNat (x &&& 0x7fffffff#64) 0#64 (y &&& 0x7fffffff#64)
      (by omega) (by omega) (by omega)
    rw [hq, hux, huy] at hqv
    simp only [BitVec.toNat_ofNat, Nat.zero_mod, Nat.pow_zero, Nat.mul_one] at hqv
    have hqlt : q.toNat < 2 ^ 24 := by
      rw [hqv]; exact Nat.lt_of_lt_of_le (Nat.mod_lt _ (by omega)) (by omega)
    obtain ⟨v, hv1, hv2, hv3, hv4⟩ := fmodfTail_eq q 0#64 x hqlt (by decide)
    refine ok _ v hv2 hv1 ?_ hv4
    rw [hv3]
    rcases hdy (by omega) with ⟨_, h⟩ | ⟨_, _⟩
    · rw [fmodf_of_ge 0 (by omega) (hdxs (by omega) (by omega)) h, hqv, Nat.pow_zero, Nat.mul_one]
      rfl
    · omega

end Builtins.Float
