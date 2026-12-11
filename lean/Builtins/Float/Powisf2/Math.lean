import Builtins.Float.Powisf2.Bits
import Builtins.Float.Mulsf3.Math
import Builtins.Float.Divsf3.Math
import Builtins.Float.Divsf3.Round
import Builtins.Float.Addsf3.Round
import Builtins.Float.Addsf3.Math
import Builtins.Float.Extendsfdf2Math
import Builtins.Float.Sqrtf.Math
import Ieee754.Binary32.QNaN

/-!
# `__powisf2`, layer 2: the transcription is the model's `powi`

`powisf2Impl_agrees`: `powisf2Impl a b` is zero-extended and agrees with
`Binary32.powi (f32Arg a) b` up to a quiet NaN's payload (`RelQ`). The model
(`Ieee754/Binary32/Powi.lean`) runs compiler-rt's loop with the model's `mul` and `div`; the
transcription runs the same products in the same order with `__mulsf3`'s and `__divsf3`'s
transcriptions, which agree with `mul` and `div` (`mulsf3Impl_agrees`,
`Divsf3.divsf3Impl_eq`). The bit `k` the transcription's loops take with the mask `2^k` is
the low bit of the model's `n / 2^k`. The one difference is the first product `1 · a`, which
the bytecode skips (`r = a`): `1 · a = a` for every non-NaN `a` (`psf_mul_one`), and a NaN
for a NaN, which the bytecode quiets where it returns `a` itself (`powisfQuiet`). A NaN operand
makes every later product a NaN on both sides, so agreement up to NaN payloads (`Rel`) carries
through the chain.
-/

namespace Builtins.Float.Powisf2

open Ieee754 Ieee754.Binary32

/-- The register `x` holds `v` in its low half, up to a NaN's payload. -/
def Rel (v : Bits) (x : BitVec 64) : Prop := AgreesNaN v (f32Arg x)

/-- The register `x` is zero-extended and holds `v`, any quiet NaN for a NaN `v` (the spec's
post). -/
def RelQ (v : Bits) (x : BitVec 64) : Prop := x.toNat < 2 ^ 32 ∧ AgreesQNaN v (f32Arg x)

/-- `RelQ` on the positive path, `Rel` on the negative one (whose `1 / r` quiets). -/
def RelB (q : Bool) (v : Bits) (x : BitVec 64) : Prop := if q then RelQ v x else Rel v x

theorem psf_isNaN_iff (x : Bits) : isNaN x = true ↔ 0x7f800000 < x.toNat % 2 ^ 31 :=
  isNaNSf_iff_bits x

theorem psf_quiet_isNaN {r : Bits} (h : isQuietNaN r = true) : isNaN r = true := by
  rw [psf_isNaN_iff]; unfold isQuietNaN at h; simp at h; omega

theorem psf_relQ_rel {v : Bits} {x : BitVec 64} (h : RelQ v x) : Rel v x := by
  obtain ⟨-, h⟩ := h
  unfold Rel AgreesNaN; unfold AgreesQNaN at h
  by_cases hv : isNaN v = true
  · rw [ite_eq_left hv] at h ⊢; exact psf_quiet_isNaN h
  · rw [ite_eq_right hv] at h ⊢; exact h

theorem psf_relQ_relB (q : Bool) {v : Bits} {x : BitVec 64} (h : RelQ v x) : RelB q v x := by
  cases q
  · exact psf_relQ_rel h
  · exact h

theorem psf_decode_nan {a : Bits} (h : isNaN a = true) : decode a = .nan := by
  unfold isNaN at h; simpa using h

theorem psf_isNaN_nanBits : isNaN nanBits = true := by decide

theorem psf_isNaN_mul_left {a b : Bits} (h : isNaN a = true) : isNaN (mul a b) = true := by
  unfold mul; rw [psf_decode_nan h]; exact psf_isNaN_nanBits

theorem psf_isNaN_mul_right {a b : Bits} (h : isNaN b = true) : isNaN (mul a b) = true := by
  unfold mul; rw [psf_decode_nan h]
  cases decode a <;> exact psf_isNaN_nanBits

theorem psf_isNaN_div_right {a b : Bits} (h : isNaN b = true) : isNaN (div a b) = true := by
  unfold div; rw [psf_decode_nan h]
  cases decode a <;> exact psf_isNaN_nanBits

theorem psf_rel_nan {v : Bits} {x : BitVec 64} (h : Rel v x) (hv : isNaN v = true) :
    isNaN (f32Arg x) = true := by
  unfold Rel AgreesNaN at h; rwa [ite_eq_left hv] at h

theorem psf_rel_eq {v : Bits} {x : BitVec 64} (h : Rel v x) (hv : ¬ isNaN v = true) :
    f32Arg x = v := by
  unfold Rel AgreesNaN at h; rwa [ite_eq_right hv] at h

/-- Products of agreeing operands agree, the product zero-extended and quiet. -/
theorem psf_rel_mul {a b : Bits} {A B : BitVec 64} (ha : Rel a A) (hb : Rel b B) :
    RelQ (mul a b) (mulI A B) := by
  have hm := mulsf3Impl_agrees A B
  refine ⟨hm.1, ?_⟩
  have h2 := hm.2
  unfold AgreesQNaN at h2 ⊢
  by_cases hna : isNaN a = true
  · rw [ite_eq_left (psf_isNaN_mul_left (psf_rel_nan ha hna))] at h2
    rw [ite_eq_left (psf_isNaN_mul_left hna)]; exact h2
  by_cases hnb : isNaN b = true
  · rw [ite_eq_left (psf_isNaN_mul_right (psf_rel_nan hb hnb))] at h2
    rw [ite_eq_left (psf_isNaN_mul_right hnb)]; exact h2
  rw [psf_rel_eq ha hna, psf_rel_eq hb hnb] at h2
  exact h2

/-- `1 / r` of an agreeing `r`. -/
theorem psf_rel_div {r : Bits} {R : BitVec 64} (h : Rel r R) :
    RelQ (div oneBits r) (divI oneReg R) := by
  rw [show divI oneReg R = (div (f32Arg oneReg) (f32Arg R)).setWidth 64 from
    Divsf3.divsf3Impl_eq _ _, show f32Arg oneReg = oneBits from rfl]
  have hlt := (div oneBits (f32Arg R)).isLt
  have hq : f32Arg ((div oneBits (f32Arg R)).setWidth 64) = div oneBits (f32Arg R) := by
    apply BitVec.eq_of_toNat_eq; rw [toNat_f32Arg]; simp; omega
  refine ⟨by simp; omega, ?_⟩
  rw [hq]
  unfold AgreesQNaN
  by_cases hn : isNaN r = true
  · rw [ite_eq_left (psf_isNaN_div_right hn)]
    have : div oneBits (f32Arg R) = nanBits := by
      unfold div; rw [psf_decode_nan (psf_rel_nan h hn)]; cases decode oneBits <;> rfl
    rw [this]; decide
  · rw [psf_rel_eq h hn]
    have hnd : isNaN (div oneBits r) = false := by
      unfold div
      rw [show decode oneBits = .finite false (2 ^ 23) (-23) by decide]
      cases hdr : decode r with
      | nan => exact absurd (by unfold isNaN; rw [hdr]; rfl) hn
      | inf t => cases t <;> decide
      | zero t => cases t <;> decide
      | finite t m e =>
        simp only []
        unfold roundRat roundNearestEven
        exact Addsf3.addsf_roundExact_not_nan _ _ _
    rw [ite_eq_right (by simp [hnd])]

/-! ## `1 · a = a` -/

theorem psf_decode_one : decode oneBits = .finite false (2 ^ 23) (-23) := by decide

/-- The sign bit of `x` as a number. -/
theorem psf_signBit_sign (x : Bits) : signBit (sign x) + x.toNat % 2 ^ 31 = x.toNat := by
  have := x.isLt
  unfold signBit sign
  by_cases h : 2 ^ 31 ≤ x.toNat
  · simp only [h, decide_true, ite_true]; omega
  · simp only [h, decide_false, Bool.false_eq_true, ite_false]; omega

/-- `roundExact` of a finite pattern's own significand and exponent is the pattern. -/
theorem psf_roundExact_decode {a : Bits} {s : Bool} {m : Nat} {e : Int}
    (h : decode a = .finite s m e) : roundExact s m e = a := by
  have hsb := psf_signBit_sign a
  have hl := a.isLt
  rcases Nat.lt_or_ge (a.toNat % 2 ^ 31) 0x7f800000 with h1 | h1
  · rcases Nat.eq_zero_or_pos (a.toNat % 2 ^ 31) with h0 | h0
    · rw [decodeSf_zero a h0] at h; cases h
    rcases Nat.lt_or_ge (a.toNat % 2 ^ 31) (2 ^ 23) with h2 | h2
    · -- subnormal
      rw [decodeSf_sub a h0 h2] at h
      simp only [Binary64.Value.finite.injEq] at h
      obtain ⟨rfl, rfl, rfl⟩ := h
      have hM : a.toNat % 2 ^ 31 ≠ 0 := by omega
      have hL : Nat.log2 (a.toNat % 2 ^ 31) < 23 := (Nat.log2_lt hM).2 h2
      unfold roundExact
      rw [ite_eq_right hM]
      simp only
      have hq : quantum ((Nat.log2 (a.toNat % 2 ^ 31) : Int) + -149) = -149 := by
        unfold quantum; omega
      rw [hq, ite_eq_left (Int.le_refl _)]
      simp only [Int.sub_self, Int.toNat_zero, Nat.pow_zero, Nat.mul_one]
      rw [ite_eq_right (by omega)]
      unfold pack
      rw [ite_eq_left h2]
      apply BitVec.eq_of_toNat_eq
      rw [BitVec.toNat_ofNat]
      omega
    · -- normal
      rw [decodeSf_normal a h2 h1] at h
      simp only [Binary64.Value.finite.injEq] at h
      obtain ⟨rfl, rfl, rfl⟩ := h
      have hE1 : 1 ≤ a.toNat % 2 ^ 31 / 2 ^ 23 := (Nat.le_div_iff_mul_le (by decide)).2 (by omega)
      have hE2 : a.toNat % 2 ^ 31 / 2 ^ 23 ≤ 254 := by omega
      rw [Addsf3.addsf_roundExact_self (sign a) (by omega) (by omega) hE1 hE2]
      apply BitVec.eq_of_toNat_eq
      rw [BitVec.toNat_ofNat]
      omega
  · rcases Nat.eq_or_lt_of_le h1 with h1 | h1
    · rw [decodeSf_inf a h1.symm] at h; cases h
    · rw [decodeSf_nan a h1] at h; cases h

theorem psf_infBits_eq {a : Bits} (h : a.toNat % 2 ^ 31 = 0x7f800000) : infBits (sign a) = a := by
  have hsb := psf_signBit_sign a
  apply BitVec.eq_of_toNat_eq
  unfold infBits; rw [BitVec.toNat_ofNat]; omega

theorem psf_zeroBits_eq {a : Bits} (h : a.toNat % 2 ^ 31 = 0) : zeroBits (sign a) = a := by
  have hsb := psf_signBit_sign a
  have := a.isLt
  apply BitVec.eq_of_toNat_eq
  unfold zeroBits; rw [BitVec.toNat_ofNat]; omega

/-- **`1 · a = a`** for every non-NaN `a`, and a NaN for a NaN: the first product of the
loop, which the bytecode skips. -/
theorem psf_mul_one (a : Bits) : AgreesNaN (mul oneBits a) a := by
  have hl := a.isLt
  unfold AgreesNaN
  rcases Nat.lt_or_ge 0x7f800000 (a.toNat % 2 ^ 31) with h1 | h1
  · have hn : isNaN a = true := (psf_isNaN_iff a).2 h1
    rw [ite_eq_left (psf_isNaN_mul_right hn)]; exact hn
  have hn : ¬ isNaN a = true := by rw [psf_isNaN_iff]; omega
  have hm : mul oneBits a = a := by
    rcases Nat.eq_or_lt_of_le h1 with h2 | h2
    · unfold mul; rw [psf_decode_one, decodeSf_inf a h2]
      simp only [Bool.false_xor]; exact psf_infBits_eq h2
    rcases Nat.eq_zero_or_pos (a.toNat % 2 ^ 31) with h0 | h0
    · unfold mul; rw [psf_decode_one, decodeSf_zero a h0]
      simp only [Bool.false_xor]; exact psf_zeroBits_eq h0
    have hf : ∃ m e, decode a = .finite (sign a) m e := by
      rcases Nat.lt_or_ge (a.toNat % 2 ^ 31) (2 ^ 23) with h3 | h3
      · exact ⟨_, _, decodeSf_sub a h0 h3⟩
      · exact ⟨_, _, decodeSf_normal a h3 h2⟩
    obtain ⟨m, e, hd⟩ := hf
    unfold mul; rw [psf_decode_one, hd]
    simp only [Bool.false_xor]
    rw [show 2 ^ 23 * m = m * 2 ^ 23 from Nat.mul_comm _ _,
      show (-23 : Int) + e = e - ((23 : Nat) : Int) by omega, Divsf3.roundExact32_mul_pow]
    exact psf_roundExact_decode hd
  rw [hm, ite_eq_right hn]

theorem psf_agrees_trans {x y : Bits} {Z : BitVec 64} (h1 : AgreesNaN x y) (h2 : Rel y Z) :
    Rel x Z := by
  unfold Rel AgreesNaN at *
  by_cases hx : isNaN x = true
  · rw [ite_eq_left hx] at h1 ⊢; rw [ite_eq_left h1] at h2; exact h2
  · rw [ite_eq_right hx] at h1 ⊢; subst h1; rwa [ite_eq_right hx] at h2

theorem psf_toNat_zext (X : BitVec 64) : (X <<< 32 >>> 32).toNat = X.toNat % 2 ^ 32 := by
  rw [BitVec.toNat_ushiftRight, BitVec.toNat_shiftLeft, Nat.shiftLeft_eq, Nat.shiftRight_eq_div_pow]
  have := X.isLt
  omega

/-- The unmultiplied `a` returned by the positive path (`powisfQuiet`): zero-extended, quieted,
the model's `1 · a`. -/
theorem psf_quiet {a : Bits} {A : BitVec 64} (h : Rel a A) :
    RelQ (mul oneBits a) (powisfQuiet A) := by
  have hm1 := psf_mul_one a
  have hA : (A &&& 0x7fffffff#64).toNat = A.toNat % 2 ^ 31 := by
    rw [BitVec.toNat_and, show (0x7fffffff#64).toNat = 2 ^ 31 - 1 from rfl,
      Nat.and_two_pow_sub_one_eq_mod]
  have hfA : (f32Arg A).toNat % 2 ^ 31 = A.toNat % 2 ^ 31 := by
    rw [toNat_f32Arg]; omega
  unfold powisfQuiet
  by_cases hc : 0x7f800000#64 < A &&& 0x7fffffff#64
  · rw [ite_eq_left hc]
    have hc' : 0x7f800000 < A.toNat % 2 ^ 31 := by rw [BitVec.lt_def, hA] at hc; exact hc
    have hnA : isNaN (f32Arg A) = true := by rw [psf_isNaN_iff, hfA]; exact hc'
    have hna : isNaN a = true := by
      by_cases hn : isNaN a = true
      · exact hn
      · rw [psf_rel_eq h hn] at hnA; exact absurd hnA hn
    refine ⟨by rw [psf_toNat_zext]; omega, ?_⟩
    unfold AgreesQNaN isQuietNaN
    rw [ite_eq_left (psf_isNaN_mul_right hna)]
    have hv : (f32Arg ((A ||| 0x400000#64) <<< 32 >>> 32)).toNat % 2 ^ 31 =
        (A.toNat ||| 0x400000) % 2 ^ 31 := by
      rw [toNat_f32Arg, psf_toNat_zext, BitVec.toNat_or]
      simp only [BitVec.toNat_ofNat, Nat.reducePow, Nat.reduceMod]
      omega
    simp only [decide_eq_true_eq]
    rw [hv]
    exact sqrtf_quiet_or _ hc'
  · rw [ite_eq_right hc]
    have hc' : ¬ 0x7f800000 < A.toNat % 2 ^ 31 := by rw [BitVec.lt_def, hA] at hc; exact hc
    have hna : ¬ isNaN a = true := by
      intro hn
      have := psf_rel_nan h hn
      rw [psf_isNaN_iff, hfA] at this; exact hc' this
    have hfz : f32Arg (A <<< 32 >>> 32) = f32Arg A := by
      apply BitVec.eq_of_toNat_eq; rw [toNat_f32Arg, toNat_f32Arg, psf_toNat_zext]; omega
    refine ⟨by rw [psf_toNat_zext]; omega, ?_⟩
    have hm : ¬ isNaN (mul oneBits a) = true := by
      intro hn; unfold AgreesNaN at hm1; rw [ite_eq_left hn] at hm1; exact hna hm1
    unfold AgreesNaN at hm1
    rw [ite_eq_right hm] at hm1
    unfold AgreesQNaN
    rw [ite_eq_right hm, hfz, psf_rel_eq h hna]
    exact hm1

/-! ## The loops

The transcription's loops on `n` with the mask `2^k` are the model's loop on `n / 2^k`: the
mask's bit is `n / 2^k % 2`, and the mask passes `n` exactly when `n / 2^k / 2 = 0`. -/

theorem psf_div_succ (N k : Nat) : N / 2 ^ k / 2 = N / 2 ^ (k + 1) := by
  rw [Nat.div_div_eq_div_mul, Nat.pow_succ]

theorem psf_lt_succ_iff (N k : Nat) : N < 2 ^ (k + 1) ↔ N / 2 ^ k / 2 = 0 := by
  rw [psf_div_succ, Nat.div_eq_zero_iff_lt (Nat.two_pow_pos _)]

/-- The main loop from the bit `k`: `powisfLoop A R N k` is the model's loop from the power
`a · a` and the accumulator `r` on `N / 2^k`, `32 - k` rounds of fuel. -/
theorem psf_loop_agrees (F : Nat) : ∀ (k : Nat) (A R N : BitVec 64) (a r : Bits),
    F + k = 32 → 2 ^ k ≤ N.toNat → N.toNat < 2 ^ 32 → Rel a A → Rel r R →
      RelQ (powiLoop F (mul a a) r (N.toNat / 2 ^ k)) (powisfLoop A R N k) := by
  induction F with
  | zero =>
    intro k A R N a r hF hk hN _ _
    have : 2 ^ 32 ≤ 2 ^ k := Nat.pow_le_pow_right (by decide) (by omega)
    omega
  | succ F ih =>
    intro k A R N a r hF hk hN ha hr
    have hk32 : k < 32 := powisf_k_lt hk hN
    rw [powisfLoop_step (by omega)]
    have hq1 : 1 ≤ N.toNat / 2 ^ k := (Nat.le_div_iff_mul_le (Nat.two_pow_pos _)).2 (by omega)
    show RelQ (let r' := if N.toNat / 2 ^ k % 2 = 1 then mul r (mul a a) else r
      if N.toNat / 2 ^ k / 2 = 0 then r' else powiLoop F (mul (mul a a) (mul a a)) r'
        (N.toNat / 2 ^ k / 2)) _
    dsimp only
    have haa := psf_relQ_rel (psf_rel_mul ha ha)
    by_cases hb : N &&& powisfMask k = 0#64
    · have hb' := (powisf_and_mask_iff N (by omega)).mp hb
      rw [ite_eq_left hb, ite_eq_right (by omega), ite_eq_right (by omega), psf_div_succ]
      exact ih (k + 1) _ R N _ r (by omega) (powisf_le_succ hk hb') hN haa hr
    · have hb' : N.toNat / 2 ^ k % 2 = 1 := by
        have := mt (powisf_and_mask_iff N (k := k) (by omega)).mpr hb; omega
      rw [ite_eq_right hb, ite_eq_left hb']
      by_cases hl : N < powisfMask (k + 1)
      · have hl' := (psf_lt_succ_iff N.toNat k).mp ((powisf_lt_mask_iff N (by omega)).mp hl)
        rw [ite_eq_left hl, ite_eq_left hl']
        exact psf_rel_mul hr haa
      · have hl' : ¬ N.toNat / 2 ^ k / 2 = 0 := fun h =>
          hl ((powisf_lt_mask_iff N (by omega)).mpr ((psf_lt_succ_iff N.toNat k).mpr h))
        rw [ite_eq_right hl, ite_eq_right hl', psf_div_succ]
        have hk1 : 2 ^ (k + 1) ≤ N.toNat := by
          have := mt (powisf_lt_mask_iff N (k := k + 1) (by omega)).mpr hl; omega
        exact ih (k + 1) _ _ N _ _ (by omega) hk1 hN haa (psf_relQ_rel (psf_rel_mul hr haa))

/-- The lowest set bit (bit `k - 1`, its power `a`): `powisfRest q A N k` is the model's
`r = 1 · a` and the rest of its loop. -/
theorem psf_rest_agrees (q : Bool) (k : Nat) (A N : BitVec 64) (a : Bits) (hk : k ≤ 32)
    (hN : N.toNat < 2 ^ 32) (ha : Rel a A) :
    RelB q (if N.toNat / 2 ^ k = 0 then mul oneBits a
      else powiLoop (32 - k) (mul a a) (mul oneBits a) (N.toNat / 2 ^ k)) (powisfRest q A N k) := by
  unfold powisfRest
  by_cases hl : N < powisfMask k
  · have hl' : N.toNat / 2 ^ k = 0 :=
      (Nat.div_eq_zero_iff_lt (Nat.two_pow_pos _)).2 ((powisf_lt_mask_iff N (by omega)).mp hl)
    rw [ite_eq_left hl, ite_eq_left hl']
    cases q
    · exact psf_agrees_trans (psf_mul_one a) ha
    · exact psf_quiet ha
  · have hl' : ¬ N.toNat / 2 ^ k = 0 := by
      have := mt (powisf_lt_mask_iff N (k := k) (by omega)).mpr hl
      rw [Nat.div_eq_zero_iff_lt (Nat.two_pow_pos _)]; omega
    rw [ite_eq_right hl, ite_eq_right hl']
    have hk2 : 2 ^ k ≤ N.toNat := by
      have := mt (powisf_lt_mask_iff N (k := k) (by omega)).mpr hl; omega
    exact psf_relQ_relB q (psf_loop_agrees (32 - k) k A A N a (mul oneBits a) (by
      have := powisf_k_lt hk2 hN; omega) hk2 hN ha (psf_agrees_trans (psf_mul_one a) ha))

/-- The trailing-zero loop from the bit `k` (the bits below clear): the model's loop from
the power `a · a` and `r = 1` on `N / 2^k`. -/
theorem psf_trail_agrees (q : Bool) (F : Nat) : ∀ (k : Nat) (A N : BitVec 64) (a : Bits),
    F + k = 32 → N ≠ 0#64 → N.toNat % 2 ^ k = 0 → N.toNat < 2 ^ 32 → Rel a A →
      RelB q (powiLoop F (mul a a) oneBits (N.toNat / 2 ^ k)) (powisfTrail q A N k) := by
  induction F with
  | zero =>
    intro k A N a hF hN0 hmod hN _
    have hN0' : N.toNat ≠ 0 := fun h => hN0 (BitVec.eq_of_toNat_eq (by simpa using h))
    have := powisf_le_of_mod hN0' hmod
    have : 2 ^ 32 ≤ 2 ^ k := Nat.pow_le_pow_right (by decide) (by omega)
    omega
  | succ F ih =>
    intro k A N a hF hN0 hmod hN ha
    have hN0' : N.toNat ≠ 0 := fun h => hN0 (BitVec.eq_of_toNat_eq (by simpa using h))
    have hk := powisf_le_of_mod hN0' hmod
    have hk32 : k < 32 := powisf_k_lt hk hN
    rw [powisfTrail_step (by omega)]
    show RelB q (let r' := if N.toNat / 2 ^ k % 2 = 1 then mul oneBits (mul a a) else oneBits
      if N.toNat / 2 ^ k / 2 = 0 then r' else powiLoop F (mul (mul a a) (mul a a)) r'
        (N.toNat / 2 ^ k / 2)) _
    dsimp only
    have haa := psf_relQ_rel (psf_rel_mul ha ha)
    by_cases hb : N &&& powisfMask k = 0#64
    · have hb' := (powisf_and_mask_iff N (by omega)).mp hb
      have hq1 : 1 ≤ N.toNat / 2 ^ k := (Nat.le_div_iff_mul_le (Nat.two_pow_pos _)).2 (by omega)
      rw [ite_eq_left hb, ite_eq_right (by omega), ite_eq_right (by omega), psf_div_succ]
      exact ih (k + 1) _ N _ (by omega) hN0 (powisf_mod_succ hmod hb') hN haa
    · have hb' : N.toNat / 2 ^ k % 2 = 1 := by
        have := mt (powisf_and_mask_iff N (k := k) (by omega)).mpr hb; omega
      rw [ite_eq_right hb, ite_eq_left hb', psf_div_succ,
        show F = 32 - (k + 1) by omega]
      exact psf_rest_agrees q (k + 1) _ N _ (by omega) hN haa

/-- From the base: the model's loop on `N ≠ 0` from `r = 1`. -/
theorem psf_start_agrees (q : Bool) (A N : BitVec 64) (hN0 : N ≠ 0#64) (hN : N.toNat < 2 ^ 32) :
    RelB q (powiLoop 32 (f32Arg A) oneBits N.toNat) (powisfStart q A N) := by
  have ha : Rel (f32Arg A) A := by unfold Rel AgreesNaN; split <;> simp_all
  have hN0' : N.toNat ≠ 0 := fun h => hN0 (BitVec.eq_of_toNat_eq (by simpa using h))
  unfold powisfStart
  show RelB q (let r' := if N.toNat % 2 = 1 then mul oneBits (f32Arg A) else oneBits
    if N.toNat / 2 = 0 then r' else powiLoop 31 (mul (f32Arg A) (f32Arg A)) r' (N.toNat / 2)) _
  dsimp only
  by_cases hb : N &&& 1#64 = 0#64
  · have hb' := (powisf2_and_one_iff N).mp hb
    rw [ite_eq_left hb, ite_eq_right (by omega), ite_eq_right (by omega)]
    have := psf_trail_agrees q 31 1 A N (f32Arg A) rfl hN0 (by simpa using hb') hN ha
    simpa using this
  · have hb' : N.toNat % 2 = 1 := by have := mt (powisf2_and_one_iff N).mpr hb; omega
    rw [ite_eq_right hb, ite_eq_left hb']
    have := psf_rest_agrees q 1 A N (f32Arg A) (by omega) hN ha
    simpa using this

/-- **`__powisf2`'s transcription is compiler-rt's `powi` on the model**, zero-extended, any
quiet NaN for a NaN. -/
theorem powisf2Impl_agrees (a : BitVec 64) (b : BitVec 32) :
    RelQ (powi (f32Arg a) b) (powisf2Impl a b) := by
  have hn : b.toInt.natAbs ≤ 2 ^ 31 := by
    have := BitVec.toInt_lt (x := b); have := BitVec.le_toInt (x := b)
    simp at *; omega
  have hN : (BitVec.ofNat 64 b.toInt.natAbs).toNat = b.toInt.natAbs := by
    rw [BitVec.toNat_ofNat]; exact Nat.mod_eq_of_lt (by omega)
  have hN32 : (BitVec.ofNat 64 b.toInt.natAbs).toNat < 2 ^ 32 := by rw [hN]; omega
  unfold powi powisf2Impl
  dsimp only
  by_cases hs : b.toInt < 0
  · rw [ite_eq_left hs, ite_eq_left hs]
    have hne : BitVec.ofNat 64 b.toInt.natAbs ≠ 0#64 := by
      intro h; have := congrArg BitVec.toNat h; rw [hN] at this; simp at this; omega
    have := psf_start_agrees false a _ hne hN32
    rw [hN] at this
    exact psf_rel_div this
  · rw [ite_eq_right hs, ite_eq_right hs]
    by_cases h0 : BitVec.ofNat 64 b.toInt.natAbs = 0#64
    · rw [ite_eq_left h0]
      have : b.toInt.natAbs = 0 := by rw [← hN, h0]; rfl
      rw [this, show powiLoop 32 (f32Arg a) oneBits 0 = oneBits from rfl]
      exact ⟨by decide, by decide⟩
    · rw [ite_eq_right h0]
      have := psf_start_agrees true a _ h0 hN32
      rwa [hN] at this

end Builtins.Float.Powisf2
