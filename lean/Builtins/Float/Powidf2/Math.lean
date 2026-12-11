import Builtins.Float.Powidf2.Bits
import Builtins.Float.Muldf3.Math
import Builtins.Float.Divdf3.Math
import Builtins.Float.RoundIntMath

/-!
# `__powidf2`, layer 2: the transcription is the model's `powi`

`powidf2Impl_agrees`: `AgreesNaN (powi a b) (powidf2Impl a b)` for every base and exponent.
The model (`Ieee754/Binary64/Powi.lean`) runs compiler-rt's loop with the model's `mul` and
`div`; the transcription runs the same products in the same order with `__muldf3`'s and
`__divdf3`'s transcriptions, which agree with `mul` and `div` up to NaN payloads
(`Muldf3.muldf3Impl_agrees`, `Divdf3.divdf3Impl_agrees`). The bit `k` the transcription's
loops take with the mask `2^k` is the low bit of the model's `n / 2^k`. The one difference is the first
product `1 · a`, which the bytecode skips (`r = a`): `1 · a = a` for every non-NaN `a`
(`powidf2_mul_one`), and a NaN for a NaN. A NaN operand makes every later product a NaN on
both sides, so agreement up to NaN payloads carries through the chain
(`powidf2_agrees_mul`).
-/

namespace Builtins.Float.Powidf2

open Ieee754.Binary64

/-! ## NaN propagation -/

theorem powidf2_decode_nan {a : Bits} (h : isNaN a = true) : decode a = .nan := by
  unfold isNaN at h; simpa using h

theorem powidf2_isNaN_mul_left {a b : Bits} (h : isNaN a = true) : isNaN (mul a b) = true := by
  unfold mul; rw [powidf2_decode_nan h]; exact Muldf3.isNaN_nanBits

theorem powidf2_isNaN_mul_right {a b : Bits} (h : isNaN b = true) : isNaN (mul a b) = true := by
  unfold mul; rw [powidf2_decode_nan h]
  cases decode a <;> exact Muldf3.isNaN_nanBits

theorem powidf2_isNaN_div_right {a b : Bits} (h : isNaN b = true) : isNaN (div a b) = true := by
  unfold div; rw [powidf2_decode_nan h]
  cases decode a <;> exact Muldf3.isNaN_nanBits

/-- `r` agrees with a non-NaN `e`: they are equal. -/
theorem powidf2_agrees_eq {e r : Bits} (h : AgreesNaN e r) (he : ¬ isNaN e = true) : r = e := by
  unfold AgreesNaN at h; rwa [ite_eq_right he] at h

theorem powidf2_agrees_nan {e r : Bits} (h : AgreesNaN e r) (he : isNaN e = true) :
    isNaN r = true := by
  unfold AgreesNaN at h; rwa [ite_eq_left he] at h

theorem powidf2_agrees_trans {x y z : Bits} (h1 : AgreesNaN x y) (h2 : AgreesNaN y z) :
    AgreesNaN x z := by
  by_cases hx : isNaN x = true
  · exact Muldf3.agreesNaN_of_isNaN hx (powidf2_agrees_nan h2 (powidf2_agrees_nan h1 hx))
  · have hy := powidf2_agrees_eq h1 hx
    subst hy
    rwa [powidf2_agrees_eq h2 hx]

theorem powidf2_agrees_refl (x : Bits) : AgreesNaN x x := by
  unfold AgreesNaN; split <;> simp_all

/-- Products of agreeing operands agree. -/
theorem powidf2_agrees_mul {a a' b b' : Bits} (ha : AgreesNaN a a') (hb : AgreesNaN b b') :
    AgreesNaN (mul a b) (mulI a' b') := by
  by_cases hna : isNaN a = true
  · have ha' := powidf2_agrees_nan ha hna
    exact Muldf3.agreesNaN_of_isNaN (powidf2_isNaN_mul_left hna)
      (powidf2_agrees_nan (Muldf3.muldf3Impl_agrees a' b') (powidf2_isNaN_mul_left ha'))
  · by_cases hnb : isNaN b = true
    · have hb' := powidf2_agrees_nan hb hnb
      exact Muldf3.agreesNaN_of_isNaN (powidf2_isNaN_mul_right hnb)
        (powidf2_agrees_nan (Muldf3.muldf3Impl_agrees a' b') (powidf2_isNaN_mul_right hb'))
    · rw [powidf2_agrees_eq ha hna, powidf2_agrees_eq hb hnb]
      exact Muldf3.muldf3Impl_agrees a b

/-- `1 / r` of agreeing operands agree. -/
theorem powidf2_agrees_div {r r' : Bits} (h : AgreesNaN r r') :
    AgreesNaN (div oneBits r) (Divdf3.divdf3Impl oneBits r') := by
  by_cases hn : isNaN r = true
  · have h' := powidf2_agrees_nan h hn
    exact Muldf3.agreesNaN_of_isNaN (powidf2_isNaN_div_right hn)
      (powidf2_agrees_nan (Divdf3.divdf3Impl_agrees oneBits r') (powidf2_isNaN_div_right h'))
  · rw [powidf2_agrees_eq h hn]
    exact Divdf3.divdf3Impl_agrees oneBits r

/-! ## `1 · a = a` -/

theorem powidf2_decode_one : decode oneBits = .finite false (2 ^ 52) (-52) := by decide

/-- `roundExact` of a finite pattern's own significand and exponent is the pattern. -/
theorem powidf2_roundExact_decode {a : Bits} {s : Bool} {m : Nat} {e : Int}
    (h : decode a = .finite s m e) : roundExact s m e = a := by
  have hsplit := toNat_split a
  have hsb := signBit_sign a
  have hl := a.isLt
  unfold decode biasedExp fraction at h
  simp only at h
  by_cases hE : a.toNat / 2 ^ 52 % 2 ^ 11 = 2047
  · rw [ite_eq_left hE] at h; split at h <;> simp at h
  rw [ite_eq_right hE] at h
  by_cases hE0 : a.toNat / 2 ^ 52 % 2 ^ 11 = 0
  · -- subnormal
    rw [ite_eq_left hE0] at h
    split at h
    · simp at h
    rename_i hf
    simp only [Value.finite.injEq] at h
    obtain ⟨rfl, rfl, rfl⟩ := h
    have hf1 : a.toNat % 2 ^ 52 < 2 ^ 52 := Nat.mod_lt _ (by decide)
    have hL : Nat.log2 (a.toNat % 2 ^ 52) < 52 := (Nat.log2_lt hf).2 hf1
    unfold roundExact
    rw [ite_eq_right hf]
    simp only
    have hq : quantum ((Nat.log2 (a.toNat % 2 ^ 52) : Int) + -1074) = -1074 := by
      unfold quantum; omega
    rw [hq, ite_eq_left (Int.le_refl _)]
    simp only [Int.sub_self, Int.toNat_zero, Nat.pow_zero, Nat.mul_one]
    rw [ite_eq_right (by omega)]
    unfold pack
    rw [ite_eq_left hf1]
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_ofNat, hsb]
    omega
  · -- normal
    rw [ite_eq_right hE0] at h
    simp only [Value.finite.injEq] at h
    obtain ⟨rfl, rfl, rfl⟩ := h
    have hf1 : a.toNat % 2 ^ 52 < 2 ^ 52 := Nat.mod_lt _ (by decide)
    rw [roundExact_normal (sign a) (N := 2 ^ 52 + a.toNat % 2 ^ 52) (P := 52)
      (((a.toNat / 2 ^ 52 % 2 ^ 11 : Nat) : Int) - 1075) (Nat.le_refl _) (by omega) (by omega)
      (by omega), Nat.sub_self, shiftRightRNE_zero]
    have hB : (((a.toNat / 2 ^ 52 % 2 ^ 11 : Nat) : Int) - 1075 + ((52 : Nat) : Int) + 1022).toNat =
        a.toNat / 2 ^ 52 % 2 ^ 11 - 1 := by omega
    rw [hB, ite_eq_right (by omega)]
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_ofNat, hsb]
    omega

/-- **`1 · a = a`** for every non-NaN `a`, and a NaN for a NaN: the first product of the
loop, which the bytecode skips. -/
theorem powidf2_mul_one (a : Bits) : AgreesNaN (mul oneBits a) a := by
  rcases Muldf3.decode_cases a with ⟨hda, ha⟩ | ⟨hda, ha⟩ | ⟨hda, ha⟩ | ⟨m, e, hda, ha0, ha1⟩
  · exact Muldf3.agreesNaN_of_isNaN (powidf2_isNaN_mul_right (by unfold isNaN; rw [hda]; rfl))
      (by unfold isNaN; rw [hda]; rfl)
  · have hm : mul oneBits a = infBits (sign a) := by
      unfold mul; rw [powidf2_decode_one, hda]; simp
    have : infBits (sign a) = a := infBits_eq a (by omega) (by omega)
    rw [hm, this]; exact powidf2_agrees_refl a
  · have hm : mul oneBits a = zeroBits (sign a) := by
      unfold mul; rw [powidf2_decode_one, hda]; simp
    have : zeroBits (sign a) = a := by
      apply BitVec.eq_of_toNat_eq
      unfold zeroBits
      rw [BitVec.toNat_ofNat, signBit_sign]
      have := a.isLt
      omega
    rw [hm, this]; exact powidf2_agrees_refl a
  · have hm : mul oneBits a = roundExact (sign a) (m * 2 ^ 52) (e - 52) := by
      unfold mul; rw [powidf2_decode_one, hda]
      simp only [Bool.false_xor]
      congr 1
      · exact Nat.mul_comm _ _
      · omega
    rw [hm, show ((52 : Int)) = ((52 : Nat) : Int) from rfl, roundExact_mul_pow,
      powidf2_roundExact_decode hda]
    exact powidf2_agrees_refl a

/-! ## The loops

The transcription's loops on `n` with the mask `2^k` are the model's loop on `n / 2^k`: the
mask's bit is `n / 2^k % 2`, and the mask passes `n` exactly when `n / 2^k / 2 = 0`. -/

theorem powidf2_div_succ (N k : Nat) : N / 2 ^ k / 2 = N / 2 ^ (k + 1) := by
  rw [Nat.div_div_eq_div_mul, Nat.pow_succ]

theorem powidf2_lt_succ_iff (N k : Nat) : N < 2 ^ (k + 1) ↔ N / 2 ^ k / 2 = 0 := by
  rw [powidf2_div_succ, Nat.div_eq_zero_iff_lt (Nat.two_pow_pos _)]

/-- The main loop from the bit `k`: `powidf2Loop A R N k` is the model's loop from the power
`a · a` and the accumulator `r` on `N / 2^k`, `32 - k` rounds of fuel. -/
theorem powidf2_loop_agrees (F : Nat) : ∀ (k : Nat) (A R N : BitVec 64) (a r : Bits),
    F + k = 32 → 2 ^ k ≤ N.toNat → N.toNat < 2 ^ 32 → AgreesNaN a A → AgreesNaN r R →
      AgreesNaN (powiLoop F (mul a a) r (N.toNat / 2 ^ k)) (powidf2Loop A R N k) := by
  induction F with
  | zero =>
    intro k A R N a r hF hk hN _ _
    have : 2 ^ 32 ≤ 2 ^ k := Nat.pow_le_pow_right (by decide) (by omega)
    omega
  | succ F ih =>
    intro k A R N a r hF hk hN ha hr
    have hk32 : k < 32 := powidf2_k_lt hk hN
    rw [powidf2Loop_step (by omega)]
    have hq1 : 1 ≤ N.toNat / 2 ^ k := (Nat.le_div_iff_mul_le (Nat.two_pow_pos _)).2 (by omega)
    show AgreesNaN (let r' := if N.toNat / 2 ^ k % 2 = 1 then mul r (mul a a) else r
      if N.toNat / 2 ^ k / 2 = 0 then r' else powiLoop F (mul (mul a a) (mul a a)) r'
        (N.toNat / 2 ^ k / 2)) _
    dsimp only
    have haa := powidf2_agrees_mul ha ha
    by_cases hb : N &&& powidf2Mask k = 0#64
    · have hb' := (powidf2_and_mask_iff N (by omega)).mp hb
      rw [ite_eq_left hb, ite_eq_right (by omega), ite_eq_right (by omega), powidf2_div_succ]
      exact ih (k + 1) _ R N _ r (by omega) (powidf2_le_succ hk hb') hN haa hr
    · have hb' : N.toNat / 2 ^ k % 2 = 1 := by
        have := mt (powidf2_and_mask_iff N (k := k) (by omega)).mpr hb; omega
      rw [ite_eq_right hb, ite_eq_left hb']
      by_cases hl : N < powidf2Mask (k + 1)
      · have hl' := (powidf2_lt_succ_iff N.toNat k).mp ((powidf2_lt_mask_iff N (by omega)).mp hl)
        rw [ite_eq_left hl, ite_eq_left hl']
        exact powidf2_agrees_mul hr haa
      · have hl' : ¬ N.toNat / 2 ^ k / 2 = 0 := fun h =>
          hl ((powidf2_lt_mask_iff N (by omega)).mpr ((powidf2_lt_succ_iff N.toNat k).mpr h))
        rw [ite_eq_right hl, ite_eq_right hl', powidf2_div_succ]
        have hk1 : 2 ^ (k + 1) ≤ N.toNat := by
          have := mt (powidf2_lt_mask_iff N (k := k + 1) (by omega)).mpr hl; omega
        exact ih (k + 1) _ _ N _ _ (by omega) hk1 hN haa (powidf2_agrees_mul hr haa)

/-- The lowest set bit (bit `k - 1`, its power `a`): `powidf2Rest A N k` is the model's
`r = 1 · a` and the rest of its loop. -/
theorem powidf2_rest_agrees (k : Nat) (A N : BitVec 64) (a : Bits) (hk : k ≤ 32)
    (hN : N.toNat < 2 ^ 32) (ha : AgreesNaN a A) :
    AgreesNaN (if N.toNat / 2 ^ k = 0 then mul oneBits a
      else powiLoop (32 - k) (mul a a) (mul oneBits a) (N.toNat / 2 ^ k)) (powidf2Rest A N k) := by
  unfold powidf2Rest
  by_cases hl : N < powidf2Mask k
  · have hl' : N.toNat / 2 ^ k = 0 :=
      (Nat.div_eq_zero_iff_lt (Nat.two_pow_pos _)).2 ((powidf2_lt_mask_iff N (by omega)).mp hl)
    rw [ite_eq_left hl, ite_eq_left hl']
    exact powidf2_agrees_trans (powidf2_mul_one a) ha
  · have hl' : ¬ N.toNat / 2 ^ k = 0 := by
      have := mt (powidf2_lt_mask_iff N (k := k) (by omega)).mpr hl
      rw [Nat.div_eq_zero_iff_lt (Nat.two_pow_pos _)]; omega
    rw [ite_eq_right hl, ite_eq_right hl']
    have hk2 : 2 ^ k ≤ N.toNat := by
      have := mt (powidf2_lt_mask_iff N (k := k) (by omega)).mpr hl; omega
    exact powidf2_loop_agrees (32 - k) k A A N a (mul oneBits a) (by
      have := powidf2_k_lt hk2 hN; omega) hk2 hN ha (powidf2_agrees_trans (powidf2_mul_one a) ha)

/-- The trailing-zero loop from the bit `k` (the bits below clear): the model's loop from
the power `a · a` and `r = 1` on `N / 2^k`. -/
theorem powidf2_trail_agrees (F : Nat) : ∀ (k : Nat) (A N : BitVec 64) (a : Bits),
    F + k = 32 → N ≠ 0#64 → N.toNat % 2 ^ k = 0 → N.toNat < 2 ^ 32 → AgreesNaN a A →
      AgreesNaN (powiLoop F (mul a a) oneBits (N.toNat / 2 ^ k)) (powidf2Trail A N k) := by
  induction F with
  | zero =>
    intro k A N a hF hN0 hmod hN _
    have hN0' : N.toNat ≠ 0 := fun h => hN0 (BitVec.eq_of_toNat_eq (by simpa using h))
    have := powidf2_le_of_mod hN0' hmod
    have : 2 ^ 32 ≤ 2 ^ k := Nat.pow_le_pow_right (by decide) (by omega)
    omega
  | succ F ih =>
    intro k A N a hF hN0 hmod hN ha
    have hN0' : N.toNat ≠ 0 := fun h => hN0 (BitVec.eq_of_toNat_eq (by simpa using h))
    have hk := powidf2_le_of_mod hN0' hmod
    have hk32 : k < 32 := powidf2_k_lt hk hN
    rw [powidf2Trail_step (by omega)]
    show AgreesNaN (let r' := if N.toNat / 2 ^ k % 2 = 1 then mul oneBits (mul a a) else oneBits
      if N.toNat / 2 ^ k / 2 = 0 then r' else powiLoop F (mul (mul a a) (mul a a)) r'
        (N.toNat / 2 ^ k / 2)) _
    dsimp only
    have haa := powidf2_agrees_mul ha ha
    by_cases hb : N &&& powidf2Mask k = 0#64
    · have hb' := (powidf2_and_mask_iff N (by omega)).mp hb
      have hq1 : 1 ≤ N.toNat / 2 ^ k := (Nat.le_div_iff_mul_le (Nat.two_pow_pos _)).2 (by omega)
      rw [ite_eq_left hb, ite_eq_right (by omega), ite_eq_right (by omega), powidf2_div_succ]
      exact ih (k + 1) _ N _ (by omega) hN0 (powidf2_mod_succ hmod hb') hN haa
    · have hb' : N.toNat / 2 ^ k % 2 = 1 := by
        have := mt (powidf2_and_mask_iff N (k := k) (by omega)).mpr hb; omega
      rw [ite_eq_right hb, ite_eq_left hb', powidf2_div_succ,
        show F = 32 - (k + 1) by omega]
      exact powidf2_rest_agrees (k + 1) _ N _ (by omega) hN haa

/-- From the base: the model's loop on `N ≠ 0` from `r = 1`. -/
theorem powidf2_start_agrees (A N : BitVec 64) (hN0 : N ≠ 0#64) (hN : N.toNat < 2 ^ 32) :
    AgreesNaN (powiLoop 32 A oneBits N.toNat) (powidf2Start A N) := by
  have ha : AgreesNaN A A := powidf2_agrees_refl A
  have hN0' : N.toNat ≠ 0 := fun h => hN0 (BitVec.eq_of_toNat_eq (by simpa using h))
  unfold powidf2Start
  show AgreesNaN (let r' := if N.toNat % 2 = 1 then mul oneBits A else oneBits
    if N.toNat / 2 = 0 then r' else powiLoop 31 (mul A A) r' (N.toNat / 2)) _
  dsimp only
  by_cases hb : N &&& 1#64 = 0#64
  · have hb' := (powidf2_and_one_iff N).mp hb
    rw [ite_eq_left hb, ite_eq_right (by omega), ite_eq_right (by omega)]
    have := powidf2_trail_agrees 31 1 A N A rfl hN0 (by simpa using hb') hN ha
    simpa using this
  · have hb' : N.toNat % 2 = 1 := by have := mt (powidf2_and_one_iff N).mpr hb; omega
    rw [ite_eq_right hb, ite_eq_left hb']
    have := powidf2_rest_agrees 1 A N A (by omega) hN ha
    simpa using this

/-- **`__powidf2`'s transcription is compiler-rt's `powi` on the model.** -/
theorem powidf2Impl_agrees (a : BitVec 64) (b : BitVec 32) :
    AgreesNaN (powi a b) (powidf2Impl a b) := by
  have hn : b.toInt.natAbs ≤ 2 ^ 31 := by
    have := BitVec.toInt_lt (x := b); have := BitVec.le_toInt (x := b)
    simp at *; omega
  have hN : (BitVec.ofNat 64 b.toInt.natAbs).toNat = b.toInt.natAbs := by
    rw [BitVec.toNat_ofNat]; exact Nat.mod_eq_of_lt (by omega)
  have hN32 : (BitVec.ofNat 64 b.toInt.natAbs).toNat < 2 ^ 32 := by rw [hN]; omega
  unfold powi powidf2Impl
  dsimp only
  by_cases hs : b.toInt < 0
  · rw [ite_eq_left hs, ite_eq_left hs]
    have hne : BitVec.ofNat 64 b.toInt.natAbs ≠ 0#64 := by
      intro h; have := congrArg BitVec.toNat h; rw [hN] at this; simp at this; omega
    apply powidf2_agrees_div
    have := powidf2_start_agrees a _ hne hN32
    rwa [hN] at this
  · rw [ite_eq_right hs, ite_eq_right hs]
    by_cases h0 : BitVec.ofNat 64 b.toInt.natAbs = 0#64
    · rw [ite_eq_left h0]
      have : b.toInt.natAbs = 0 := by rw [← hN, h0]; rfl
      rw [this]
      exact powidf2_agrees_refl _
    · rw [ite_eq_right h0]
      have := powidf2_start_agrees a _ h0 hN32
      rwa [hN] at this

end Builtins.Float.Powidf2
