import Builtins.Float.Cbrtf.Tail
import Builtins.Float.Cbrtf.Model
import Builtins.Float.Cbrtf.Norm
import Builtins.Float.Extendsfdf2Math
import Builtins.Float.CmpSf
import Builtins.Float.CmpSfSpec

/-!
# `cbrtf`: the transcription agrees with the model (proved)

`cbrtfImpl_agrees`: for every argument register `x`, `cbrtfImpl x` is below `2^32` and its
low half agrees with `Binary32.cbrt` of `x`'s low half (any quiet NaN where it is NaN).

* A finite nonzero operand (`cbrtf_finite`, shared): if the bytecode's `w ∈ [2^39, 2^42)`
  and `q ≤ 92` scale the model's significand as `m·2^k = (w·2^30)·8^t` and put its exponent
  field at `q + 76`, then `cbrtfTail_spec` and `cbrtf_finite_eq` pack the same sign,
  exponent field and rounded significand.
* A normal operand (`cbrtf_normal`): `w = (2^23 + f)·2^(16 + ρ)`, `q = (E + 23) / 3`,
  `ρ = (E + 23) mod 3`; the model's `k ≡ E (mod 3)`, so `t = (k - 46 - ρ) / 3`.
* A subnormal one (`cbrtf_subnormal`): `w = f·2^(19 + 3j)`, `q = 7 - j` (`cbrtfNorm_spec`),
  `k = 166`, `t = 39 - j`.
* The special operands (`cbrtf_special`): `±0` and `±∞` come back as the low half of the
  register, a NaN quieted.
-/

namespace Builtins.Float

open Ieee754
open Ieee754.Binary64 (cbrtExtra)

theorem cbrtf_f32Arg_ofNat (V : Nat) : f32Arg (BitVec.ofNat 64 V) = BitVec.ofNat 32 V := by
  unfold f32Arg
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_setWidth, BitVec.toNat_ofNat]
  omega

theorem cbrtf_A (x : BitVec 64) : (f32Arg x).toNat = x.toNat % 2 ^ 32 := by
  unfold f32Arg; rw [BitVec.toNat_setWidth]

/-- The sign bit the bytecode adds is the model's `signBit`. -/
theorem cbrtf_signBit (x : BitVec 64) :
    (if 2 ^ 31 ≤ x.toNat % 2 ^ 32 then 2 ^ 31 else 0) = Binary32.signBit (Binary32.sign (f32Arg x)) := by
  unfold Binary32.signBit Binary32.sign
  rw [cbrtf_A]
  by_cases h : 2 ^ 31 ≤ x.toNat % 2 ^ 32 <;> simp [h]

/-- A finite nonzero operand, given the bytecode's `w` and `q` and how they scale the
model's significand and exponent. -/
theorem cbrtf_finite (x w q : BitVec 64) {m : Nat} {e : Int}
    (hd : Binary32.decode (f32Arg x) = .finite (Binary32.sign (f32Arg x)) m e)
    (h1 : 549755813888 ≤ w.toNat) (h2 : w.toNat < 4398046511104) (hq : q.toNat ≤ 92)
    {t : Nat} (ht : 1 ≤ t)
    (hn : m * 2 ^ (cbrtExtra + ((e - cbrtExtra) % 3).toNat) = (w.toNat * 2 ^ 30) * 8 ^ t)
    (hfield : (e - ((cbrtExtra + ((e - cbrtExtra) % 3).toNat : Nat) : Int)) / 3 - 1 +
      ((24 + t : Nat) : Int) + 126 = (q.toNat : Int) + 76) :
    (cbrtfTail w q x).toNat < 2 ^ 32 ∧
      Binary32.AgreesQNaN (Binary32.cbrt (f32Arg x)) (f32Arg (cbrtfTail w q x)) := by
  obtain ⟨F, G, hG, g1, g2, hF1, hF2, hres⟩ := cbrtfTail_spec w q x h1 h2 hq
  rw [cbrtf_signBit] at hres
  have hN1 : 2 ^ 69 ≤ w.toNat * 2 ^ 30 := by simp only [Nat.reducePow]; omega
  have hN2 : w.toNat * 2 ^ 30 < 2 ^ 72 := by simp only [Nat.reducePow]; omega
  simp only [Nat.reducePow] at hF1 hF2
  have hB : 1 ≤ (e - ((cbrtExtra + ((e - cbrtExtra) % 3).toNat : Nat) : Int)) / 3 - 1 +
      ((24 + t : Nat) : Int) + 127 := by
    generalize (e - ((cbrtExtra + ((e - cbrtExtra) % 3).toNat : Nat) : Int)) / 3 = D at hfield ⊢
    clear hd hn hres g1 g2 hN1 hN2; omega
  have hO : (((q.toNat : Int) + 76).toNat * 2 ^ 23 + F < 255 * 2 ^ 23) := by
    clear hd hn hres g1 g2 hfield hN1 hN2; simp only [Nat.reducePow]; omega
  rw [cbrtf_finite_eq hd ht hn hN1 hN2 hG g1 g2 hB (by rw [hfield]; exact hO), hfield, hres]
  have hS : Binary32.signBit (Binary32.sign (f32Arg x)) ≤ 2 ^ 31 := by
    unfold Binary32.signBit; split <;> simp
  have hv : ((q.toNat + 76) * 2 ^ 23 + F + Binary32.signBit (Binary32.sign (f32Arg x))) < 2 ^ 32 := by
    generalize Binary32.signBit (Binary32.sign (f32Arg x)) = S at hS ⊢
    clear hd hn hres g1 g2 hfield hB hO hN1 hN2; simp only [Nat.reducePow] at hS ⊢; omega
  refine ⟨by rw [BitVec.toNat_ofNat]; omega, ?_⟩
  rw [cbrtf_f32Arg_ofNat]
  have heq : BitVec.ofNat 32 (Binary32.signBit (Binary32.sign (f32Arg x)) +
      (((q.toNat : Int) + 76).toNat * 2 ^ 23 + F)) =
      BitVec.ofNat 32 ((q.toNat + 76) * 2 ^ 23 + F + Binary32.signBit (Binary32.sign (f32Arg x))) := by
    congr 1; omega
  rw [heq]
  unfold Binary32.AgreesQNaN
  have hnn : Binary32.isNaN (BitVec.ofNat 32 ((q.toNat + 76) * 2 ^ 23 + F +
      Binary32.signBit (Binary32.sign (f32Arg x)))) = false := by
    apply Bool.eq_false_iff.2; intro h
    rw [isNaNSf_iff_bits, BitVec.toNat_ofNat] at h
    unfold Binary32.signBit at h
    split at h <;> simp only [Nat.reducePow] at h hF2 hq <;> omega
  rw [hnn]; rfl

/-- The model's scaled significand `M·2^k` as `(M·2^(16 + ρ)·2^30)·8^t`, when
`k = 46 + ρ + 3t`. -/
theorem cbrtf_scale (M ρ t k : Nat) (hk : k = 46 + ρ + 3 * t) :
    M * 2 ^ k = (M * 2 ^ (16 + ρ) * 2 ^ 30) * 8 ^ t := by
  rw [show (8 : Nat) ^ t = 2 ^ (3 * t) by rw [Nat.pow_mul], Nat.mul_assoc, Nat.mul_assoc,
    ← Nat.pow_add, ← Nat.pow_add, hk]
  congr 2; omega

/-- A normal operand. -/
theorem cbrtf_normal (x : BitVec 64)
    (hn : BitVec.setWidth 64 (BitVec.setWidth 8 (x >>> 23)) + 18446744073709551615#64 < 254#64) :
    (cbrtfTail (cbrtfW x) (cbrtfQ x) x).toNat < 2 ^ 32 ∧
      Binary32.AgreesQNaN (Binary32.cbrt (f32Arg x)) (f32Arg (cbrtfTail (cbrtfW x) (cbrtfQ x) x)) := by
  obtain ⟨hE1, hE2⟩ := cbrtf_E x hn
  obtain ⟨hw1, hw2⟩ := cbrtf_normal_range x hn
  have hs := (cbrtf_q_shift _ (Nat.mod_lt _ (by decide)) hE1 hE2).2
  have hsh : cbrtfShift x = 16 + (x.toNat >>> 23 % 256 + 23) % 3 := by unfold cbrtfShift; exact hs
  clear hs
  -- `w` and `q` as numbers
  have hwN : (cbrtfW x).toNat = (x.toNat &&& 8388607 ||| 8388608) <<< cbrtfShift x % 18446744073709551616 := by
    unfold cbrtfW; rw [BitVec.toNat_shiftLeft, BitVec.toNat_or, BitVec.toNat_and]; rfl
  rw [← hwN] at hw1 hw2
  have hw : (cbrtfW x).toNat = (2 ^ 23 + x.toNat % 2 ^ 23) * 2 ^ (16 + (x.toNat >>> 23 % 256 + 23) % 3) := by
    rw [hwN, hsh, cbrtf_mask, show (8388608 : Nat) = 2 ^ 23 from rfl,
      Nat.or_two_pow_eq_add_of_lt (Nat.mod_lt _ (by decide)), Nat.shiftLeft_eq, Nat.add_comm (x.toNat % 2 ^ 23)]
    apply Nat.mod_eq_of_lt
    have hm : x.toNat % 2 ^ 23 < 2 ^ 23 := Nat.mod_lt _ (by decide)
    have : 2 ^ (16 + (x.toNat >>> 23 % 256 + 23) % 3) ≤ 2 ^ 18 :=
      Nat.pow_le_pow_right (by decide) (by omega)
    have := Nat.mul_le_mul_left (2 ^ 23 + x.toNat % 2 ^ 23) this
    simp only [Nat.reducePow] at *; omega
  have hq : (cbrtfQ x).toNat = (x.toNat >>> 23 % 256 + 23) / 3 := by
    unfold cbrtfQ
    rw [BitVec.toNat_ushiftRight, BitVec.toNat_add, BitVec.toNat_mul, BitVec.toNat_setWidth,
      BitVec.toNat_setWidth, BitVec.toNat_ushiftRight]
    simp only [BitVec.toNat_ofNat, Nat.reducePow, Nat.reduceMod]
    have hq' := (cbrtf_q_shift _ (Nat.mod_lt _ (by decide)) hE1 hE2).1
    clear hwN hw hw1 hw2 hsh hn
    generalize x.toNat >>> 23 % 256 = E at *
    rw [Nat.shiftRight_eq_div_pow]; simp only [Nat.reducePow]
    rw [Nat.mod_eq_of_lt (show E < 18446744073709551616 by omega),
      Nat.mod_eq_of_lt (show E * 21846 < 18446744073709551616 by omega),
      Nat.mod_eq_of_lt (show E * 21846 + 502458 < 18446744073709551616 by omega)]
    exact hq'
  clear hwN
  -- the model
  have hA := cbrtf_A x
  have hAlt := (f32Arg x).isLt
  generalize hAd : (f32Arg x).toNat = A at hA hAlt
  have hEA : x.toNat >>> 23 % 256 = A % 2 ^ 31 / 2 ^ 23 := by omega
  have hmA : x.toNat % 2 ^ 23 = A % 2 ^ 31 % 2 ^ 23 := by omega
  rw [hEA] at hE1 hE2 hw hq
  rw [hmA] at hw
  have hd := decodeSf_normal (f32Arg x) (by rw [hAd]; omega) (by rw [hAd]; omega)
  rw [hAd] at hd
  generalize A % 2 ^ 31 / 2 ^ 23 = E at hE1 hE2 hw hq hd
  generalize A % 2 ^ 31 % 2 ^ 23 = f at hw hd
  generalize hkd : cbrtExtra + ((((E : Nat) : Int) - 150 - cbrtExtra) % 3).toNat = k
  have hk : k = 46 + (E + 23) % 3 + 3 * ((k - 46 - (E + 23) % 3) / 3) := by
    rw [← hkd]; unfold cbrtExtra; omega
  have hk1 : 1 ≤ (k - 46 - (E + 23) % 3) / 3 := by rw [← hkd]; unfold cbrtExtra; omega
  apply cbrtf_finite x _ _ hd hw1 hw2 (by rw [hq]; omega) hk1
  · rw [hkd, hw]; exact cbrtf_scale _ _ _ _ hk
  · rw [hkd, hq]; rw [← hkd] at hk ⊢; unfold cbrtExtra at hk ⊢; omega

/-- The subnormal normalization: `m·2^(19 + 3j)` in `[2^39, 2^42)` and `7 - j`. -/
theorem cbrtfNorm_spec (m : BitVec 64) (h1 : 1 ≤ m.toNat) (h2 : m.toNat < 8388608) :
    ∃ j, j ≤ 7 ∧ (cbrtfNorm m).1.toNat = m.toNat * 2 ^ (19 + 3 * j) ∧
      (cbrtfNorm m).2.toNat = 7 - j ∧ 549755813888 ≤ (cbrtfNorm m).1.toNat ∧
      (cbrtfNorm m).1.toNat < 4398046511104 := by
  unfold cbrtfNorm
  dsimp only
  split <;> split <;> split
  all_goals simp only [BitVec.le_def, BitVec.toNat_shiftLeft, BitVec.toNat_add, BitVec.toNat_ofNat,
    Nat.shiftLeft_eq, Nat.reducePow, Nat.reduceMod] at *
  all_goals first
    | (refine ⟨0, by omega, ?_, ?_, ?_, ?_⟩ <;> (try simp only [Nat.reducePow, Nat.reduceMul, Nat.reduceAdd]) <;> omega)
    | (refine ⟨1, by omega, ?_, ?_, ?_, ?_⟩ <;> (try simp only [Nat.reducePow, Nat.reduceMul, Nat.reduceAdd]) <;> omega)
    | (refine ⟨2, by omega, ?_, ?_, ?_, ?_⟩ <;> (try simp only [Nat.reducePow, Nat.reduceMul, Nat.reduceAdd]) <;> omega)
    | (refine ⟨3, by omega, ?_, ?_, ?_, ?_⟩ <;> (try simp only [Nat.reducePow, Nat.reduceMul, Nat.reduceAdd]) <;> omega)
    | (refine ⟨4, by omega, ?_, ?_, ?_, ?_⟩ <;> (try simp only [Nat.reducePow, Nat.reduceMul, Nat.reduceAdd]) <;> omega)
    | (refine ⟨5, by omega, ?_, ?_, ?_, ?_⟩ <;> (try simp only [Nat.reducePow, Nat.reduceMul, Nat.reduceAdd]) <;> omega)
    | (refine ⟨6, by omega, ?_, ?_, ?_, ?_⟩ <;> (try simp only [Nat.reducePow, Nat.reduceMul, Nat.reduceAdd]) <;> omega)
    | (refine ⟨7, by omega, ?_, ?_, ?_, ?_⟩ <;> (try simp only [Nat.reducePow, Nat.reduceMul, Nat.reduceAdd]) <;> omega)

theorem cbrtf_scale_sub (M j : Nat) (hj : j ≤ 7) :
    M * 2 ^ 166 = (M * 2 ^ (19 + 3 * j) * 2 ^ 30) * 8 ^ (39 - j) := by
  rw [show (8 : Nat) ^ (39 - j) = 2 ^ (3 * (39 - j)) by rw [Nat.pow_mul], Nat.mul_assoc,
    Nat.mul_assoc, ← Nat.pow_add, ← Nat.pow_add]
  congr 2; omega

/-- A subnormal operand. -/
theorem cbrtf_subnormal (x : BitVec 64) (hm0 : x &&& 0x7fffff#64 ≠ 0#64)
    (hE0 : BitVec.setWidth 64 (BitVec.setWidth 8 (x >>> 23)) = 0#64) :
    (cbrtfTail (cbrtfNorm (x &&& 0x7fffff#64)).1 (cbrtfNorm (x &&& 0x7fffff#64)).2 x).toNat < 2 ^ 32 ∧
      Binary32.AgreesQNaN (Binary32.cbrt (f32Arg x))
        (f32Arg (cbrtfTail (cbrtfNorm (x &&& 0x7fffff#64)).1 (cbrtfNorm (x &&& 0x7fffff#64)).2 x)) := by
  have hmN : (x &&& 0x7fffff#64).toNat = x.toNat % 2 ^ 23 := by
    rw [BitVec.toNat_and]; exact cbrtf_mask _
  have hE : x.toNat >>> 23 % 256 = 0 := by
    have := congrArg BitVec.toNat hE0
    simp only [BitVec.toNat_setWidth, BitVec.toNat_ushiftRight, BitVec.toNat_ofNat] at this
    omega
  have hm1 : 1 ≤ x.toNat % 2 ^ 23 := by
    have : (x &&& 0x7fffff#64).toNat ≠ 0 := fun h => hm0 (BitVec.eq_of_toNat_eq (by simp [h]))
    omega
  obtain ⟨j, hj, hw, hq, hw1, hw2⟩ :=
    cbrtfNorm_spec (x &&& 0x7fffff#64) (by omega) (by rw [hmN]; omega)
  rw [hmN] at hw
  have hA := cbrtf_A x
  have hAlt := (f32Arg x).isLt
  generalize hAd : (f32Arg x).toNat = A at hA hAlt
  have hmA : x.toNat % 2 ^ 23 = A % 2 ^ 31 := by omega
  rw [hmA] at hw
  have hd := decodeSf_sub (f32Arg x) (by rw [hAd]; omega) (by rw [hAd]; omega)
  rw [hAd] at hd
  generalize A % 2 ^ 31 = f at hw hd
  have hk : cbrtExtra + (((-149 : Int) - cbrtExtra) % 3).toNat = 166 := by decide
  apply cbrtf_finite x _ _ hd hw1 hw2 (by rw [hq]; omega) (t := 39 - j) (by omega)
  · rw [hk, hw]; exact cbrtf_scale_sub _ _ hj
  · rw [hk, hq]; omega

/-- Setting the quiet bit of an `f32` NaN gives a quiet NaN. -/
theorem cbrtf_quiet_or (A : Nat) (h : 0x7f800000 < A % 2 ^ 31) :
    0x7fc00000 ≤ (A ||| 0x400000) % 2 ^ 31 := by
  rw [Nat.or_mod_two_pow]
  simp only [Nat.reducePow, Nat.reduceMod]
  generalize hBd : A % 2147483648 = B at *
  have hB : B < 2 ^ 31 := by rw [← hBd]; exact Nat.mod_lt _ (by decide)
  have hd : (B ||| 4194304) / 4194304 = B / 4194304 ||| 1 := by
    rw [show (4194304 : Nat) = 2 ^ 22 by decide, Nat.or_div_two_pow]
  have hq : B / 4194304 ||| 1 = 511 := by
    rcases (show B / 4194304 = 510 ∨ B / 4194304 = 511 by omega) with e | e <;> rw [e] <;> decide
  rw [hq] at hd
  have := Nat.div_mul_le_self (B ||| 4194304) 4194304
  omega

/-- The special operands: `±0` and `±∞` unchanged, a NaN quieted. -/
theorem cbrtf_special (x : BitVec 64)
    (hn : ¬ BitVec.setWidth 64 (BitVec.setWidth 8 (x >>> 23)) + 18446744073709551615#64 < 254#64)
    (hs : ¬ (x &&& 0x7fffff#64 ≠ 0#64 ∧ BitVec.setWidth 64 (BitVec.setWidth 8 (x >>> 23)) = 0#64)) :
    let r := if x &&& 0x7fffff#64 = 0#64 then x <<< 32 >>> 32 else (x ||| 0x400000#64) <<< 32 >>> 32
    r.toNat < 2 ^ 32 ∧ Binary32.AgreesQNaN (Binary32.cbrt (f32Arg x)) (f32Arg r) := by
  intro r
  have hA := cbrtf_A x
  have hAlt := (f32Arg x).isLt
  have hmN : (x &&& 0x7fffff#64).toNat = x.toNat % 2 ^ 23 := by
    rw [BitVec.toNat_and]; exact cbrtf_mask _
  have hEN : (BitVec.setWidth 64 (BitVec.setWidth 8 (x >>> 23))).toNat = x.toNat >>> 23 % 256 := by
    simp only [BitVec.toNat_setWidth, BitVec.toNat_ushiftRight]; omega
  have hcls : x.toNat >>> 23 % 256 = 0 ∨ x.toNat >>> 23 % 256 = 255 := by
    rw [BitVec.lt_def, BitVec.toNat_add, hEN] at hn
    simp only [BitVec.toNat_ofNat] at hn
    omega
  have hz : (x <<< 32 >>> 32).toNat = (f32Arg x).toNat := by
    rw [BitVec.toNat_ushiftRight, BitVec.toNat_shiftLeft, hA, Nat.shiftLeft_eq,
      Nat.shiftRight_eq_div_pow]
    omega
  have hzA : f32Arg (x <<< 32 >>> 32) = f32Arg x := by
    apply BitVec.eq_of_toNat_eq
    rw [cbrtf_A, ← hz]; exact Nat.mod_eq_of_lt (by rw [hz]; exact hAlt)
  generalize hAd : (f32Arg x).toNat = A at hA hAlt hz
  unfold Binary32.AgreesQNaN
  by_cases hm0 : x &&& 0x7fffff#64 = 0#64
  · -- `±0`, `±∞`: the low half, the model's own result
    have hm0' : x.toNat % 2 ^ 23 = 0 := by rw [← hmN, hm0]; rfl
    simp only [r, hm0, ↓reduceIte]
    rw [hz, hzA]
    refine ⟨hAlt, ?_⟩
    have hc : Binary32.cbrt (f32Arg x) = f32Arg x := by
      unfold Binary32.cbrt
      rcases hcls with h0 | h255
      · rw [decodeSf_zero (f32Arg x) (by rw [hAd]; omega)]
        apply BitVec.eq_of_toNat_eq
        unfold Binary32.zeroBits Binary32.signBit Binary32.sign
        rw [hAd]; by_cases hsg : 2 ^ 31 ≤ A <;> simp [hsg] <;> omega
      · rw [decodeSf_inf (f32Arg x) (by rw [hAd]; omega)]
        apply BitVec.eq_of_toNat_eq
        unfold Binary32.infBits Binary32.signBit Binary32.sign
        rw [hAd]; by_cases hsg : 2 ^ 31 ≤ A <;> simp [hsg] <;> omega
    have hnn : Binary32.isNaN (f32Arg x) = false :=
      Bool.eq_false_iff.2 (fun h => by rw [isNaNSf_iff_bits, hAd] at h; omega)
    rw [hc, hnn]; rfl
  · -- a NaN (`E = 255`, `m ≠ 0`): quieted
    have hm0' : x.toNat % 2 ^ 23 ≠ 0 := by
      intro h0; apply hm0; apply BitVec.eq_of_toNat_eq; rw [hmN, h0]; rfl
    have hE : x.toNat >>> 23 % 256 = 255 := by
      rcases hcls with h0 | h255
      · exfalso; apply hs; refine ⟨hm0, ?_⟩
        apply BitVec.eq_of_toNat_eq; rw [hEN, h0]; rfl
      · exact h255
    simp only [r, hm0, ↓reduceIte]
    have hv : ((x ||| 0x400000#64) <<< 32 >>> 32).toNat = A ||| 0x400000 := by
      rw [BitVec.toNat_ushiftRight, BitVec.toNat_shiftLeft, BitVec.toNat_or, Nat.shiftLeft_eq,
        Nat.shiftRight_eq_div_pow]
      simp only [BitVec.toNat_ofNat, Nat.reducePow, Nat.reduceMod]
      have e : (x.toNat ||| 4194304) * 4294967296 % 18446744073709551616 / 4294967296 =
          (x.toNat ||| 4194304) % 2 ^ 32 := by omega
      rw [e, Nat.or_mod_two_pow, ← hA]
    have hlt : (A ||| 0x400000) < 2 ^ 32 := Nat.or_lt_two_pow hAlt (by decide)
    refine ⟨by rw [hv]; exact hlt, ?_⟩
    have hc : Binary32.cbrt (f32Arg x) = Binary32.nanBits := by
      unfold Binary32.cbrt; rw [decodeSf_nan (f32Arg x) (by rw [hAd]; omega)]
    have hnan : Binary32.isNaN Binary32.nanBits = true := by decide
    rw [hc, hnan]
    unfold Binary32.isQuietNaN
    rw [decide_eq_true_iff, cbrtf_A, hv, Nat.mod_eq_of_lt hlt]
    exact cbrtf_quiet_or A (by omega)

/-- Layer 2 of `cbrtf`: the transcription's result is below `2^32`, and its low half agrees
with `Binary32.cbrt` of the argument's low half, any quiet NaN where it is NaN. -/
theorem cbrtfImpl_agrees (x : BitVec 64) :
    (cbrtfImpl x).toNat < 2 ^ 32 ∧
      Binary32.AgreesQNaN (Binary32.cbrt (f32Arg x)) (f32Arg (cbrtfImpl x)) := by
  unfold cbrtfImpl
  by_cases hn : BitVec.setWidth 64 (BitVec.setWidth 8 (x >>> 23)) + 0xffffffffffffffff#64 < 0xfe#64
  · rw [ite_eq_left hn]; exact cbrtf_normal x hn
  · rw [ite_eq_right hn]
    by_cases hs : x &&& 0x7fffff#64 ≠ 0#64 ∧ BitVec.setWidth 64 (BitVec.setWidth 8 (x >>> 23)) = 0#64
    · rw [ite_eq_left hs]; exact cbrtf_subnormal x hs.1 hs.2
    · rw [ite_eq_right hs]; exact cbrtf_special x hn hs

end Builtins.Float
