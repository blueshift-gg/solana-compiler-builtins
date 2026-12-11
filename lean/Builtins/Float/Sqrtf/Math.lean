import Builtins.Float.Sqrtf.Tail
import Builtins.Float.Sqrtf.Model
import Builtins.Float.Sqrt.Norm
import Builtins.Float.Truncdfsf2Math
import Builtins.Float.CmpSfSpec

/-!
# `sqrtf`: the transcription agrees with the model (proved)

`sqrtfImpl_agrees`: for every argument register `x`, `sqrtfImpl x` is below `2^32` and its
low half agrees with `Binary32.sqrt` of `x`'s low half (any quiet NaN where it is NaN).

* A positive normal operand (`sqrtf_normal`): the significand `m` shifted up by 29, doubled
  for an odd unbiased exponent, is `H ∈ [2^52, 2^54)` (`64 ∣ H`); `sqrtfTail_spec` packs the
  integer `F` nearest `√(H / 64)` under the exponent field `(E - 1)/2 + 63`, and the
  model's `m·2^(111 - par)` is `(H / 64)·4^(44 - par)`, so `sqrtf_finite_eq` packs the same.
* A positive subnormal (`sqrtf_subnormal`): `m·2^29` shifted by an even `k` (`sqrtfNorm`);
  the model's `m·2^111` is `(H / 64)·4^(44 - k/2)`, under the exponent field `63 - k/2`.
* The special operands (`sqrtf_special`): `±0` and `+∞` come back as the low half of the
  register, a NaN quieted, any other negative operand as the quiet NaN `0x7fc00000`.
-/

namespace Builtins.Float

open Ieee754
open Ieee754.Binary64 (sqrtExtra)

theorem sqrtf_isNaN_of_le (a : Binary32.Bits) (h : a.toNat / 2 ^ 23 % 2 ^ 8 ≤ 254) :
    Binary32.isNaN a = false := by
  unfold Binary32.isNaN Binary32.decode Binary32.biasedExp Binary32.fraction
  simp only
  rw [ite_eq_right (by omega)]
  split <;> (try split) <;> simp

theorem sqrtf_agrees_self {a : Binary32.Bits} (h : Binary32.isNaN a = false) :
    Binary32.AgreesQNaN a a := by
  unfold Binary32.AgreesQNaN; rw [h]; rfl

theorem sqrtf_f32Arg_ofNat (V : Nat) : f32Arg (BitVec.ofNat 64 V) = BitVec.ofNat 32 V := by
  unfold f32Arg
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_setWidth, BitVec.toNat_ofNat]
  omega

/-- The masks of the bytecode on the argument register, read on its low half. -/
theorem sqrtf_fields (x : BitVec 64) :
    (x &&& 0x7fffff#64).toNat = (f32Arg x).toNat % 2 ^ 23 ∧
      (x >>> 23 &&& 0x1ff#64).toNat = (f32Arg x).toNat / 2 ^ 23 := by
  have hA : (f32Arg x).toNat = x.toNat % 2 ^ 32 := by
    unfold f32Arg; rw [BitVec.toNat_setWidth]
  rw [hA]
  constructor
  · rw [BitVec.toNat_and, show (0x7fffff#64).toNat = 2 ^ 23 - 1 from rfl,
      Nat.and_two_pow_sub_one_eq_mod]; omega
  · rw [BitVec.toNat_and, show (0x1ff#64).toNat = 2 ^ 9 - 1 from rfl,
      Nat.and_two_pow_sub_one_eq_mod, BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow]
    omega

/-- The nearest integer to `√N` for `N < 2^48` is at most `2^24`. -/
theorem sqrtf_F_le {N F G : Nat} (hG : G + 1 = 2 * F) (h1 : G * G < 4 * N) (hN : N < 2 ^ 48) :
    F ≤ 2 ^ 24 := by
  have : G < 2 ^ 25 := by
    apply Nat.lt_of_not_le; intro h
    have := Nat.mul_self_le_mul_self h
    omega
  omega

/-- The packed `f32` result: below `2^32`, its low half not a NaN, and agreeing with the
model's packing of the same exponent field and significand. -/
theorem sqrtf_pack_agrees {B F : Nat} {r : Binary32.Bits} (hB : B ≤ 126) (hF : F ≤ 2 ^ 24)
    (hr : r = BitVec.ofNat 32 ((B + 63) * 2 ^ 23 + F)) :
    (BitVec.ofNat 64 (B * 2 ^ 23 + 63 * 2 ^ 23 + F)).toNat < 2 ^ 32 ∧
      Binary32.AgreesQNaN r (f32Arg (BitVec.ofNat 64 (B * 2 ^ 23 + 63 * 2 ^ 23 + F))) := by
  refine ⟨by rw [BitVec.toNat_ofNat]; omega, ?_⟩
  rw [sqrtf_f32Arg_ofNat, hr, Nat.add_mul]
  apply sqrtf_agrees_self
  apply sqrtf_isNaN_of_le
  rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  omega

theorem sqrtf_normal (x : BitVec 64)
    (hn : (x >>> 23 &&& 0x1ff#64) + 0xffffffffffffffff#64 < 0xfe#64) :
    (sqrtfImpl x).toNat < 2 ^ 32 ∧
      Binary32.AgreesQNaN (Binary32.sqrt (f32Arg x)) (f32Arg (sqrtfImpl x)) := by
  obtain ⟨hm, hE⟩ := sqrtf_fields x
  have hA := (f32Arg x).isLt
  generalize hAd : (f32Arg x).toNat = A at *
  have hn' : (A / 2 ^ 23 + 18446744073709551615) % 2 ^ 64 < 254 := by
    rw [BitVec.lt_def, BitVec.toNat_add, hE] at hn; simpa using hn
  have hE1 : 1 ≤ A / 2 ^ 23 ∧ A / 2 ^ 23 ≤ 254 := by omega
  unfold sqrtfImpl
  rw [ite_eq_left hn]
  generalize he1d : (x >>> 23 &&& 0x1ff#64) + 0xffffffffffffffff#64 = e1
  have he1 : e1.toNat = A / 2 ^ 23 - 1 := by
    rw [← he1d, BitVec.toNat_add, hE]; simp only [BitVec.toNat_ofNat]; omega
  -- `h0 = m·2^29 + 2^52`, `H = h0·2^par`
  have hh0 : ((x &&& 0x7fffff#64) <<< 29 ||| 0x10000000000000#64).toNat =
      A % 2 ^ 23 * 2 ^ 29 + 2 ^ 52 := by
    rw [BitVec.toNat_or, BitVec.toNat_shiftLeft, hm, Nat.shiftLeft_eq,
      Nat.mod_eq_of_lt (show A % 2 ^ 23 * 2 ^ 29 < 2 ^ 64 by omega),
      show (0x10000000000000#64).toNat = 2 ^ 52 from rfl]
    exact Nat.or_two_pow_eq_add_of_lt (by omega)
  generalize (x &&& 0x7fffff#64) <<< 29 ||| 0x10000000000000#64 = h0 at *
  have hp2 : 2 ^ (e1.toNat % 2) ≤ 2 := by
    rcases Nat.mod_two_eq_zero_or_one e1.toNat with h | h <;> rw [h] <;> decide
  have hp1 := Nat.two_pow_pos (e1.toNat % 2)
  have hH : (h0 <<< (e1.toNat % 2 % 64)).toNat = h0.toNat * 2 ^ (e1.toNat % 2) := by
    rw [BitVec.toNat_shiftLeft, Nat.shiftLeft_eq, show e1.toNat % 2 % 64 = e1.toNat % 2 by omega]
    apply Nat.mod_eq_of_lt
    have := Nat.mul_le_mul_left h0.toNat hp2; omega
  have hH1 : 2 ^ 52 ≤ (h0 <<< (e1.toNat % 2 % 64)).toNat := by
    rw [hH]; have := Nat.mul_le_mul_left h0.toNat hp1; omega
  have hH2 : (h0 <<< (e1.toNat % 2 % 64)).toNat < 2 ^ 54 := by
    rw [hH]; have := Nat.mul_le_mul_left h0.toNat hp2; omega
  have hN : (h0 <<< (e1.toNat % 2 % 64)).toNat / 64 =
      (2 ^ 23 + A % 2 ^ 23) * 2 ^ (23 + e1.toNat % 2) := by
    rw [hH, hh0, Nat.pow_add, ← Nat.mul_assoc, show A % 2 ^ 23 * 2 ^ 29 + 2 ^ 52 =
      ((2 ^ 23 + A % 2 ^ 23) * 2 ^ 23) * 64 by omega, Nat.mul_right_comm,
      Nat.mul_div_cancel _ (by decide)]
  have h64 : (h0 <<< (e1.toNat % 2 % 64)).toNat % 64 = 0 := by
    rw [hH, hh0, show A % 2 ^ 23 * 2 ^ 29 + 2 ^ 52 = ((2 ^ 23 + A % 2 ^ 23) * 2 ^ 23) * 64 by
      omega, Nat.mul_right_comm]
    exact Nat.mul_mod_left _ _
  obtain ⟨F, G, hG, g1, g2, hres⟩ := sqrtfTail_spec h0 e1 hH1 hH2 h64
  rw [hN] at g1 g2
  have hF1 : F ≤ 2 ^ 24 := sqrtf_F_le hG g1 (by
    have : 2 ^ (23 + e1.toNat % 2) ≤ 2 ^ 24 := Nat.pow_le_pow_right (by decide) (by omega)
    have := Nat.mul_le_mul_left (2 ^ 23 + A % 2 ^ 23) this; omega)
  rw [hres, he1]
  -- the model
  have hdec : Binary32.decode (f32Arg x) =
      .finite false (2 ^ 23 + A % 2 ^ 23) ((A / 2 ^ 23 : Nat) - 150) := by
    rw [decodeSf_normal (f32Arg x) (by omega) (by omega)]
    congr 1
    · unfold Binary32.sign; simp; omega
    · omega
    · congr 2; omega
  have hk2 : ((if (((A / 2 ^ 23 : Nat) : Int) - 150) % 2 = 0 then sqrtExtra else sqrtExtra + 1)
      = 110 ∧ e1.toNat % 2 = 1) ∨
      ((if (((A / 2 ^ 23 : Nat) : Int) - 150) % 2 = 0 then sqrtExtra else sqrtExtra + 1)
      = 111 ∧ e1.toNat % 2 = 0) := by
    by_cases h : (((A / 2 ^ 23 : Nat) : Int) - 150) % 2 = 0
    · left; rw [ite_eq_left h]; exact ⟨rfl, by omega⟩
    · right; rw [ite_eq_right h]; exact ⟨rfl, by omega⟩
  have hnm : (2 ^ 23 + A % 2 ^ 23) *
      2 ^ (if (((A / 2 ^ 23 : Nat) : Int) - 150) % 2 = 0 then sqrtExtra else sqrtExtra + 1) =
      ((2 ^ 23 + A % 2 ^ 23) * 2 ^ (23 + e1.toNat % 2)) * 4 ^ (44 - e1.toNat % 2) := by
    rw [show (4 : Nat) ^ (44 - e1.toNat % 2) = 2 ^ (88 - 2 * (e1.toNat % 2)) by
      rw [show (4 : Nat) = 2 ^ 2 by decide, ← Nat.pow_mul]; congr 1; omega,
      Nat.mul_assoc, ← Nat.pow_add]
    congr 2; omega
  rw [he1] at hnm hk2 g1 g2
  have hlo : 2 ^ 46 ≤ (2 ^ 23 + A % 2 ^ 23) * 2 ^ (23 + (A / 2 ^ 23 - 1) % 2) := by
    have := Nat.mul_le_mul_left (2 ^ 23 + A % 2 ^ 23)
      (Nat.pow_le_pow_right (show 0 < 2 by decide) (show 23 ≤ 23 + (A / 2 ^ 23 - 1) % 2 by omega))
    omega
  have hhi : (2 ^ 23 + A % 2 ^ 23) * 2 ^ (23 + (A / 2 ^ 23 - 1) % 2) < 2 ^ 48 := by
    have := Nat.mul_le_mul_left (2 ^ 23 + A % 2 ^ 23)
      (Nat.pow_le_pow_right (show 0 < 2 by decide) (show 23 + (A / 2 ^ 23 - 1) % 2 ≤ 24 by omega))
    omega
  rw [sqrtf_finite_eq hdec (t := 44 - (A / 2 ^ 23 - 1) % 2) (F := F) (G := G) (by omega) hnm
    hlo hhi hG g1 g2 (by omega) (by omega)]
  have hB : ((((A / 2 ^ 23 : Nat) : Int) - 150 -
      ((if (((A / 2 ^ 23 : Nat) : Int) - 150) % 2 = 0 then sqrtExtra else sqrtExtra + 1 : Nat) : Int)) /
      2 - 1 + ((24 + (44 - (A / 2 ^ 23 - 1) % 2) : Nat) : Int) + 126).toNat =
      (A / 2 ^ 23 - 1) / 2 + 63 := by
    omega
  rw [hB]
  exact sqrtf_pack_agrees (by omega) hF1 rfl

/-- `sqrtf_pack_agrees` with the exponent field in one piece. -/
theorem sqrtf_pack_agrees' {B F : Nat} {r : Binary32.Bits} (hB : B ≤ 189) (hF : F ≤ 2 ^ 24)
    (hr : r = BitVec.ofNat 32 (B * 2 ^ 23 + F)) :
    (BitVec.ofNat 64 (B * 2 ^ 23 + F)).toNat < 2 ^ 32 ∧
      Binary32.AgreesQNaN r (f32Arg (BitVec.ofNat 64 (B * 2 ^ 23 + F))) := by
  refine ⟨by rw [BitVec.toNat_ofNat]; omega, ?_⟩
  rw [sqrtf_f32Arg_ofNat, hr]
  apply sqrtf_agrees_self
  apply sqrtf_isNaN_of_le
  rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  omega

theorem sqrtf_subnormal (x : BitVec 64) (hE0 : x >>> 23 &&& 0x1ff#64 = 0#64)
    (hm0 : x &&& 0x7fffff#64 ≠ 0#64) :
    (sqrtfTail (sqrtfNorm (x &&& 0x7fffff#64)).1 (sqrtfNorm (x &&& 0x7fffff#64)).2).toNat < 2 ^ 32 ∧
      Binary32.AgreesQNaN (Binary32.sqrt (f32Arg x))
        (f32Arg (sqrtfTail (sqrtfNorm (x &&& 0x7fffff#64)).1 (sqrtfNorm (x &&& 0x7fffff#64)).2)) := by
  obtain ⟨hm, hE⟩ := sqrtf_fields x
  have hA := (f32Arg x).isLt
  generalize hAd : (f32Arg x).toNat = A at *
  have hE0' : A / 2 ^ 23 = 0 := by rw [← hE, hE0]; rfl
  have hA1 : 1 ≤ A := by
    have : (x &&& 0x7fffff#64).toNat ≠ 0 := fun h => hm0 (BitVec.eq_of_toNat_eq (by simp [h]))
    omega
  have hm' : (x &&& 0x7fffff#64).toNat = A := by omega
  generalize x &&& 0x7fffff#64 = m at *
  -- the first step (by 16, on `m` itself), then three `sqrtNormStep`s
  unfold sqrtfNorm
  have s0 : ∃ k0, (k0 = 0 ∨ k0 = 16) ∧
      (if m ≤ 0x1ff#64 then (m <<< 45, 0xfffffffffffffff0#64) else (m <<< 29, 0#64)).1.toNat =
        A * 2 ^ 29 * 2 ^ k0 ∧
      2 ^ 38 ≤ (if m ≤ 0x1ff#64 then (m <<< 45, 0xfffffffffffffff0#64) else (m <<< 29, 0#64)).1.toNat ∧
      (if m ≤ 0x1ff#64 then (m <<< 45, 0xfffffffffffffff0#64) else (m <<< 29, 0#64)).1.toNat < 2 ^ 54 ∧
      (if m ≤ 0x1ff#64 then (m <<< 45, 0xfffffffffffffff0#64) else (m <<< 29, 0#64)).2 =
        0#64 - BitVec.ofNat 64 k0 := by
    by_cases hc : m ≤ 0x1ff#64
    · rw [ite_eq_left hc]; rw [BitVec.le_def, hm'] at hc
      have hv : (m <<< 45).toNat = A * 2 ^ 29 * 2 ^ 16 := by
        rw [BitVec.toNat_shiftLeft, hm', Nat.shiftLeft_eq]; simp only [Nat.reducePow]
        simp only [BitVec.toNat_ofNat] at hc; omega
      refine ⟨16, Or.inr rfl, hv, ?_, ?_, by simp⟩ <;> rw [hv] <;> simp only [BitVec.toNat_ofNat] at hc <;>
        omega
    · rw [ite_eq_right hc]; rw [BitVec.le_def, hm'] at hc
      have hv : (m <<< 29).toNat = A * 2 ^ 29 * 2 ^ 0 := by
        rw [BitVec.toNat_shiftLeft, hm', Nat.shiftLeft_eq]; simp only [Nat.reducePow]; omega
      refine ⟨0, Or.inl rfl, hv, ?_, ?_, by simp⟩ <;> rw [hv] <;> simp only [BitVec.toNat_ofNat] at hc <;>
        omega
  obtain ⟨k0, e0, a0, b0, c0, d0⟩ := s0
  obtain ⟨k1, e1, a1, b1, c1, d1⟩ := sqrtNormStep_spec 8 0x3fffffffffff#64 0xfffffffffffffff8#64 _
    (A * 2 ^ 29) k0 38 (by decide) (by decide) (by decide) (by decide) a0 b0 c0 d0
  obtain ⟨k2, e2, a2, b2, c2, d2⟩ := sqrtNormStep_spec 4 0x3ffffffffffff#64 0xfffffffffffffffc#64 _
    (A * 2 ^ 29) k1 46 (by decide) (by decide) (by decide) (by decide) a1 b1 c1 d1
  obtain ⟨k, e3, a3, b3, c3, d3⟩ := sqrtNormStep_spec 2 0xfffffffffffff#64 0xfffffffffffffffe#64 _
    (A * 2 ^ 29) k2 50 (by decide) (by decide) (by decide) (by decide) a2 b2 c2 d2
  generalize sqrtNormStep 2 0xfffffffffffff#64 0xfffffffffffffffe#64 _ = p at *
  obtain ⟨h0, ev⟩ := p
  simp only at a3 b3 c3 d3 ⊢
  subst d3
  have hk : k % 2 = 0 ∧ k ≤ 24 := by
    refine ⟨by omega, ?_⟩
    have : 2 ^ k < 2 ^ 25 := by
      have := Nat.mul_le_mul_right (2 ^ k) (show 2 ^ 29 ≤ A * 2 ^ 29 by omega); omega
    have := (Nat.pow_lt_pow_iff_right (show 1 < 2 by decide)).1 this
    omega
  have he1 : (0#64 - BitVec.ofNat 64 k).toNat = (2 ^ 64 - k) % 2 ^ 64 := by
    rw [BitVec.toNat_sub, BitVec.toNat_ofNat, BitVec.toNat_ofNat]; omega
  have hpar : (0#64 - BitVec.ofNat 64 k).toNat % 2 % 64 = 0 := by rw [he1]; omega
  have hsh : h0 <<< ((0#64 - BitVec.ofNat 64 k).toNat % 2 % 64) = h0 := by
    rw [hpar]; exact BitVec.shiftLeft_zero h0
  have hH : h0.toNat = (A * 2 ^ (23 + k)) * 64 := by
    rw [a3, Nat.mul_assoc, ← Nat.pow_add, Nat.mul_assoc, show (64 : Nat) = 2 ^ 6 by decide,
      ← Nat.pow_add]
    congr 2; omega
  obtain ⟨F, G, hG, g1, g2, hres⟩ := sqrtfTail_spec h0 (0#64 - BitVec.ofNat 64 k)
    (by rw [hsh]; omega) (by rw [hsh]; omega) (by rw [hsh, hH]; exact Nat.mul_mod_left _ _)
  rw [hsh, hH, Nat.mul_div_cancel _ (by decide)] at g1 g2
  rw [hres, he1]
  have hlo : 2 ^ 46 ≤ A * 2 ^ (23 + k) := by
    have : 2 ^ 46 ≤ A * 2 ^ (23 + k) * 64 / 64 := by
      rw [← hH, Nat.le_div_iff_mul_le (by decide)]; omega
    rwa [Nat.mul_div_cancel _ (by decide)] at this
  have hhi : A * 2 ^ (23 + k) < 2 ^ 48 := by
    have : A * 2 ^ (23 + k) * 64 < 2 ^ 48 * 64 := by rw [← hH]; omega
    omega
  have hF1 := sqrtf_F_le hG g1 hhi
  -- the model
  have hdec : Binary32.decode (f32Arg x) = .finite false A (-149) := by
    rw [decodeSf_sub (f32Arg x) (by omega) (by omega)]
    congr 1
    · unfold Binary32.sign; simp; omega
    · omega
  have hk111 : (if ((-149 : Int)) % 2 = 0 then sqrtExtra else sqrtExtra + 1) = 111 := by decide
  have hnm : A * 2 ^ (if ((-149 : Int)) % 2 = 0 then sqrtExtra else sqrtExtra + 1) =
      (A * 2 ^ (23 + k)) * 4 ^ (44 - k / 2) := by
    rw [hk111, show (4 : Nat) ^ (44 - k / 2) = 2 ^ (88 - k) by
      rw [show (4 : Nat) = 2 ^ 2 by decide, ← Nat.pow_mul]; congr 1; omega,
      Nat.mul_assoc, ← Nat.pow_add]
    congr 2; omega
  rw [sqrtf_finite_eq hdec (t := 44 - k / 2) (F := F) (G := G) (by omega) hnm hlo hhi hG g1 g2
    (by rw [hk111]; omega) (by rw [hk111]; omega)]
  have hB : ((-149 - ((if ((-149 : Int)) % 2 = 0 then sqrtExtra else sqrtExtra + 1 : Nat) : Int)) /
      2 - 1 + ((24 + (44 - k / 2) : Nat) : Int) + 126).toNat = 63 - k / 2 := by
    rw [hk111]; omega
  rw [hB]
  have heq : BitVec.ofNat 64 ((2 ^ 64 - k) % 2 ^ 64 / 2 * 2 ^ 23 + 63 * 2 ^ 23 + F) =
      BitVec.ofNat 64 ((63 - k / 2) * 2 ^ 23 + F) := by
    apply BitVec.eq_of_toNat_eq
    simp only [BitVec.toNat_ofNat, Nat.reducePow]
    omega
  rw [heq]
  exact sqrtf_pack_agrees' (by omega) hF1 rfl

/-- Setting the quiet bit of an `f32` NaN gives a quiet NaN. -/
theorem sqrtf_quiet_or (A : Nat) (h : 0x7f800000 < A % 2 ^ 31) :
    0x7fc00000 ≤ (A ||| 0x400000) % 2 ^ 31 := by
  rw [show (2 : Nat) ^ 31 = 2 ^ 31 from rfl, Nat.or_mod_two_pow]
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

theorem sqrtf_special (x : BitVec 64)
    (hn : ¬ (x >>> 23 &&& 0x1ff#64) + 0xffffffffffffffff#64 < 0xfe#64)
    (hs : ¬ (x >>> 23 &&& 0x1ff#64 = 0#64 ∧ x &&& 0x7fffff#64 ≠ 0#64)) :
    let r := if x &&& 0x7fffff#64 = 0#64 then
        (if (x >>> 23 &&& 0x1ff#64) + 0xffffffffffffff01#64 < 2#64 ∨ x >>> 23 &&& 0x1ff#64 = 0#64
         then x <<< 32 >>> 32 else 0x7fc00000#64)
      else if x >>> 23 &&& 0x1ff#64 &&& 0xff#64 = 0xff#64 then x <<< 32 >>> 32 ||| 0x400000#64
      else 0x7fc00000#64
    r.toNat < 2 ^ 32 ∧ Binary32.AgreesQNaN (Binary32.sqrt (f32Arg x)) (f32Arg r) := by
  intro r
  obtain ⟨hm, hE⟩ := sqrtf_fields x
  have hA := (f32Arg x).isLt
  have hA0 : (f32Arg x).toNat = x.toNat % 2 ^ 32 := by
    unfold f32Arg; rw [BitVec.toNat_setWidth]
  have hz : (x <<< 32 >>> 32).toNat = (f32Arg x).toNat := by
    rw [BitVec.toNat_ushiftRight, BitVec.toNat_shiftLeft, hA0, Nat.shiftLeft_eq,
      Nat.shiftRight_eq_div_pow]
    omega
  have hzA : f32Arg (x <<< 32 >>> 32) = f32Arg x := by
    apply BitVec.eq_of_toNat_eq
    unfold f32Arg; rw [BitVec.toNat_setWidth, BitVec.toNat_setWidth]
    unfold f32Arg at hz hA0; rw [hz, hA0]; omega
  generalize hAd : (f32Arg x).toNat = A at *
  have hcls : A / 2 ^ 23 = 0 ∨ 255 ≤ A / 2 ^ 23 := by
    rw [BitVec.lt_def, BitVec.toNat_add, hE] at hn
    simp only [BitVec.toNat_ofNat] at hn
    omega
  have hsign : Binary32.sign (f32Arg x) = decide (2 ^ 31 ≤ A) := by
    unfold Binary32.sign; rw [hAd]
  have hqnan : Binary32.isQuietNaN (f32Arg (0x7fc00000#64)) = true := by decide
  have hnan : Binary32.isNaN Binary32.nanBits = true := by decide
  unfold Binary32.AgreesQNaN
  by_cases hm0 : x &&& 0x7fffff#64 = 0#64
  · have hm0' : A % 2 ^ 23 = 0 := by rw [← hm, hm0]; rfl
    simp only [r, hm0, ↓reduceIte]
    have hc : ((x >>> 23 &&& 0x1ff#64) + 0xffffffffffffff01#64 < 2#64 ∨
        x >>> 23 &&& 0x1ff#64 = 0#64) ↔ (A / 2 ^ 23 = 255 ∨ A / 2 ^ 23 = 256 ∨ A / 2 ^ 23 = 0) := by
      rw [BitVec.lt_def, BitVec.toNat_add, hE, ← BitVec.toNat_inj, hE]
      simp only [BitVec.toNat_ofNat]
      omega
    by_cases hc' : A / 2 ^ 23 = 255 ∨ A / 2 ^ 23 = 256 ∨ A / 2 ^ 23 = 0
    · -- `+∞`, `-0`, `+0`: the low half, the model's own result
      rw [ite_eq_left (hc.2 hc'), hz, hzA]
      refine ⟨hA, ?_⟩
      have hsq : Binary32.sqrt (f32Arg x) = f32Arg x := by
        have hlit : f32Arg x = 0x7f800000#32 ∨ f32Arg x = 0x80000000#32 ∨ f32Arg x = 0#32 := by
          rcases hc' with e | e | e
          · left; apply BitVec.eq_of_toNat_eq; rw [hAd]; simp only [BitVec.toNat_ofNat]; omega
          · right; left; apply BitVec.eq_of_toNat_eq; rw [hAd]; simp only [BitVec.toNat_ofNat]; omega
          · right; right; apply BitVec.eq_of_toNat_eq; rw [hAd]; simp only [BitVec.toNat_ofNat]; omega
        rcases hlit with e | e | e <;> rw [e] <;> decide
      have hnn : Binary32.isNaN (f32Arg x) = false :=
        Bool.eq_false_iff.2 (fun h => by rw [isNaNSf_iff_bits, hAd] at h; omega)
      rw [hsq, hnn]; rfl
    · -- negative (finite or `-∞`): the quiet NaN
      rw [ite_eq_right (fun h => hc' (hc.1 h))]
      refine ⟨by decide, ?_⟩
      have hsq : Binary32.sqrt (f32Arg x) = Binary32.nanBits := by
        unfold Binary32.sqrt
        by_cases hi : A % 2 ^ 31 = 0x7f800000
        · rw [decodeSf_inf (f32Arg x) (by omega), hsign, decide_eq_true (by omega)]; rfl
        · rw [decodeSf_normal (f32Arg x) (by omega) (by omega), hsign, decide_eq_true (by omega)]
          rfl
      rw [hsq, hnan]; exact hqnan
  · have hE0 : A / 2 ^ 23 ≠ 0 := by
      intro h0; apply hs; refine ⟨?_, hm0⟩
      apply BitVec.eq_of_toNat_eq; rw [hE, h0]; rfl
    have hm0' : A % 2 ^ 23 ≠ 0 := by
      intro h0; apply hm0; apply BitVec.eq_of_toNat_eq; rw [hm, h0]; rfl
    simp only [r, hm0, ↓reduceIte]
    have h8 : (x >>> 23 &&& 0x1ff#64 &&& 0xff#64 = 0xff#64) ↔ A / 2 ^ 23 % 256 = 255 := by
      rw [← BitVec.toNat_inj, BitVec.toNat_and, hE]
      simp only [BitVec.toNat_ofNat, Nat.reducePow, Nat.reduceMod]
      rw [show (255 : Nat) = 2 ^ 8 - 1 by decide, Nat.and_two_pow_sub_one_eq_mod]
    by_cases hq : A / 2 ^ 23 % 256 = 255
    · -- a NaN: quieted
      rw [ite_eq_left (h8.2 hq)]
      have hv : (x <<< 32 >>> 32 ||| 0x400000#64).toNat = A ||| 0x400000 := by
        rw [BitVec.toNat_or, hz]; rfl
      refine ⟨by rw [hv]; exact Nat.or_lt_two_pow hA (by decide), ?_⟩
      have hsq : Binary32.sqrt (f32Arg x) = Binary32.nanBits := by
        unfold Binary32.sqrt; rw [decodeSf_nan (f32Arg x) (by omega)]
      rw [hsq, hnan]
      unfold Binary32.isQuietNaN
      rw [decide_eq_true_iff]
      unfold f32Arg; rw [BitVec.toNat_setWidth, hv, Nat.mod_eq_of_lt (Nat.or_lt_two_pow hA (by decide))]
      exact sqrtf_quiet_or A (by omega)
    · -- negative, nonzero, not a NaN: the quiet NaN
      rw [ite_eq_right (fun h => hq (h8.1 h))]
      refine ⟨by decide, ?_⟩
      have hsq : Binary32.sqrt (f32Arg x) = Binary32.nanBits := by
        unfold Binary32.sqrt
        by_cases hsub : A % 2 ^ 31 < 2 ^ 23
        · rw [decodeSf_sub (f32Arg x) (by omega) (by omega), hsign, decide_eq_true (by omega)]; rfl
        · rw [decodeSf_normal (f32Arg x) (by omega) (by omega), hsign, decide_eq_true (by omega)]
          rfl
      rw [hsq, hnan]; exact hqnan

/-- Layer 2 of `sqrtf`: the transcription's result is below `2^32`, and its low half agrees
with `Binary32.sqrt` of the argument's low half, any quiet NaN where it is NaN. -/
theorem sqrtfImpl_agrees (x : BitVec 64) :
    (sqrtfImpl x).toNat < 2 ^ 32 ∧
      Binary32.AgreesQNaN (Binary32.sqrt (f32Arg x)) (f32Arg (sqrtfImpl x)) := by
  by_cases hn : (x >>> 23 &&& 0x1ff#64) + 0xffffffffffffffff#64 < 0xfe#64
  · exact sqrtf_normal x hn
  · unfold sqrtfImpl
    rw [ite_eq_right hn]
    by_cases hs : x >>> 23 &&& 0x1ff#64 = 0#64 ∧ x &&& 0x7fffff#64 ≠ 0#64
    · rw [ite_eq_left hs]; exact sqrtf_subnormal x hs.1 hs.2
    · rw [ite_eq_right hs]; exact sqrtf_special x hn hs

end Builtins.Float
