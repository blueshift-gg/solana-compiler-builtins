import Builtins.Float.Divdf3.Impl
import Builtins.Float.FloatundidfMath

/-!
# `__divdf3`, layer 2: normalizing an operand (proved)

`normalize_spec`: for a finite nonzero operand `x` (`decode x = finite s m e`), the
transcription's significand with its implicit bit, `withImplicit (normSig x)`, is
`m · 2^u ∈ [2^52, 2^53)` for some `u ≤ 52`, and its exponent `normExp x`, read as a
signed 64-bit integer, is `e + 1075 - u ∈ [-51, 2046]`. So `x = M · 2^(X - 1075)` with
`M` the normalized significand and `X` the (possibly nonpositive) biased exponent.

* A normal `x` (`E ≠ 0`): `u = 0`, `M = 2^52 + f`, `X = E`.
* A subnormal `x` (`E = 0`, `f ≠ 0`): `clz64 f = 63 - log2 f` (`clz64_eq'`, the
  `__floatundidf` lemma `clz64_eq`: the same smear and SWAR popcount), so the `u32`
  shift `clz - 11` is `u = 52 - log2 f`, `M = f · 2^u` already has bit 52 set, and
  `X = 12 - clz = log2 f - 51`.
-/

namespace Builtins.Float.Divdf3

open Ieee754.Binary64

/-- `clz64` is the `__floatundidf` leading-zero count. -/
theorem clz64_eq' (x : BitVec 64) (hx : x ≠ 0) :
    clz64 x = BitVec.ofNat 64 (63 - Nat.log2 x.toNat) :=
  Builtins.Float.clz64_eq x hx

/-- A 64-bit pattern whose unsigned value is `i mod 2^64` has signed value `i`, for `i`
in the signed range. -/
theorem toInt_of_toNat {x : BitVec 64} {i : Int} (h : (x.toNat : Int) = i % 2 ^ 64)
    (h1 : -2 ^ 63 ≤ i) (h2 : i < 2 ^ 63) : x.toInt = i := by
  rw [BitVec.toInt_eq_toNat_cond]
  have := x.isLt
  split <;> omega

theorem toNat_and_sigMask (x : BitVec 64) : (x &&& sigMask).toNat = x.toNat % 2 ^ 52 := by
  rw [BitVec.toNat_and, show sigMask.toNat = 2 ^ 52 - 1 from rfl,
    Nat.and_two_pow_sub_one_eq_mod]

theorem toNat_expField (x : BitVec 64) : (expField x).toNat = x.toNat / 2 ^ 52 % 2 ^ 11 := by
  unfold expField
  rw [BitVec.toNat_and, BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow,
    show (0x7ff#64).toNat = 2 ^ 11 - 1 from rfl, Nat.and_two_pow_sub_one_eq_mod]

theorem toNat_withImplicit (x : BitVec 64) :
    (withImplicit x).toNat = x.toNat ||| 2 ^ 52 := by
  unfold withImplicit; rw [BitVec.toNat_or]; rfl

theorem normExp_of_sub' {x : BitVec 64} (h : expField x = 0#64) :
    normExp x = 12#64 - clz64 (x &&& sigMask) := by
  simp [normExp, normalized, h, normalizeF64]

theorem normSig_of_sub' {x : BitVec 64} (h : expField x = 0#64) :
    normSig x = shl (x &&& sigMask) (zext32 (clz64 (x &&& sigMask) + 0xfffffff5#64)) := by
  simp [normSig, normalized, h, normalizeF64]

theorem normExp_of_norm' {x : BitVec 64} (h : ¬ expField x = 0#64) : normExp x = expField x := by
  simp [normExp, normalized, h]

theorem normSig_of_norm' {x : BitVec 64} (h : ¬ expField x = 0#64) :
    normSig x = x &&& sigMask := by
  simp [normSig, normalized, h]

theorem toNat_zext32 (y : BitVec 64) : (zext32 y).toNat = y.toNat % 2 ^ 32 := by
  unfold zext32
  rw [BitVec.toNat_ushiftRight, BitVec.toNat_shiftLeft, Nat.shiftLeft_eq,
    Nat.shiftRight_eq_div_pow]
  have := y.isLt
  simp only [Nat.reducePow] at this ⊢
  omega

/-- Setting bit 52 of a number that already has it (`M ∈ [2^52, 2^53)`) changes nothing. -/
theorem or_two_pow52_of_bounds {M : Nat} (h1 : 2 ^ 52 ≤ M) (h2 : M < 2 ^ 53) :
    M ||| 2 ^ 52 = M := by
  have hr : M - 2 ^ 52 < 2 ^ 52 := by omega
  have e := Nat.or_two_pow_eq_add_of_lt hr
  rw [show M = M - 2 ^ 52 + 2 ^ 52 by omega, ← e, Nat.or_assoc, Nat.or_self]

/-- Normalizing a finite nonzero operand (see the module doc). -/
theorem normalize_spec {x : BitVec 64} {s : Bool} {m : Nat} {e : Int}
    (h : decode x = .finite s m e) :
    ∃ u : Nat, u ≤ 52 ∧ (withImplicit (normSig x)).toNat = m * 2 ^ u ∧
      2 ^ 52 ≤ m * 2 ^ u ∧ m * 2 ^ u < 2 ^ 53 ∧
      (normExp x).toInt = e + 1075 - u ∧ -51 ≤ e + 1075 - u ∧ e + 1075 - u ≤ 2046 := by
  have hxl := x.isLt
  have hEf : (expField x).toNat = biasedExp x := toNat_expField x
  have hf : (x &&& sigMask).toNat = fraction x := toNat_and_sigMask x
  have hEb : biasedExp x < 2 ^ 11 := Nat.mod_lt _ (by decide)
  have hfb : fraction x < 2 ^ 52 := Nat.mod_lt _ (by decide)
  unfold decode at h
  simp only at h
  by_cases h2047 : biasedExp x = 2047
  · simp only [h2047, ↓reduceIte] at h; split at h <;> cases h
  simp only [h2047, ↓reduceIte] at h
  by_cases h0 : biasedExp x = 0
  · -- subnormal
    simp only [h0, ↓reduceIte] at h
    split at h
    · cases h
    rename_i hf0
    cases h
    have hE0 : expField x = 0#64 := BitVec.eq_of_toNat_eq (by rw [hEf, h0]; rfl)
    have hne : x &&& sigMask ≠ 0#64 := fun h' => hf0 (by rw [← hf, h']; rfl)
    have hfn : fraction x ≠ 0 := hf0
    obtain ⟨hL1, hL2⟩ := log2_bounds hfn
    have hL : Nat.log2 (fraction x) < 52 := (Nat.log2_lt hfn).2 hfb
    have hclz : clz64 (x &&& sigMask) = BitVec.ofNat 64 (63 - Nat.log2 (fraction x)) := by
      rw [clz64_eq' _ hne, hf]
    generalize Nat.log2 (fraction x) = L at hL1 hL2 hL hclz
    have hp1 : 2 ^ L * 2 ^ (52 - L) = 2 ^ 52 := by rw [← Nat.pow_add]; congr 1; omega
    have hp2 : 2 ^ (L + 1) * 2 ^ (52 - L) = 2 ^ 53 := by rw [← Nat.pow_add]; congr 1; omega
    have hpos := Nat.two_pow_pos (52 - L)
    have hM1 : 2 ^ 52 ≤ fraction x * 2 ^ (52 - L) := hp1 ▸ Nat.mul_le_mul_right _ hL1
    have hM2 : fraction x * 2 ^ (52 - L) < 2 ^ 53 := hp2 ▸ Nat.mul_lt_mul_of_pos_right hL2 hpos
    refine ⟨52 - L, by omega, ?_, hM1, hM2, ?_, by omega, by omega⟩
    · rw [normSig_of_sub' hE0, toNat_withImplicit, hclz]
      unfold shl
      rw [BitVec.toNat_shiftLeft, Nat.shiftLeft_eq, toNat_zext32, BitVec.toNat_add, hf,
        BitVec.toNat_ofNat, BitVec.toNat_ofNat]
      simp only [Nat.reducePow, Nat.reduceMod] at hM1 hM2 ⊢
      rw [show ((63 - L) % 18446744073709551616 + 4294967285) % 18446744073709551616
          % 4294967296 % 64 = 52 - L by omega, Nat.mod_eq_of_lt (by omega)]
      exact or_two_pow52_of_bounds hM1 hM2
    · rw [normExp_of_sub' hE0, hclz]
      apply toInt_of_toNat _ (by omega) (by omega)
      rw [BitVec.toNat_sub, BitVec.toNat_ofNat, BitVec.toNat_ofNat]
      omega
  · -- normal
    simp only [h0, ↓reduceIte] at h
    cases h
    have hE0 : ¬ expField x = 0#64 := fun h' => h0 (by rw [← hEf, h']; rfl)
    refine ⟨0, by omega, ?_, by simp, by simp; omega, ?_, by omega, by omega⟩
    · rw [normSig_of_norm' hE0, toNat_withImplicit, hf, Nat.pow_zero, Nat.mul_one,
        Nat.or_two_pow_eq_add_of_lt hfb, Nat.add_comm]
    · rw [normExp_of_norm' hE0]
      apply toInt_of_toNat <;> omega

end Builtins.Float.Divdf3
