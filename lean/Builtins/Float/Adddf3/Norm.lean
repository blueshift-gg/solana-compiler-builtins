import Builtins.Float.Adddf3.Core

/-!
# `__adddf3`, layer 2: the operands' fields and their normalization (proved)

* `nExp x`, `nSig x`: the exponent and significand `addOrdered`/`addB` compute for an
  operand (`normalize_f64` when the exponent field is `0`); `addOrdered_eq` unfolds
  `addOrdered` through them.
* `norm_spec`: for a finite nonzero `x` (`decode x = finite s m e`), `nSig x` with its
  implicit bit is `m·2^u ∈ [2^52, 2^53)` and `nExp x` holds `X = e + 1075 - u`
  (`-51 ≤ X ≤ 2046`); a normal `x` has `u = 0`, `m = 2^52 + f`, `X = E`; a subnormal
  one `m = f`, `e = -1074` (`clz64 f = 63 - log2 f`, so `u = 52 - log2 f`).
* `norm_order`: the operand of larger magnitude (`|y| ≤ |x|` as bit patterns) has the
  larger normalized exponent, and the larger significand when the exponents are equal.
* `norm_granular`: `2^(1 - X)` divides `m·2^u` (the value is a multiple of `2^-1074`).
-/

namespace Builtins.Float.Adddf3

open Ieee754.Binary64

/-- The exponent field of `x`. -/
abbrev expF (x : BitVec 64) : BitVec 64 := x >>> 52 &&& 0x7ff#64

/-- The (normalized) exponent of an operand. -/
def nExp (x : BitVec 64) : BitVec 64 :=
  if expF x = 0 then normalizeExp (x &&& sigMask) else expF x

/-- The (normalized) significand of an operand, without the implicit bit. -/
def nSig (x : BitVec 64) : BitVec 64 :=
  if expF x = 0 then normalizeSig (x &&& sigMask) else x &&& sigMask

theorem addOrdered_eq (x y : BitVec 64) :
    addOrdered x y = addNormalized (x &&& signBit) ((x ^^^ y) &&& signBit != 0)
      (nExp x) (nSig x) (nExp y) (nSig y) := rfl

theorem toNat_expF (x : BitVec 64) : (expF x).toNat = x.toNat / 2 ^ 52 % 2 ^ 11 := by
  rw [BitVec.toNat_and, BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow,
    show (0x7ff#64).toNat = 2 ^ 11 - 1 from rfl, Nat.and_two_pow_sub_one_eq_mod]

/-- A finite nonzero operand, normalized (see the module doc). -/
theorem norm_spec {x : BitVec 64} {s : Bool} {m : Nat} {e : Int}
    (h : decode x = .finite s m e) :
    ∃ u : Nat, u ≤ 52 ∧ (nSig x ||| implicitBit).toNat = m * 2 ^ u ∧
      2 ^ 52 ≤ m * 2 ^ u ∧ m * 2 ^ u < 2 ^ 53 ∧
      (nExp x).toInt = e + 1075 - u ∧ -51 ≤ e + 1075 - u ∧ e + 1075 - u ≤ 2046 ∧
      -1074 ≤ e ∧
      ((biasedExp x ≠ 0 ∧ u = 0 ∧ m = 2 ^ 52 + fraction x ∧ e = biasedExp x - 1075) ∨
       (biasedExp x = 0 ∧ m = fraction x ∧ e = -1074)) := by
  have hxl := x.isLt
  have hEf : (expF x).toNat = biasedExp x := toNat_expF x
  have hf : (x &&& sigMask).toNat = fraction x := Divdf3.toNat_and_sigMask x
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
    have hE0 : expF x = 0 := BitVec.eq_of_toNat_eq (by rw [hEf, h0]; rfl)
    have hne : x &&& sigMask ≠ 0 := fun h' => hf0 (by rw [← hf, h']; rfl)
    have hfn : fraction x ≠ 0 := hf0
    obtain ⟨hL1, hL2⟩ := log2_bounds hfn
    have hL : Nat.log2 (fraction x) < 52 := (Nat.log2_lt hfn).2 hfb
    have hclz : clz64 (x &&& sigMask) = BitVec.ofNat 64 (63 - Nat.log2 (fraction x)) := by
      rw [clz64_eq _ hne, hf]
    generalize Nat.log2 (fraction x) = L at hL1 hL2 hL hclz
    have hp1 : 2 ^ L * 2 ^ (52 - L) = 2 ^ 52 := by rw [← Nat.pow_add]; congr 1; omega
    have hp2 : 2 ^ (L + 1) * 2 ^ (52 - L) = 2 ^ 53 := by rw [← Nat.pow_add]; congr 1; omega
    have hpos := Nat.two_pow_pos (52 - L)
    have hM1 : 2 ^ 52 ≤ fraction x * 2 ^ (52 - L) := hp1 ▸ Nat.mul_le_mul_right _ hL1
    have hM2 : fraction x * 2 ^ (52 - L) < 2 ^ 53 := hp2 ▸ Nat.mul_lt_mul_of_pos_right hL2 hpos
    refine ⟨52 - L, by omega, ?_, hM1, hM2, ?_, by omega, by omega, by omega,
      Or.inr ⟨h0, rfl, rfl⟩⟩
    · unfold nSig normalizeSig
      rw [ite_eq_left hE0, BitVec.toNat_or, BitVec.toNat_shiftLeft, Nat.shiftLeft_eq, hclz,
        BitVec.toNat_sub, hf, BitVec.toNat_ofNat, BitVec.toNat_ofNat]
      simp only [Nat.reducePow, Nat.reduceMod] at hM1 hM2 ⊢
      rw [show ((18446744073709551616 - 11 + (63 - L) % 18446744073709551616) %
          18446744073709551616) % 64 = 52 - L by omega, Nat.mod_eq_of_lt (by omega)]
      exact Divdf3.or_two_pow52_of_bounds hM1 hM2
    · unfold nExp normalizeExp
      rw [ite_eq_left hE0, hclz]
      apply Divdf3.toInt_of_toNat _ (by omega) (by omega)
      rw [BitVec.toNat_sub, BitVec.toNat_ofNat, BitVec.toNat_ofNat]
      omega
  · -- normal
    simp only [h0, ↓reduceIte] at h
    cases h
    have hE0 : ¬ expF x = 0 := fun h' => h0 (by rw [← hEf, h']; rfl)
    refine ⟨0, by omega, ?_, by simp, by simp; omega, ?_, by omega, by omega, by omega,
      Or.inl ⟨h0, rfl, rfl, rfl⟩⟩
    · unfold nSig
      rw [ite_eq_right hE0, BitVec.toNat_or, hf, Nat.pow_zero, Nat.mul_one,
        show implicitBit.toNat = 2 ^ 52 from rfl, Nat.or_two_pow_eq_add_of_lt hfb, Nat.add_comm]
    · unfold nExp
      rw [ite_eq_right hE0]
      apply Divdf3.toInt_of_toNat <;> omega

/-- The magnitude is the exponent field and the fraction. -/
theorem abs_fields (x : BitVec 64) : x.toNat % 2 ^ 63 = biasedExp x * 2 ^ 52 + fraction x := by
  unfold biasedExp fraction
  have := x.isLt
  simp only [Nat.reducePow] at *
  omega

/-- The operand of larger magnitude has the larger normalized exponent and, at equal
exponents, the larger significand. -/
theorem norm_order {x y : BitVec 64} {u v : Nat} {mx my : Nat} {ex ey : Int}
    (hxy : y.toNat % 2 ^ 63 ≤ x.toNat % 2 ^ 63)
    (hx1 : 2 ^ 52 ≤ mx * 2 ^ u) (hx2 : mx * 2 ^ u < 2 ^ 53)
    (hy1 : 2 ^ 52 ≤ my * 2 ^ v) (hy2 : my * 2 ^ v < 2 ^ 53)
    (hx : (biasedExp x ≠ 0 ∧ u = 0 ∧ mx = 2 ^ 52 + fraction x ∧ ex = biasedExp x - 1075) ∨
       (biasedExp x = 0 ∧ mx = fraction x ∧ ex = -1074))
    (hy : (biasedExp y ≠ 0 ∧ v = 0 ∧ my = 2 ^ 52 + fraction y ∧ ey = biasedExp y - 1075) ∨
       (biasedExp y = 0 ∧ my = fraction y ∧ ey = -1074)) :
    ey + 1075 - v ≤ ex + 1075 - u ∧
      (ex + 1075 - u = ey + 1075 - v → my * 2 ^ v ≤ mx * 2 ^ u) := by
  rw [abs_fields, abs_fields] at hxy
  have hfx : fraction x < 2 ^ 52 := Nat.mod_lt _ (by decide)
  have hfy : fraction y < 2 ^ 52 := Nat.mod_lt _ (by decide)
  rcases hx with ⟨hEx, rfl, rfl, rfl⟩ | ⟨hEx, rfl, rfl⟩ <;>
    rcases hy with ⟨hEy, rfl, rfl, rfl⟩ | ⟨hEy, rfl, rfl⟩
  · simp only [Nat.pow_zero, Nat.mul_one] at *
    constructor
    · have : biasedExp y ≤ biasedExp x := by
        by_cases hc : biasedExp y ≤ biasedExp x
        · exact hc
        · have : (biasedExp x + 1) * 2 ^ 52 ≤ biasedExp y * 2 ^ 52 :=
            Nat.mul_le_mul_right _ (by omega)
          rw [Nat.add_mul] at this; omega
      omega
    · intro he
      have : biasedExp x = biasedExp y := by omega
      rw [this] at hxy; omega
  · -- `y` subnormal: `v ≥ 1`
    have hv : 1 ≤ v := by
      by_cases hv : v = 0
      · subst hv; simp at hy1; omega
      · omega
    constructor <;> omega
  · -- `x` subnormal, `y` normal: impossible
    exfalso
    have : 1 * 2 ^ 52 ≤ biasedExp y * 2 ^ 52 := Nat.mul_le_mul_right _ (by omega)
    rw [hEx, Nat.zero_mul, Nat.zero_add] at hxy; omega
  · rw [hEx, hEy, Nat.zero_mul, Nat.zero_add, Nat.zero_add] at hxy
    have huv : u ≤ v := by
      by_cases hc : u ≤ v
      · exact hc
      · exfalso
        have h1 : fraction y * 2 ^ v * 2 ^ (u - v) = fraction y * 2 ^ u := by
          rw [Nat.mul_assoc, ← Nat.pow_add]; congr 2; omega
        have h2 : 2 ^ 52 * 2 ≤ fraction y * 2 ^ v * 2 ^ (u - v) := by
          apply Nat.mul_le_mul hy1
          have := Nat.pow_le_pow_right (show 0 < 2 by decide) (show 1 ≤ u - v by omega)
          simpa using this
        have h3 : fraction y * 2 ^ u ≤ fraction x * 2 ^ u := Nat.mul_le_mul_right _ hxy
        omega
    constructor
    · omega
    · intro he
      have : u = v := by omega
      subst this
      exact Nat.mul_le_mul_right _ hxy

/-- The normalized significand is a multiple of `2^(1 - X)`. -/
theorem norm_granular {m u : Nat} {e : Int} (he : -1074 ≤ e) :
    2 ^ (1 - (e + 1075 - u)).toNat ∣ m * 2 ^ u :=
  Nat.dvd_trans (Nat.pow_dvd_pow 2 (by omega)) (Nat.dvd_mul_left _ _)

end Builtins.Float.Adddf3
