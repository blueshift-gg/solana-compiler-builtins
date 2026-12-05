import Builtins.Float.Divdf3.LongDiv
import Builtins.Float.Divdf3.Special

/-!
# `__divdf3`, layer 2: the transcription is IEEE division (proved)

`divdf3Impl_agrees`: for all bit patterns `a`, `b`,
`AgreesNaN (Binary64.div a b) (divdf3Impl a b)`: the transcription of
`src/float/divdf3.rs` (`Builtins/Float/Divdf3/Impl.lean`) returns the model's correctly
rounded quotient, bit for bit, and a NaN where the model's is NaN.

* **Special operands** (`decode_cases` on both, `Special.lean`): the early returns of
  the transcription are tested on the magnitudes `|a|`, `|b|`; NaN operands give
  `x | QUIET_BIT` or `QUIET_NAN` (NaN), `∞/∞` and `0/0` give `QUIET_NAN`, the others the
  signed `±∞`/`±0` the model gives (`sign_eq`, `signBit_or_infRep`).
* **Finite nonzero operands** (`divdf3_finite`):
  - `normalize_spec` (`Norm.lean`): `a = Ma·2^(Xa - 1075)`, `Ma = ma·2^ua ∈ [2^52, 2^53)`,
    and likewise `b`; `numer`/`expo` shift the numerator once when `Ma < Mb`
    (`σ = 1`), so `N = Ma·2^σ ∈ [D, 2D)` with `D = Mb`, and the exponent register holds
    `eI = 1023 - σ + Xa - Xb` (`expo_toInt`).
  - `longDiv_eq` (`LongDiv.lean`): `Q = ⌊N·2^54 / D⌋ ∈ [2^54, 2^55)`,
    `R = N·2^54 mod D`.
  - `roundPack_eq` (`Pack.lean`): the result is `roundExact (2Q + [R ≠ 0]) (eI - 1078)`.
  - `core_eq`: `N·2^54 / D = ma·2^k / mb` with `k = ua + σ + 54 - ub ≤ 107` (common
    factor `2^ub`), and `roundExact_sticky_refine` (`RoundExtra.lean`) lifts the
    quotient-plus-sticky by `110 - k` bits to the model's `div`, whose
    `roundNearestEven` with 110 extra bits is `roundExact (2·⌊ma·2^110/mb⌋ + sticky)`.
    This is exact because `Q ≥ 2^53`: the result's ulp is at least `2^(e+3)` relative to
    the builtin's exponent, so both lie strictly inside the same rounding interval.
-/

namespace Builtins.Float.Divdf3

open Ieee754.Binary64

/-- The builtin's rounding input equals the model's: the same quotient up to the
sticky bit, at exponents that agree. -/
theorem core_eq (sg : Bool) {ma mb ua ub σ : Nat} (ea eb : Int) (hmb : 0 < mb)
    (hua : ua ≤ 52) (hub : ub ≤ 52) (hσ : σ ≤ 1)
    (hQ : 2 ^ 54 ≤ ma * 2 ^ ua * 2 ^ σ * 2 ^ 54 / (mb * 2 ^ ub)) :
    roundExact sg (2 * (ma * 2 ^ ua * 2 ^ σ * 2 ^ 54 / (mb * 2 ^ ub)) +
        if ma * 2 ^ ua * 2 ^ σ * 2 ^ 54 % (mb * 2 ^ ub) = 0 then 0 else 1)
        (1023 - σ + (ea + 1075 - ua) - (eb + 1075 - ub) - 1078) =
      roundExact sg (2 * (ma * 2 ^ 110 / mb) + if ma * 2 ^ 110 % mb = 0 then 0 else 1)
        (ea - eb - 110 - 1) := by
  have hsplit : ma * 2 ^ ua * 2 ^ σ * 2 ^ 54 = ma * 2 ^ (ua + σ + 54 - ub) * 2 ^ ub := by
    simp only [Nat.mul_assoc, ← Nat.pow_add]; congr 2; omega
  have hp := Nat.two_pow_pos ub
  have hdiv : ma * 2 ^ ua * 2 ^ σ * 2 ^ 54 / (mb * 2 ^ ub) = ma * 2 ^ (ua + σ + 54 - ub) / mb := by
    rw [hsplit, Nat.mul_div_mul_right _ _ hp]
  have hmod : (ma * 2 ^ ua * 2 ^ σ * 2 ^ 54 % (mb * 2 ^ ub) = 0) ↔
      ma * 2 ^ (ua + σ + 54 - ub) % mb = 0 := by
    rw [hsplit, Nat.mul_mod_mul_right, Nat.mul_eq_zero]
    constructor
    · rintro (h | h); exact h; omega
    · exact Or.inl
  rw [hdiv] at hQ ⊢
  have hite : (if ma * 2 ^ ua * 2 ^ σ * 2 ^ 54 % (mb * 2 ^ ub) = 0 then 0 else 1) =
      (if ma * 2 ^ (ua + σ + 54 - ub) % mb = 0 then 0 else 1) := by
    by_cases h : ma * 2 ^ (ua + σ + 54 - ub) % mb = 0
    · rw [ite_eq_left h, ite_eq_left (hmod.2 h)]
    · rw [ite_eq_right h, ite_eq_right (mt hmod.1 h)]
  rw [hite]
  have he : ea - eb - 110 - 1 =
      (1023 - σ + (ea + 1075 - ua) - (eb + 1075 - ub) - 1078) -
        ((110 - (ua + σ + 54 - ub) : Nat) : Int) := by omega
  rw [he]
  have hk : ua + σ + 54 - ub ≤ 110 := by omega
  generalize ua + σ + 54 - ub = k at hQ hk ⊢
  rw [show (2 : Nat) ^ 110 = 2 ^ (k + (110 - k)) by congr 1; omega]
  exact (roundExact_sticky_refine sg ma mb k (110 - k) _ hmb
    (Nat.le_trans (Nat.pow_le_pow_right (by decide) (by decide)) hQ)).symm

/-- The sticky bit as `roundNearestEven` adds it. -/
theorem ite_decide_ne (x : Nat) :
    (if decide (x ≠ 0) = true then 1 else 0) = (if x = 0 then 0 else 1) := by
  by_cases h : x = 0 <;> simp [h]

/-- **The finite path.** Two finite nonzero operands: the transcription returns the
model's correctly rounded quotient. -/
theorem divdf3_finite {a b : BitVec 64} {ma mb : Nat} {ea eb : Int}
    (hda : decode a = .finite (Ieee754.Binary64.sign a) ma ea)
    (hdb : decode b = .finite (Ieee754.Binary64.sign b) mb eb)
    (hA1 : 0 < a.toNat % 2 ^ 63) (hA2 : a.toNat % 2 ^ 63 < 0x7ff0000000000000)
    (hB1 : 0 < b.toNat % 2 ^ 63) (hB2 : b.toNat % 2 ^ 63 < 0x7ff0000000000000) :
    divdf3Impl a b = div a b := by
  have hsc : specialCase a b = none := by
    unfold specialCase
    simp only [absMask_lt, absMask_eq, absMask_eq_zero, show ¬ 0x7ff0000000000000 < a.toNat % 2 ^ 63 by omega,
      show ¬ 0x7ff0000000000000 < b.toNat % 2 ^ 63 by omega,
      show ¬ a.toNat % 2 ^ 63 = 0x7ff0000000000000 by omega,
      show ¬ b.toNat % 2 ^ 63 = 0x7ff0000000000000 by omega,
      show ¬ a.toNat % 2 ^ 63 = 0 by omega, show ¬ b.toNat % 2 ^ 63 = 0 by omega, ↓reduceIte]
  obtain ⟨ua, hua, hMa, hMa1, hMa2, hXa, hXa1, hXa2⟩ := normalize_spec hda
  obtain ⟨ub, hub, hMb, hMb1, hMb2, hXb, hXb1, hXb2⟩ := normalize_spec hdb
  have hmb : 0 < mb := by
    apply Nat.pos_of_ne_zero; rintro rfl; simp at hMb1
  -- the numerator shift `σ`
  have hlt : (withImplicit (normSig a) < withImplicit (normSig b)) ↔
      ma * 2 ^ ua < mb * 2 ^ ub := by rw [BitVec.lt_def, hMa, hMb]
  obtain ⟨σ, hσ, hN, hE, hND1, hND2⟩ : ∃ σ : Nat, σ ≤ 1 ∧
      (numer a b).toNat = ma * 2 ^ ua * 2 ^ σ ∧
      (expo a b).toInt = 1023 - σ + (ea + 1075 - ua) - (eb + 1075 - ub) ∧
      mb * 2 ^ ub ≤ ma * 2 ^ ua * 2 ^ σ ∧ ma * 2 ^ ua * 2 ^ σ < 2 * (mb * 2 ^ ub) := by
    have hna := toNat_of_toInt hXa
    have hnb := toNat_of_toInt hXb
    have := (normExp a).isLt
    have := (normExp b).isLt
    unfold numer numerShift expo shl
    by_cases h : ma * 2 ^ ua < mb * 2 ^ ub
    · refine ⟨1, by omega, ?_, ?_, ?_, ?_⟩
      · rw [ite_eq_left (hlt.2 h), BitVec.toNat_shiftLeft, hMa, Nat.shiftLeft_eq]
        simp only [BitVec.toNat_ofNat, Nat.reducePow, Nat.reduceMod, Nat.pow_one] at hMa2 ⊢
        omega
      · rw [ite_eq_left (hlt.2 h)]
        apply toInt_of_toNat _ (by omega) (by omega)
        rw [BitVec.toNat_add, BitVec.toNat_sub]
        simp only [BitVec.toNat_ofNat, Nat.reducePow, Nat.reduceMod] at hna hnb ⊢
        omega
      · simp only [Nat.pow_one]; omega
      · simp only [Nat.pow_one]; omega
    · refine ⟨0, by omega, ?_, ?_, ?_, ?_⟩
      · rw [ite_eq_right (mt hlt.1 h), BitVec.toNat_shiftLeft, hMa, Nat.shiftLeft_eq]
        simp only [BitVec.toNat_ofNat, Nat.reducePow, Nat.reduceMod, Nat.pow_zero] at hMa2 ⊢
        omega
      · rw [ite_eq_right (mt hlt.1 h)]
        apply toInt_of_toNat _ (by omega) (by omega)
        rw [BitVec.toNat_add, BitVec.toNat_sub]
        simp only [BitVec.toNat_ofNat, Nat.reducePow, Nat.reduceMod] at hna hnb ⊢
        omega
      · simp only [Nat.pow_zero, Nat.mul_one]; omega
      · simp only [Nat.pow_zero, Nat.mul_one]; omega
  -- the long division
  have hD : (denom b).toNat = mb * 2 ^ ub := hMb
  obtain ⟨hQ, hR⟩ := longDiv_eq (numer a b) (denom b) (by omega) (by omega)
    (by omega) (by omega)
  rw [hN, hD] at hQ hR
  have hQ1 : 2 ^ 54 ≤ ma * 2 ^ ua * 2 ^ σ * 2 ^ 54 / (mb * 2 ^ ub) := by
    apply (Nat.le_div_iff_mul_le (by omega)).2
    simp only [Nat.reducePow]; omega
  have hQ2 : ma * 2 ^ ua * 2 ^ σ * 2 ^ 54 / (mb * 2 ^ ub) < 2 ^ 55 := by
    apply (Nat.div_lt_iff_lt_mul (by omega)).2
    simp only [Nat.reducePow]; omega
  -- assemble
  unfold divdf3Impl
  rw [hsc]
  simp only
  rw [sign_eq, roundPack_eq _ hE (by omega) (by omega) _ _ (hQ ▸ hQ1) (hQ ▸ hQ2), hQ, hR,
    core_eq _ ea eb hmb hua hub hσ hQ1]
  unfold div roundNearestEven divExtra
  rw [hda, hdb]
  simp only [ite_decide_ne]
  rfl

/-- The early returns, tested on the magnitudes. -/
theorem specialCase_eq (a b : BitVec 64) :
    specialCase a b =
      if 0x7ff0000000000000 < a.toNat % 2 ^ 63 then some (a ||| quietBit)
      else if 0x7ff0000000000000 < b.toNat % 2 ^ 63 then some (b ||| quietBit)
      else if a.toNat % 2 ^ 63 = 0x7ff0000000000000 then
        some (if b.toNat % 2 ^ 63 = 0x7ff0000000000000 then qnanRep else
          Divdf3.sign a b ||| infRep)
      else if b.toNat % 2 ^ 63 = 0x7ff0000000000000 then some (Divdf3.sign a b)
      else if a.toNat % 2 ^ 63 = 0 then
        some (if b.toNat % 2 ^ 63 = 0 then qnanRep else Divdf3.sign a b)
      else if b.toNat % 2 ^ 63 = 0 then some (Divdf3.sign a b ||| infRep)
      else none := by
  simp only [specialCase, absMask_lt, absMask_eq, absMask_eq_zero]

/-- **Layer 2 of `__divdf3`.** The transcription is the model's division: bit for bit,
and a NaN where the model gives a NaN. -/
theorem divdf3Impl_agrees (a b : BitVec 64) : AgreesNaN (div a b) (divdf3Impl a b) := by
  rcases decode_cases a with ⟨hda, hA⟩ | ⟨hda, hA⟩ | ⟨hda, hA⟩ | ⟨ma, ea, hda, hA1, hA2⟩ <;>
  rcases decode_cases b with ⟨hdb, hB⟩ | ⟨hdb, hB⟩ | ⟨hdb, hB⟩ | ⟨mb, eb, hdb, hB1, hB2⟩
  case inr.inr.inr.inr.inr.inr =>
    rw [divdf3_finite hda hdb hA1 hA2 hB1 hB2]
    unfold AgreesNaN
    split <;> simp_all
  all_goals
    unfold divdf3Impl
    rw [specialCase_eq]
    simp (disch := omega) only [ite_eq_left, ite_eq_right]
    simp only [div, hda, hdb]
  -- NaN results
  all_goals first
    | (unfold AgreesNaN; rw [ite_eq_left (by decide)]
       first | exact isNaN_or_quiet hA | exact isNaN_or_quiet hB | decide)
    | (rw [sign_eq]
       generalize (Ieee754.Binary64.sign a ^^ Ieee754.Binary64.sign b) = s
       cases s <;> decide)

end Builtins.Float.Divdf3
