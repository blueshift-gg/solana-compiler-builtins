import Builtins.Float.Divdf3.Impl
import Builtins.Float.Divdf3.RoundExtra
import Builtins.Float.Divdf3.Norm

/-!
# `__divdf3`, layer 2: rounding and packing (proved)

`roundPack_eq`: the transcription's `roundPack sign e Q R` (from `let shift` to the end
of `src/float/divdf3.rs`) is the model's `roundExact sg (2Q + [R ≠ 0]) (eI - 1078)`,
for a quotient `Q ∈ [2^54, 2^55)`, any remainder `R`, the sign bit of `sg`, and an
exponent register `e` holding the signed value `eI ∈ [-1200, 4000]`. That is: the
builtin's value is `(Q + R/D)·2^(eI - 1077)`, known as `Q` plus a sticky bit.

* `eI > 0` (normal result): `shift = 2`; the result is `roundExact_normal` with the
  leading bit `P = 55` of `2Q + st`: the rounded significand
  `shiftRightRNE (2Q + st) 3` (`shiftRightRNE_two_mul_add`: the builtin's
  `discarded`/`halfway` test) plus `(eI - 1)·2^52`, or `±∞` from `eI ≥ 2047` (at
  `eI = 2046` a carry would also give the infinity pattern, both sides alike).
* `eI ≤ 0` (subnormal result): `shift = 3 - eI`. The model's quantum is `2^-1074`
  (`roundExact_subnormal`), so the result is `shiftRightRNE (2Q + st) (4 - eI)` under
  the sign, with exponent bits `0` (a carry to `2^52` is `MIN_POSITIVE`); for
  `shift ≥ 64` that rounds to `0` (`shiftRightRNE_small`), the builtin's early return.

The register-level facts: `sext32 e = e` and the `slt` tests read `eI`
(`sext32_eq`, `BitVec.slt_iff_toInt_lt`); the shift amounts are `S` and `S - 1`
(`shiftAmt`); `!(u64::MAX << S) = 2^S - 1` for each `S < 64` (`lowMask_table`, by
`decide`).
-/

namespace Builtins.Float.Divdf3

open Ieee754.Binary64

/-! ## Register facts -/

/-- The unsigned value of a register holding the signed value `i`. -/
theorem toNat_of_toInt {x : BitVec 64} {i : Int} (h : x.toInt = i) :
    (x.toNat : Int) = i % 2 ^ 64 := by
  rw [BitVec.toInt_eq_toNat_cond] at h
  have := x.isLt
  split at h <;> omega

/-- Sign-extending the low 32 bits of a small signed value changes nothing. -/
theorem sext32_eq {e : BitVec 64} (h1 : -2 ^ 31 ≤ e.toInt) (h2 : e.toInt < 2 ^ 31) :
    sext32 e = e := by
  apply BitVec.eq_of_toInt_eq
  unfold sext32
  rw [BitVec.toInt_sshiftRight, BitVec.toInt_shiftLeft_eq_toInt_shiftLeft_bmod,
    Int.shiftLeft_eq, Int.bmod_eq_of_le (by omega) (by omega), Int.shiftRight_eq_div_pow]
  exact Int.mul_ediv_cancel _ (by decide)

/-- `!(u64::MAX << S)` is the mask `2^S - 1`. -/
theorem lowMask_table : ∀ S : Fin 64,
    ((0xffffffffffffffff#64 <<< S.val) ^^^ 0xffffffffffffffff#64).toNat = 2 ^ S.val - 1 := by
  decide

/-- The shift amounts of the rounding, `shift = S` and `shift - 1`, with
`S = 2` for `eI > 0` and `3 - eI` otherwise. -/
theorem shiftAmt {e : BitVec 64} {eI : Int} (he : e.toInt = eI) (h1 : -1200 ≤ eI)
    (h2 : eI ≤ 4000) :
    (zext32 (rawShift e)).toNat = (if 0 < eI then 2 else 3 - eI).toNat ∧
      (zext32 (rawShift e + 0xffffffffffffffff#64)).toNat =
        (if 0 < eI then 2 else 3 - eI).toNat - 1 := by
  have hn := toNat_of_toInt he
  have hl := e.isLt
  unfold rawShift
  by_cases hp : 0 < eI
  · have : (0#64).slt e = true := by
      exact BitVec.slt_iff_toInt_lt.mpr (by rw [he, BitVec.toInt_zero]; exact hp)
    simp only [this, hp, ↓reduceIte, toNat_zext32]
    constructor <;> decide
  · have : (0#64).slt e = false := by
      apply Bool.eq_false_iff.2; intro h
      have := BitVec.slt_iff_toInt_lt.1 h; rw [he] at this; simp at this; omega
    simp only [this, hp, Bool.false_eq_true, ↓reduceIte, toNat_zext32]
    rw [BitVec.toNat_add, BitVec.toNat_sub]
    simp only [BitVec.toNat_ofNat, Nat.reducePow, Nat.reduceMod]
    constructor <;> omega

/-- The builtin's round-half-to-even on `Q`'s `S` dropped bits, with the remainder as
the sticky bit, is the model's rounding of `2Q + st` by `S + 1` bits. -/
theorem roundedSig_toNat (e Q R : BitVec 64) (S : Nat) (hS1 : 2 ≤ S) (hS2 : S ≤ 63)
    (h1 : (zext32 (rawShift e)).toNat = S)
    (h2 : (zext32 (rawShift e + 0xffffffffffffffff#64)).toNat = S - 1) :
    (roundedSig e Q R).toNat =
      shiftRightRNE (2 * Q.toNat + if R.toNat = 0 then 0 else 1) (S + 1) := by
  rw [shiftRightRNE_two_mul_add _ _ (by omega : 0 < S) (by split <;> omega)]
  have hQ := Q.isLt
  have hsig : (lshr Q (zext32 (rawShift e))).toNat = Q.toNat / 2 ^ S := by
    unfold lshr
    rw [BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow, h1,
      Nat.mod_eq_of_lt (show S < 64 by omega)]
  have hdisc : (Q &&& (shl 0xffffffffffffffff#64 (zext32 (rawShift e)) ^^^
      0xffffffffffffffff#64)).toNat = Q.toNat % 2 ^ S := by
    unfold shl
    rw [h1, Nat.mod_eq_of_lt (show S < 64 by omega), BitVec.toNat_and,
      lowMask_table ⟨S, by omega⟩, Nat.and_two_pow_sub_one_eq_mod]
  have hhalf : (shl 1#64 (zext32 (rawShift e + 0xffffffffffffffff#64))).toNat = 2 ^ (S - 1) := by
    unfold shl
    rw [BitVec.toNat_shiftLeft, h2, Nat.mod_eq_of_lt (show S - 1 < 64 by omega),
      Nat.shiftLeft_eq, show (1#64).toNat = 1 from rfl, Nat.one_mul]
    exact Nat.mod_eq_of_lt (Nat.pow_lt_pow_right (by decide : 1 < 2) (by omega))
  have hsb : Q.toNat / 2 ^ S < 2 ^ 62 := by
    apply (Nat.div_lt_iff_lt_mul (Nat.two_pow_pos S)).2
    calc Q.toNat < 2 ^ 64 := hQ
      _ = 2 ^ 62 * 2 ^ 2 := by decide
      _ ≤ 2 ^ 62 * 2 ^ S := Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by decide) hS1)
  unfold roundedSig
  simp only
  generalize lshr Q (zext32 (rawShift e)) = sig at hsig
  generalize Q &&& (shl 0xffffffffffffffff#64 (zext32 (rawShift e)) ^^^
      0xffffffffffffffff#64) = disc at hdisc
  generalize shl 1#64 (zext32 (rawShift e + 0xffffffffffffffff#64)) = half at hhalf
  have hodd : (sig &&& 1#64 ≠ 0#64) ↔ Q.toNat / 2 ^ S % 2 = 1 := by
    rw [ne_eq, ← BitVec.toNat_inj, BitVec.toNat_and, show (1#64).toNat = 1 from rfl,
      Nat.and_one_is_mod, hsig]
    simp only [BitVec.toNat_ofNat, Nat.zero_mod]; omega
  have hR : (R ≠ 0#64) ↔ R.toNat ≠ 0 := by
    rw [ne_eq, ← BitVec.toNat_inj]; simp
  have hlt : half < disc ↔ 2 ^ (S - 1) < Q.toNat % 2 ^ S := by
    rw [BitVec.lt_def, hhalf, hdisc]
  have heq : disc = half ↔ Q.toNat % 2 ^ S = 2 ^ (S - 1) := by
    rw [← BitVec.toNat_inj, hhalf, hdisc]
  have hcond : (half < disc ∨ (disc = half ∧ (R ≠ 0#64 ∨ sig &&& 1#64 ≠ 0#64))) ↔
      (2 ^ (S - 1) < Q.toNat % 2 ^ S ∨ (Q.toNat % 2 ^ S = 2 ^ (S - 1) ∧
        ((if R.toNat = 0 then 0 else 1) = 1 ∨ Q.toNat / 2 ^ S % 2 = 1))) := by
    rw [hlt, heq, hR, hodd]
    split <;> simp_all
  by_cases hc : half < disc ∨ (disc = half ∧ (R ≠ 0#64 ∨ sig &&& 1#64 ≠ 0#64))
  · rw [ite_eq_left hc, ite_eq_left (hcond.1 hc),
      BitVec.toNat_add, hsig]
    simp only [BitVec.toNat_ofNat, Nat.reducePow, Nat.reduceMod] at hsb ⊢
    omega
  · rw [ite_eq_right hc, ite_eq_right (mt hcond.2 hc),
      hsig, Nat.add_zero]

/-! ## Packing -/

/-- Setting the sign bit of a value below `2^63`. -/
theorem ofNat_or_signBit (sg : Bool) {v : Nat} (hv : v < 2 ^ 63) :
    BitVec.ofNat 64 v ||| BitVec.ofNat 64 (Ieee754.Binary64.signBit sg) =
      BitVec.ofNat 64 (Ieee754.Binary64.signBit sg + v) := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_or, BitVec.toNat_ofNat, BitVec.toNat_ofNat, BitVec.toNat_ofNat]
  cases sg
  · simp [Ieee754.Binary64.signBit]
  · simp only [Ieee754.Binary64.signBit, ↓reduceIte]
    rw [Nat.mod_eq_of_lt (show v < 2 ^ 64 by omega), Nat.mod_eq_of_lt (show 2 ^ 63 < 2 ^ 64 by decide),
      Nat.or_two_pow_eq_add_of_lt hv, Nat.mod_eq_of_lt (by omega), Nat.add_comm]

/-- `sign | INFINITY` is the model's infinity. -/
theorem signBit_or_infRep (sg : Bool) :
    BitVec.ofNat 64 (Ieee754.Binary64.signBit sg) ||| infRep = infBits sg := by
  cases sg <;> decide

/-- Rounding by `K` bits a value below `2^(K-1)` gives `0`. -/
theorem shiftRightRNE_small {m K : Nat} (hK : 0 < K) (h : m < 2 ^ (K - 1)) :
    shiftRightRNE m K = 0 := by
  have hk : 2 ^ (K - 1) < 2 ^ K := Nat.pow_lt_pow_right (by decide) (by omega)
  rw [shiftRightRNE_eq_add m hK, Nat.div_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega),
    ite_eq_right (by omega)]

/-- The model's subnormal rounding of a significand with leading bit 55 at a result
exponent `eI ≤ 0`: quantum `2^-1074`, so the result is the significand rounded by
`4 - eI` bits under the sign (a carry to `2^52` is `MIN_POSITIVE`'s pattern). -/
theorem roundExact_subnormal (s : Bool) {m : Nat} {eI : Int} (h1 : 2 ^ 55 ≤ m)
    (h2 : m < 2 ^ 56) (he : eI ≤ 0) :
    roundExact s m (eI - 1078) =
      BitVec.ofNat 64 (Ieee754.Binary64.signBit s + shiftRightRNE m (4 - eI).toNat) := by
  have hm : m ≠ 0 := by have := Nat.two_pow_pos 55; omega
  have hlog : Nat.log2 m = 55 := log2_eq_of_bounds h1 h2
  have hq : quantum ((Nat.log2 m : Int) + (eI - 1078)) = -1074 := by
    rw [hlog]; unfold quantum; omega
  have hmant : roundMant m (eI - 1078) (-1074) = shiftRightRNE m (4 - eI).toNat := by
    unfold roundMant; rw [ite_eq_right (by omega)]; congr 1; omega
  have hr : shiftRightRNE m (4 - eI).toNat ≤ 2 ^ 52 := by
    have := shiftRightRNE_le m (4 - eI).toNat
    have : m / 2 ^ (4 - eI).toNat < 2 ^ 52 := by
      apply (Nat.div_lt_iff_lt_mul (Nat.two_pow_pos _)).2
      calc m < 2 ^ 56 := h2
        _ = 2 ^ 52 * 2 ^ 4 := by decide
        _ ≤ 2 ^ 52 * 2 ^ (4 - eI).toNat :=
          Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by decide) (by omega))
    omega
  rw [roundExact_eq_roundMant, ite_eq_right hm, hq, hmant]
  generalize shiftRightRNE m (4 - eI).toNat = r at hr
  unfold pack
  rw [ite_eq_right (show ¬ r = 2 ^ 53 by simp only [Nat.reducePow] at hr ⊢; omega)]
  by_cases hl : r < 2 ^ 52
  · rw [ite_eq_left hl]
  · rw [ite_eq_right hl]
    have : r = 2 ^ 52 := by omega
    subst this
    simp only
    rw [ite_eq_right (by omega)]
    congr 1

/-- The exponent field of a normal result: `exponent_bits = (eI - 1)·2^52`. -/
theorem exponentBits_toNat {e : BitVec 64} {eI : Int} (he : e.toInt = eI) (h1 : 0 < eI)
    (h2 : eI ≤ 2046) : (exponentBits e).toNat = (eI - 1).toNat * 2 ^ 52 := by
  have hn := toNat_of_toInt he
  have hl := e.isLt
  unfold exponentBits
  rw [sext32_eq (by omega) (by omega)]
  have : (0#64).slt e = true :=
    BitVec.slt_iff_toInt_lt.mpr (by rw [he, BitVec.toInt_zero]; exact h1)
  simp only [this, ↓reduceIte]
  rw [BitVec.toNat_add, BitVec.toNat_shiftLeft, Nat.shiftLeft_eq]
  simp only [BitVec.toNat_ofNat, Nat.reducePow, Nat.reduceMod]
  omega

/-- `(0x7fe).slt e`: the exponent is at least `0x7ff`. -/
theorem slt_7fe {e : BitVec 64} {eI : Int} (he : e.toInt = eI) :
    (0x7fe#64).slt e = decide (2046 < eI) := by
  rw [Bool.eq_iff_iff, BitVec.slt_iff_toInt_lt, he, decide_eq_true_iff]
  rw [show (0x7fe#64).toInt = 2046 from rfl]

/-- **Rounding and packing.** `roundPack` is the model's rounding of `2Q + [R ≠ 0]` at
exponent `eI - 1078`, for `Q ∈ [2^54, 2^55)` and `e` holding `eI ∈ [-1200, 4000]`. -/
theorem roundPack_eq (sg : Bool) {e : BitVec 64} {eI : Int} (he : e.toInt = eI)
    (h1 : -1200 ≤ eI) (h2 : eI ≤ 4000) (Q R : BitVec 64) (hQ1 : 2 ^ 54 ≤ Q.toNat)
    (hQ2 : Q.toNat < 2 ^ 55) :
    roundPack (BitVec.ofNat 64 (Ieee754.Binary64.signBit sg)) e Q R =
      roundExact sg (2 * Q.toNat + if R.toNat = 0 then 0 else 1) (eI - 1078) := by
  obtain ⟨hs1, hs2⟩ := shiftAmt he h1 h2
  have hsx : sext32 e = e := sext32_eq (by omega) (by omega)
  have hrs := roundedSig_toNat e Q R
  have hst : (if R.toNat = 0 then 0 else 1) ≤ 1 := by split <;> omega
  generalize (if R.toNat = 0 then 0 else 1) = st at hst hrs ⊢
  have hm1 : 2 ^ 55 ≤ 2 * Q.toNat + st := by omega
  have hm2 : 2 * Q.toNat + st < 2 ^ 56 := by omega
  unfold roundPack
  rw [hsx, slt_7fe he]
  by_cases hp : 0 < eI
  · simp only [hp, ↓reduceIte, show (2 : Int).toNat = 2 from rfl] at hs1 hs2
    rw [ite_eq_right (by rw [BitVec.lt_def, hs1]; decide),
      roundExact_normal sg (P := 55) (eI - 1078) (by omega) hm1 hm2 (by omega),
      show (eI - 1078 + ((55 : Nat) : Int) + 1022).toNat = (eI - 1).toNat by omega,
      show 55 - 52 = 3 from rfl]
    have hr := shiftRightRNE_normal_bounds (P := 55) (by omega) hm1 hm2
    rw [show 55 - 52 = 3 from rfl] at hr
    by_cases hinf : 2046 < eI
    · rw [decide_eq_true hinf, ite_eq_left rfl, ite_eq_left (by omega), signBit_or_infRep]
    · rw [decide_eq_false hinf, ite_eq_right (by simp)]
      have hsig := hrs 2 (by omega) (by omega) hs1 hs2
      rw [show (2 : Nat) + 1 = 3 from rfl] at hsig
      have hexp := exponentBits_toNat he hp (by omega)
      have hsum : roundedSig e Q R + exponentBits e =
          BitVec.ofNat 64 ((eI - 1).toNat * 2 ^ 52 + shiftRightRNE (2 * Q.toNat + st) 3) := by
        apply BitVec.eq_of_toNat_eq
        rw [BitVec.toNat_add, hsig, hexp, BitVec.toNat_ofNat]
        simp only [Nat.reducePow] at hr ⊢
        omega
      rw [hsum, ofNat_or_signBit sg (by simp only [Nat.reducePow] at hr ⊢; omega)]
      by_cases hc : 2047 * 2 ^ 52 ≤ (eI - 1).toNat * 2 ^ 52 + shiftRightRNE (2 * Q.toNat + st) 3
      · rw [ite_eq_left hc]
        have hv : (eI - 1).toNat * 2 ^ 52 + shiftRightRNE (2 * Q.toNat + st) 3 = 2047 * 2 ^ 52 := by
          simp only [Nat.reducePow] at hr hc ⊢; omega
        rw [hv]; rfl
      · rw [ite_eq_right hc]
  · simp only [hp, ↓reduceIte] at hs1 hs2
    rw [roundExact_subnormal sg hm1 hm2 (by omega)]
    by_cases hbig : 63 < (3 - eI).toNat
    · rw [ite_eq_left (by rw [BitVec.lt_def, hs1]; simpa using hbig),
        shiftRightRNE_small (by omega) (Nat.lt_of_lt_of_le hm2
          (Nat.pow_le_pow_right (by decide) (by omega))), Nat.add_zero]
    · rw [ite_eq_right (by rw [BitVec.lt_def, hs1]; simpa using hbig),
        decide_eq_false (by omega), ite_eq_right (by simp)]
      have hsig := hrs (3 - eI).toNat (by omega) (by omega) hs1 hs2
      rw [show (3 - eI).toNat + 1 = (4 - eI).toNat by omega] at hsig
      have hexp : exponentBits e = 0#64 := by
        unfold exponentBits
        rw [hsx]
        have : (0#64).slt e = false := by
          apply Bool.eq_false_iff.2; intro h
          have := BitVec.slt_iff_toInt_lt.1 h
          rw [he, BitVec.toInt_zero] at this; omega
        simp only [this, Bool.false_eq_true, ↓reduceIte]
      have hr := shiftRightRNE_le (2 * Q.toNat + st) (4 - eI).toNat
      have hdv : (2 * Q.toNat + st) / 2 ^ (4 - eI).toNat < 2 ^ 52 := by
        apply (Nat.div_lt_iff_lt_mul (Nat.two_pow_pos _)).2
        calc 2 * Q.toNat + st < 2 ^ 56 := hm2
          _ = 2 ^ 52 * 2 ^ 4 := by decide
          _ ≤ 2 ^ 52 * 2 ^ (4 - eI).toNat :=
            Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by decide) (by omega))
      have hsum : roundedSig e Q R + exponentBits e =
          BitVec.ofNat 64 (shiftRightRNE (2 * Q.toNat + st) (4 - eI).toNat) := by
        apply BitVec.eq_of_toNat_eq
        rw [hexp, BitVec.add_zero, hsig, BitVec.toNat_ofNat, Nat.mod_eq_of_lt]
        simp only [Nat.reducePow] at hdv ⊢; omega
      rw [hsum, ofNat_or_signBit sg (by simp only [Nat.reducePow] at hdv ⊢; omega)]

end Builtins.Float.Divdf3
