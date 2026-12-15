import Builtins.Float.Fma.Sum
import Builtins.Float.Fma.Mul
import Builtins.Float.Fma.Align

/-!
# `fma`, layer 2: finite operands

`fma_main_eq`: on finite operands (`x`, `y` nonzero, `z` any, unpacked to significands and
biased exponents, `1` for a subnormal or zero), `fmaMain` is `fmaModel`, the binary64
rounding of the exact `x·y + z` (an exact zero sum to `+0`; for `z = ±0`, the product
alone, as `Binary64.fma` gives it).

* the product `p = m_x·m_y·2^19` (`fma_mul_eq`), `q = m_z·2^72`;
* the operand with the smaller exponent is the shifted one (`Builtins/Float/Fma/Align.lean`),
  `fma_sum_eq` rounds `±p ± q` with it at its exponent, and `fma_jam_round` turns that into
  the rounding of the exact sum, its condition met as `fma_main_eq`'s proof says (bits are
  lost only past the trailing zeros of `p` or `q`, and then the other operand is large, or
  the exponents are those of subnormals);
* `fma_model_eq`: the exact sum at any exponent below both operands' is the model's
  (`roundExact_mul_pow`).
-/

namespace Builtins.Float.Fma

open Ieee754
open Ieee754.Binary64 (signed roundExact_mul_pow)
open Builtins.Float.Muldf3 (shl shr)
open Builtins.Float.Fmaf (fmafJamN fmafJamN_exact fmafJamN_lossy fmafJamN_le fmaf_mod_pow_mul)

/-- The model on finite operands: the product's significand `P` and exponent `eP` (sign
`sp`), `z`'s significand `mc` and exponent `eC` (sign `sc`; `mc = 0` for `z = ±0`). As
`Binary64.fma` computes it (`fma_model_fma`, `Builtins/Float/Fma/Math.lean`). -/
def fmaModel (sp : Bool) (P : Nat) (eP : Int) (sc : Bool) (mc : Nat) (eC : Int) : Binary64.Bits :=
  if mc = 0 then Binary64.roundExact sp P eP
  else
    let e := min eP eC
    let z := signed sp (P * 2 ^ (eP - e).toNat) + signed sc (mc * 2 ^ (eC - e).toNat)
    if z = 0 then Binary64.zeroBits false else Binary64.roundExact (decide (z < 0)) z.natAbs e

/-! ## The exact sum at a lower exponent -/

theorem fma_signed_mul (σ : Bool) (n m : Nat) : signed σ (n * m) = signed σ n * (m : Int) := by
  cases σ <;> simp [signed, Int.neg_mul]

/-- The rounding of `±n·2^j` at `e - j` is that of `±n` at `e`. -/
theorem fma_round_scaled (z : Int) (j : Nat) (e : Int) :
    (z * ((2 ^ j : Nat) : Int) = 0 ↔ z = 0) ∧
    Binary64.roundExact (decide (z * ((2 ^ j : Nat) : Int) < 0)) (z * ((2 ^ j : Nat) : Int)).natAbs
        (e - j) =
      Binary64.roundExact (decide (z < 0)) z.natAbs e := by
  have ht : (0 : Int) < ((2 ^ j : Nat) : Int) := by have := Nat.two_pow_pos j; omega
  have hsign : decide (z * ((2 ^ j : Nat) : Int) < 0) = decide (z < 0) := by
    simp only [decide_eq_decide]
    constructor
    · intro h
      by_cases hn : z < 0
      · exact hn
      · exact absurd h (Int.not_lt.mpr (Int.mul_nonneg (by omega) (by omega)))
    · intro h; exact Int.mul_neg_of_neg_of_pos h ht
  refine ⟨⟨fun h => ?_, fun h => by rw [h, Int.zero_mul]⟩, ?_⟩
  · rcases Int.mul_eq_zero.mp h with h | h
    · exact h
    · omega
  · rw [hsign, Int.natAbs_mul, Int.natAbs_natCast, roundExact_mul_pow]

/-- The exact sum `V` at an exponent `E` at most both operands' rounds as the model. -/
theorem fma_model_eq (sp sc : Bool) (P mc : Nat) (eP eC E : Int) (hP : 1 ≤ P)
    (hE1 : E ≤ eP) (hE2 : E ≤ eC) :
    (if signed sp (P * 2 ^ (eP - E).toNat) + signed sc (mc * 2 ^ (eC - E).toNat) = 0 then 0#64
     else Binary64.roundExact
        (decide (signed sp (P * 2 ^ (eP - E).toNat) + signed sc (mc * 2 ^ (eC - E).toNat) < 0))
        (signed sp (P * 2 ^ (eP - E).toNat) + signed sc (mc * 2 ^ (eC - E).toNat)).natAbs E) =
    fmaModel sp P eP sc mc eC := by
  unfold fmaModel
  by_cases hc : mc = 0
  · subst hc
    simp only [Nat.zero_mul, ↓reduceIte]
    have h0 : signed sc 0 = 0 := by cases sc <;> rfl
    rw [h0, Int.add_zero, fma_signed_mul]
    have hne : signed sp P ≠ 0 := by cases sp <;> simp [signed] <;> omega
    obtain ⟨hz, hr⟩ := fma_round_scaled (signed sp P) (eP - E).toNat eP
    rw [show eP - (((eP - E).toNat : Nat) : Int) = E by omega] at hr
    rw [ite_eq_right (fun h => hne (hz.1 h)), hr, fma_signed_natAbs, fma_signed_neg sp (by omega)]
  · rw [ite_eq_right hc]
    simp only
    -- `V = z·2^(e0 - E)`
    have hj1 : (eP - E).toNat = (eP - min eP eC).toNat + (min eP eC - E).toNat := by omega
    have hj2 : (eC - E).toNat = (eC - min eP eC).toNat + (min eP eC - E).toNat := by omega
    rw [hj1, hj2, Nat.pow_add, Nat.pow_add, ← Nat.mul_assoc, ← Nat.mul_assoc, fma_signed_mul,
      fma_signed_mul (σ := sc), ← Int.add_mul]
    generalize signed sp (P * 2 ^ (eP - min eP eC).toNat) +
      signed sc (mc * 2 ^ (eC - min eP eC).toNat) = z
    obtain ⟨hz, hr⟩ := fma_round_scaled z (min eP eC - E).toNat (min eP eC)
    by_cases h0 : z = 0
    · rw [ite_eq_left (hz.2 h0), ite_eq_left h0]
      rfl
    · rw [show min eP eC - (((min eP eC - E).toNat : Nat) : Int) = E by omega] at hr
      rw [ite_eq_right (fun h => h0 (hz.1 h)), ite_eq_right h0, hr]

/-! ## The main path -/

/-- A jam of a value below `2^125` stays below it. -/
theorem fma_jamN_lt {v k : Nat} (hv : v < 2 ^ 125) : fmafJamN v k < 2 ^ 125 := by
  by_cases hl : v % 2 ^ k = 0
  · have h := fmafJamN_exact hl
    have : fmafJamN v k ≤ fmafJamN v k * 2 ^ k := Nat.le_mul_of_pos_right _ (Nat.two_pow_pos k)
    omega
  · obtain ⟨-, -, -, -, h⟩ := fmafJamN_lossy hl
    have hk : 1 ≤ k := by
      rcases Nat.eq_zero_or_pos k with h0 | h0
      · subst h0; exact absurd (Nat.mod_one v) hl
      · exact h0
    have : v / 2 ^ k ≤ v / 2 :=
      Nat.div_le_div_left (Nat.le_trans (by decide) (Nat.pow_le_pow_right (by decide) hk)) (by decide)
    omega

/-- `z` shifted (by `d ≥ 0`): the rounded sum with the sticky shift is the model's. -/
theorem fma_q_finish (sp sc : Bool) (Ma Mb Mc Ea Eb Ec d : Nat) (hMa1 : 1 ≤ Ma) (hMb1 : 1 ≤ Mb)
    (hMc : Mc < 2 ^ 53) (_hEa1 : 1 ≤ Ea) (_hEb1 : 1 ≤ Eb)
    (hna : Ma < 2 ^ 52 → Ea = 1) (hnb : Mb < 2 ^ 52 → Eb = 1)
    (hd : (d : Int) = (Ea : Int) + Eb - Ec - 1022) :
    (if signed sp (Ma * Mb * 2 ^ 19) + signed sc (fmafJamN (Mc * 2 ^ 72) d) = 0 then 0#64
     else Binary64.roundExact
        (decide (signed sp (Ma * Mb * 2 ^ 19) + signed sc (fmafJamN (Mc * 2 ^ 72) d) < 0))
        (signed sp (Ma * Mb * 2 ^ 19) + signed sc (fmafJamN (Mc * 2 ^ 72) d)).natAbs
        (((Ec : Int) + d) - 1147)) =
      fmaModel sp (Ma * Mb) ((Ea : Int) + Eb - 2150) sc Mc ((Ec : Int) - 1075) := by
  have hP1 : 1 ≤ Ma * Mb := Nat.one_le_iff_ne_zero.mpr (Nat.mul_ne_zero (by omega) (by omega))
  obtain ⟨hz, hr⟩ := fma_jam_round sp sc (Ma * Mb * 2 ^ 19) (Mc * 2 ^ 72) d
    ((Ec : Int) + d - 1147)
    (by rw [Nat.mul_mod, show 2 ^ 19 % 2 = 0 by decide, Nat.mul_zero, Nat.zero_mod])
    (by
      intro hl
      have hk72 : 72 < d := by
        rcases Nat.lt_or_ge 72 d with h | h
        · exact h
        · exact absurd (fmaf_mod_pow_mul h) hl
      have hJ := @fmafJamN_le (Mc * 2 ^ 72) d
      have : Mc * 2 ^ 72 / 2 ^ d < 2 ^ 52 := by
        rw [Nat.div_lt_iff_lt_mul (Nat.two_pow_pos _)]
        calc Mc * 2 ^ 72 < 2 ^ 53 * 2 ^ 72 := Nat.mul_lt_mul_of_pos_right hMc (Nat.two_pow_pos _)
          _ = 2 ^ 52 * 2 ^ 73 := by simp only [← Nat.pow_add]
          _ ≤ 2 ^ 52 * 2 ^ d := Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by decide) (by omega))
      by_cases hsub : Ma < 2 ^ 52 ∧ Mb < 2 ^ 52
      · right; have := hna hsub.1; have := hnb hsub.2; omega
      · left
        have : 2 ^ 52 ≤ Ma * Mb := by
          by_cases ha : Ma < 2 ^ 52
          · have hb : ¬ Mb < 2 ^ 52 := fun hb => hsub ⟨ha, hb⟩
            exact Nat.le_trans (Nat.not_lt.mp hb) (Nat.le_mul_of_pos_left _ (by omega))
          · exact Nat.le_trans (Nat.not_lt.mp ha) (Nat.le_mul_of_pos_right _ (by omega))
        have : 2 ^ 52 * 2 ^ 19 ≤ Ma * Mb * 2 ^ 19 := Nat.mul_le_mul_right _ this
        omega)
  have hE : ((Ec : Int) + d - 1147) - (d : Int) = (Ec : Int) - 1147 := by omega
  rw [hE] at hr
  have hV : signed sp (Ma * Mb * 2 ^ 19 * 2 ^ d) + signed sc (Mc * 2 ^ 72) =
      signed sp (Ma * Mb * 2 ^ (((Ea : Int) + Eb - 2150) - ((Ec : Int) - 1147)).toNat) +
        signed sc (Mc * 2 ^ (((Ec : Int) - 1075) - ((Ec : Int) - 1147)).toNat) := by
    rw [Nat.mul_assoc (Ma * Mb), ← Nat.pow_add,
      show (((Ea : Int) + Eb - 2150) - ((Ec : Int) - 1147)).toNat = 19 + d by omega,
      show (((Ec : Int) - 1075) - ((Ec : Int) - 1147)).toNat = 72 by omega]
  rw [hV] at hz hr
  rw [← fma_model_eq sp sc (Ma * Mb) Mc _ _ ((Ec : Int) - 1147) hP1 (by omega) (by omega)]
  by_cases h0 : signed sp (Ma * Mb * 2 ^ 19) + signed sc (fmafJamN (Mc * 2 ^ 72) d) = 0
  · rw [ite_eq_left h0, ite_eq_left (hz.1 h0)]
  · rw [ite_eq_right h0, ite_eq_right (fun h => h0 (hz.2 h)), hr h0]

/-- The product shifted (by `k ≥ 1`): the rounded sum with the sticky shift is the model's. -/
theorem fma_p_finish (sp sc : Bool) (Ma Mb Mc Ea Eb Ec k : Nat) (hMa1 : 1 ≤ Ma) (hMb1 : 1 ≤ Mb)
    (hMa2 : Ma < 2 ^ 53) (hMb2 : Mb < 2 ^ 53) (_hEc1 : 1 ≤ Ec)
    (hnc : Mc < 2 ^ 52 → Ec = 1) (hk : (k : Int) = (Ec : Int) + 1022 - Ea - Eb) :
    (if signed sp (fmafJamN (Ma * Mb * 2 ^ 19) k) + signed sc (Mc * 2 ^ 72) = 0 then 0#64
     else Binary64.roundExact
        (decide (signed sp (fmafJamN (Ma * Mb * 2 ^ 19) k) + signed sc (Mc * 2 ^ 72) < 0))
        (signed sp (fmafJamN (Ma * Mb * 2 ^ 19) k) + signed sc (Mc * 2 ^ 72)).natAbs
        ((Ec : Int) - 1147)) =
      fmaModel sp (Ma * Mb) ((Ea : Int) + Eb - 2150) sc Mc ((Ec : Int) - 1075) := by
  have hP1 : 1 ≤ Ma * Mb := Nat.one_le_iff_ne_zero.mpr (Nat.mul_ne_zero (by omega) (by omega))
  have hP2 : Ma * Mb * 2 ^ 19 < 2 ^ 125 := by
    calc Ma * Mb * 2 ^ 19 < 2 ^ 53 * 2 ^ 53 * 2 ^ 19 :=
          Nat.mul_lt_mul_of_pos_right (Nat.mul_lt_mul_of_lt_of_lt hMa2 hMb2) (Nat.two_pow_pos _)
      _ = 2 ^ 125 := by rw [← Nat.pow_add, ← Nat.pow_add]
  obtain ⟨hz, hr⟩ := fma_jam_round sc sp (Mc * 2 ^ 72) (Ma * Mb * 2 ^ 19) k ((Ec : Int) - 1147)
    (by rw [Nat.mul_mod, show 2 ^ 72 % 2 = 0 by decide, Nat.mul_zero, Nat.zero_mod])
    (by
      intro hl
      have hk19 : 19 < k := by
        rcases Nat.lt_or_ge 19 k with h | h
        · exact h
        · exact absurd (fmaf_mod_pow_mul h) hl
      have hJ := @fmafJamN_le (Ma * Mb * 2 ^ 19) k
      have : Ma * Mb * 2 ^ 19 / 2 ^ k < 2 ^ 105 := by
        rw [Nat.div_lt_iff_lt_mul (Nat.two_pow_pos _)]
        calc Ma * Mb * 2 ^ 19 < 2 ^ 125 := hP2
          _ = 2 ^ 105 * 2 ^ 20 := by rw [← Nat.pow_add]
          _ ≤ 2 ^ 105 * 2 ^ k := Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by decide) (by omega))
      by_cases hsub : Mc < 2 ^ 52
      · right; have := hnc hsub; omega
      · left
        have : 2 ^ 52 * 2 ^ 72 ≤ Mc * 2 ^ 72 := Nat.mul_le_mul_right _ (Nat.not_lt.mp hsub)
        omega)
  have hE : ((Ec : Int) - 1147) - (k : Int) = (Ea : Int) + Eb - 2169 := by omega
  rw [hE] at hr
  have hV : signed sc (Mc * 2 ^ 72 * 2 ^ k) + signed sp (Ma * Mb * 2 ^ 19) =
      signed sp (Ma * Mb * 2 ^ (((Ea : Int) + Eb - 2150) - ((Ea : Int) + Eb - 2169)).toNat) +
        signed sc (Mc * 2 ^ (((Ec : Int) - 1075) - ((Ea : Int) + Eb - 2169)).toNat) := by
    rw [Nat.mul_assoc Mc, ← Nat.pow_add, Int.add_comm,
      show (((Ea : Int) + Eb - 2150) - ((Ea : Int) + Eb - 2169)).toNat = 19 by omega,
      show (((Ec : Int) - 1075) - ((Ea : Int) + Eb - 2169)).toNat = 72 + k by omega]
  have hS : signed sp (fmafJamN (Ma * Mb * 2 ^ 19) k) + signed sc (Mc * 2 ^ 72) =
      signed sc (Mc * 2 ^ 72) + signed sp (fmafJamN (Ma * Mb * 2 ^ 19) k) := Int.add_comm _ _
  rw [hV] at hz hr
  rw [← fma_model_eq sp sc (Ma * Mb) Mc _ _ ((Ea : Int) + Eb - 2169) hP1 (by omega) (by omega), hS]
  by_cases h0 : signed sc (Mc * 2 ^ 72) + signed sp (fmafJamN (Ma * Mb * 2 ^ 19) k) = 0
  · rw [ite_eq_left h0, ite_eq_left (hz.1 h0)]
  · rw [ite_eq_right h0, ite_eq_right (fun h => h0 (hz.2 h)), hr h0]

/-- The exponent after the shift of `z`, `ec + d = ea + eb - 1022`, is small. -/
theorem fma_e_bounds {e : BitVec 64} {Ea Eb Ec d : Nat} (hed : e.toInt = (Ec : Int) + d)
    (hdI : (d : Int) = (Ea : Int) + Eb - Ec - 1022) (hEa2 : Ea ≤ 2046) (hEb2 : Eb ≤ 2046) :
    -3400 ≤ e.toInt ∧ e.toInt ≤ 3400 := by
  omega

/-- The exponent facts of the branch `d = D - 1022 ≥ 0`. -/
theorem fma_d_facts (D e : BitVec 64) (Ea Eb Ec : Nat) (hEa2 : Ea ≤ 2046) (hEb2 : Eb ≤ 2046)
    (hEc1 : 1 ≤ Ec) (hEc2 : Ec ≤ 2046) (hD : D.toInt = (Ea : Int) + Eb - Ec)
    (he : e.toNat = Ec) (hdn : (0x3fd#64).slt D = true) :
    D.toNat = (D.toInt.toNat - 1022) + 1022 ∧
    (e + (D + 0xfffffffffffffc02#64)).toInt = (Ec : Int) + (D.toInt.toNat - 1022 : Nat) ∧
    ((D.toInt.toNat - 1022 : Nat) : Int) = (Ea : Int) + Eb - Ec - 1022 ∧
    (D < 0x43e#64 ↔ D.toInt.toNat - 1022 < 64) ∧ D.toInt.toNat - 1022 < 2 ^ 62 := by
  have hd0 : 1022 ≤ D.toInt := by
    have := BitVec.slt_iff_toInt_lt.mp hdn
    rw [show (0x3fd#64).toInt = 1021 from rfl] at this
    omega
  have hDn : D.toNat = D.toInt.toNat := by
    have := BitVec.toInt_eq_toNat_cond D
    split at this <;> omega
  have hen : (e.toInt : Int) = Ec := by
    rw [BitVec.toInt_eq_toNat_cond]; split <;> omega
  have hc : (0xfffffffffffffc02#64).toInt = -1022 := rfl
  have h1 : (D + 0xfffffffffffffc02#64).toInt = (D.toInt.toNat - 1022 : Nat) := by
    rw [Muldf3.toInt_add_const rfl _ (by omega) (by omega) (by rw [hc]; omega)
      (by rw [hc]; omega), hc]
    omega
  refine ⟨by omega, ?_, by omega, ?_, by omega⟩
  · rw [Muldf3.toInt_add_eq hen h1 (by omega) (by omega) (by omega) (by omega) rfl]
  · rw [BitVec.lt_def]; simp only [BitVec.toNat_ofNat]; omega

/-- The exponent facts of the branch `k = 1022 - D ≥ 1`. -/
theorem fma_k_facts (D : BitVec 64) (Ea Eb Ec : Nat) (hEa1 : 1 ≤ Ea) (hEa2 : Ea ≤ 2046)
    (hEb1 : 1 ≤ Eb) (hEb2 : Eb ≤ 2046) (hEc1 : 1 ≤ Ec) (hEc2 : Ec ≤ 2046)
    (hD : D.toInt = (Ea : Int) + Eb - Ec) (hdn : ¬ (0x3fd#64).slt D = true) :
    (0x3fe#64 - D).toNat = (1022 - D.toInt).toNat ∧ 1 ≤ (1022 - D.toInt).toNat ∧
    ((1022 - D.toInt).toNat : Int) = (Ec : Int) + 1022 - Ea - Eb ∧
    (0x3fe#64 - D < 0x40#64 ↔ (1022 - D.toInt).toNat < 64) ∧
    (64 ≤ (1022 - D.toInt).toNat → (0x3be#64 - D).toNat = (1022 - D.toInt).toNat - 64) := by
  have hd0 : D.toInt ≤ 1021 := by
    rw [BitVec.slt_iff_toInt_lt, show (0x3fd#64).toInt = 1021 from rfl] at hdn
    omega
  have hc := BitVec.toInt_eq_toNat_cond D
  have hK : (0x3fe#64 - D).toNat = (1022 - D.toInt).toNat := by
    rw [BitVec.toNat_sub]; simp only [BitVec.toNat_ofNat]
    split at hc <;> omega
  refine ⟨hK, by omega, by omega, ?_, fun h => ?_⟩
  · rw [BitVec.lt_def, hK]; simp only [BitVec.toNat_ofNat] <;> omega
  · rw [BitVec.toNat_sub]; simp only [BitVec.toNat_ofNat]
    split at hc <;> omega

theorem fma_ph_lt {ph pl : BitVec 64} {P : Nat} (h : ph.toNat * 2 ^ 64 + pl.toNat = P)
    (hP : P < 2 ^ 125) : ph.toNat < 2 ^ 63 := by
  have := pl.isLt; omega

/-- **The main path.** On finite operands (`x`, `y` nonzero), `fmaMain` of the unpacked
significands and biased exponents is the model's rounding of `x·y + z`. -/
theorem fma_main_eq (ma mb mc D e : BitVec 64) (sp sc : Bool) (Ma Mb Mc Ea Eb Ec : Nat)
    (hma : ma.toNat = Ma) (hmb : mb.toNat = Mb) (hmc : mc.toNat = Mc)
    (hMa1 : 1 ≤ Ma) (hMa2 : Ma < 2 ^ 53) (hMb1 : 1 ≤ Mb) (hMb2 : Mb < 2 ^ 53) (hMc : Mc < 2 ^ 53)
    (hEa1 : 1 ≤ Ea) (hEa2 : Ea ≤ 2046) (hEb1 : 1 ≤ Eb) (hEb2 : Eb ≤ 2046)
    (hEc1 : 1 ≤ Ec) (hEc2 : Ec ≤ 2046)
    (hna : Ma < 2 ^ 52 → Ea = 1) (hnb : Mb < 2 ^ 52 → Eb = 1) (hnc : Mc < 2 ^ 52 → Ec = 1)
    (hD : D.toInt = (Ea : Int) + Eb - Ec) (he : e.toNat = Ec) :
    fmaMain ma mb mc D e (fmaSgWord sp sc) =
      fmaModel sp (Ma * Mb) ((Ea : Int) + Eb - 2150) sc Mc ((Ec : Int) - 1075) := by
  unfold fmaMain fmaAlign fmaAlignQ fmaAlignP
  dsimp only
  -- the product `p` and `q`
  have hmul := fma_mul_eq ma mb (by rw [hma]; exact hMa2) (by rw [hmb]; exact hMb2)
  rw [hma, hmb] at hmul
  generalize ((ma <<< 42 >>> 32 * mb >>> 23 + ma >>> 22 * mb <<< 41 >>> 32 +
          (ma <<< 42 >>> 32 * mb <<< 41 >>> 32) >>> 32) >>> 32 + ma >>> 22 * mb >>> 23) = ph
    at hmul ⊢
  generalize ((ma <<< 42 >>> 32 * mb >>> 23 + ma >>> 22 * mb <<< 41 >>> 32 +
          (ma <<< 42 >>> 32 * mb <<< 41 >>> 32) >>> 32) <<< 32 |||
        (ma <<< 42 >>> 32 * mb <<< 41 >>> 32) <<< 32 >>> 32) = pl at hmul ⊢
  have hPlt : Ma * Mb * 2 ^ 19 < 2 ^ 125 := by
    calc Ma * Mb * 2 ^ 19 < 2 ^ 53 * 2 ^ 53 * 2 ^ 19 :=
          Nat.mul_lt_mul_of_pos_right (Nat.mul_lt_mul_of_lt_of_lt hMa2 hMb2) (Nat.two_pow_pos _)
      _ = 2 ^ 125 := by simp only [← Nat.pow_add]
  have hph := fma_ph_lt hmul hPlt
  have hQlt : Mc * 2 ^ 72 < 2 ^ 125 := by
    calc Mc * 2 ^ 72 < 2 ^ 53 * 2 ^ 72 := Nat.mul_lt_mul_of_pos_right hMc (Nat.two_pow_pos _)
      _ = 2 ^ 125 := by simp only [← Nat.pow_add]
  have h8 : (mc <<< 8).toNat = Mc * 2 ^ 8 := by
    rw [BitVec.toNat_shiftLeft, Nat.shiftLeft_eq, hmc]
    exact Nat.mod_eq_of_lt (Nat.lt_of_lt_of_le (Nat.mul_lt_mul_of_pos_right hMc (Nat.two_pow_pos 8))
      (by simp only [← Nat.pow_add]; exact Nat.pow_le_pow_right (by decide) (by decide)))
  have hqh : (mc <<< 8).toNat * 2 ^ 64 + (0#64).toNat = Mc * 2 ^ 72 := by
    rw [h8, show (0#64).toNat = 0 from rfl, Nat.add_zero, Nat.mul_assoc, ← Nat.pow_add]
  have hen : (e.toInt : Int) = Ec := by
    rw [BitVec.toInt_eq_toNat_cond]; split <;> omega
  by_cases hdn : (0x3fd#64).slt D
  · -- `d ≥ 0`: `q` is shifted
    rw [ite_eq_left hdn]
    obtain ⟨hDd, hed, hdI, hlt, hd62⟩ := fma_d_facts D e Ea Eb Ec hEa2 hEb2 hEc1 hEc2 hD he hdn
    generalize D.toInt.toNat - 1022 = d at hDd hed hdI hlt hd62
    obtain ⟨heb1, heb2⟩ := fma_e_bounds hed hdI hEa2 hEb2
    by_cases hs : D < 0x43e#64
    · rw [ite_eq_left hs]
      have hq := fma_align_qs mc D (by rw [hmc]; exact hMc) d hDd (hlt.1 hs)
      rw [hmc] at hq
      rw [fma_sum_eq _ _ _ _ _ sp sc _ _ hmul hq hPlt (fma_jamN_lt hQlt) heb1 heb2, hed]
      exact fma_q_finish sp sc Ma Mb Mc Ea Eb Ec d hMa1 hMb1 hMc hEa1 hEb1 hna hnb hdI
    · rw [ite_eq_right hs]
      have hq := fma_align_qb mc D (by rw [hmc]; exact hMc) d hDd
        (Nat.not_lt.mp (fun h => hs (hlt.2 h))) hd62
      rw [hmc] at hq
      rw [fma_sum_eq _ _ _ _ _ sp sc _ _ hmul hq hPlt (fma_jamN_lt hQlt) heb1 heb2, hed]
      exact fma_q_finish sp sc Ma Mb Mc Ea Eb Ec d hMa1 hMb1 hMc hEa1 hEb1 hna hnb hdI
  · -- `d < 0`: `p` is shifted by `k = 1022 - D`
    rw [ite_eq_right hdn]
    obtain ⟨hK, hk1, hkI, hlt, hK'⟩ :=
      fma_k_facts D Ea Eb Ec hEa1 hEa2 hEb1 hEb2 hEc1 hEc2 hD hdn
    generalize (1022 - D.toInt).toNat = k at hK hk1 hkI hlt hK'
    have hec1 : -3400 ≤ e.toInt := by rw [hen]; omega
    have hec2 : e.toInt ≤ 3400 := by rw [hen]; omega
    by_cases hs : 0x3fe#64 - D < 0x40#64
    · rw [ite_eq_left hs]
      have hp := fma_align_ps ph pl D hph k hK hk1 (hlt.1 hs)
      rw [hmul] at hp
      rw [fma_sum_eq _ _ _ _ _ sp sc _ _ hp hqh (fma_jamN_lt hPlt) hQlt hec1 hec2, hen]
      exact fma_p_finish sp sc Ma Mb Mc Ea Eb Ec k hMa1 hMb1 hMa2 hMb2 hEc1 hnc hkI
    · rw [ite_eq_right hs]
      have hk64 : 64 ≤ k := Nat.not_lt.mp (fun h => hs (hlt.2 h))
      have hp := fma_align_pb ph pl D hph k (hK' hk64) hk64
      rw [hmul] at hp
      rw [fma_sum_eq _ _ _ _ _ sp sc _ _ hp hqh (fma_jamN_lt hPlt) hQlt hec1 hec2, hen]
      exact fma_p_finish sp sc Ma Mb Mc Ea Eb Ec k hMa1 hMb1 hMa2 hMb2 hEc1 hnc hkI

end Builtins.Float.Fma
