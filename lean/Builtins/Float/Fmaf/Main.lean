import Builtins.Float.Fmaf.Norm
import Builtins.Float.Fmaf.Jam
import Builtins.Float.Muldf3.Math

/-!
# `fmaf`, layer 2: finite operands

`fmaf_main_eq`: on finite operands (`x`, `y` nonzero, `z` any, unpacked to significands and
biased exponents, `1` for a subnormal or zero), `fmafMain` is `fmafModel`, the binary32
rounding of the exact `x·y + z` (an exact zero sum to `+0`; for `z = ±0`, the product
alone, as `Binary32.fma` gives it).

* `fmaf_sum_eq`: `fmafSum p q e` is the rounding of `±p ± q` at the exponent `e`
  (`fmaf_norm_eq`), `0` for an exact zero;
* the operand with the smaller exponent is the shifted one (`fmafJam`); `fmaf_jam_round`
  turns the rounding of the sum with its sticky bit into that of the exact sum, its
  condition met as `fmaf_main_eq`'s proof says (bits are lost only past the trailing zeros
  of `p = m_x·m_y·2^13` or `q = m_z·2^37`, and then the other operand is large, or the
  exponents are those of subnormals);
* `fmaf_model_eq`: the exact sum at any exponent below both operands' is the model's
  (`fmaf_rx_mul_pow`).
-/

namespace Builtins.Float.Fmaf

open Ieee754
open Ieee754.Binary64 (signed)
open Builtins.Float.Muldf3 (shl shr)

/-- The model on finite operands: the product's significand `P` and exponent `eP` (sign
`sp`), `z`'s significand `mc` and exponent `eC` (sign `sc`; `mc = 0` for `z = ±0`). As
`Binary32.fma` computes it (`fmaf_model_fma`, `Builtins/Float/Fmaf/Math.lean`). -/
def fmafModel (sp : Bool) (P : Nat) (eP : Int) (sc : Bool) (mc : Nat) (eC : Int) : Binary32.Bits :=
  if mc = 0 then Binary32.roundExact sp P eP
  else
    let e := min eP eC
    let z := signed sp (P * 2 ^ (eP - e).toNat) + signed sc (mc * 2 ^ (eC - e).toNat)
    if z = 0 then Binary32.zeroBits false else Binary32.roundExact (decide (z < 0)) z.natAbs e

/-! ## The exact sum at a lower exponent -/

theorem fmaf_signed_mul (σ : Bool) (n m : Nat) : signed σ (n * m) = signed σ n * (m : Int) := by
  cases σ <;> simp [signed, Int.neg_mul]

/-- The rounding of `±n·2^j` at `e - j` is that of `±n` at `e`. -/
theorem fmaf_round_scaled (z : Int) (j : Nat) (e : Int) :
    (z * ((2 ^ j : Nat) : Int) = 0 ↔ z = 0) ∧
    Binary32.roundExact (decide (z * ((2 ^ j : Nat) : Int) < 0)) (z * ((2 ^ j : Nat) : Int)).natAbs (e - j) =
      Binary32.roundExact (decide (z < 0)) z.natAbs e := by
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
  · rw [hsign, Int.natAbs_mul, Int.natAbs_natCast, fmaf_rx_mul_pow]

/-- The exact sum `V` at an exponent `E` at most both operands' rounds as the model. -/
theorem fmaf_model_eq (sp sc : Bool) (P mc : Nat) (eP eC E : Int) (hP : 1 ≤ P)
    (hE1 : E ≤ eP) (hE2 : E ≤ eC) :
    (if signed sp (P * 2 ^ (eP - E).toNat) + signed sc (mc * 2 ^ (eC - E).toNat) = 0 then 0#64
     else (Binary32.roundExact
        (decide (signed sp (P * 2 ^ (eP - E).toNat) + signed sc (mc * 2 ^ (eC - E).toNat) < 0))
        (signed sp (P * 2 ^ (eP - E).toNat) + signed sc (mc * 2 ^ (eC - E).toNat)).natAbs E).setWidth 64) =
    (fmafModel sp P eP sc mc eC).setWidth 64 := by
  unfold fmafModel
  by_cases hc : mc = 0
  · subst hc
    simp only [Nat.zero_mul, ↓reduceIte]
    have h0 : signed sc 0 = 0 := by cases sc <;> rfl
    rw [h0, Int.add_zero, fmaf_signed_mul]
    have hne : signed sp P ≠ 0 := by cases sp <;> simp [signed] <;> omega
    obtain ⟨hz, hr⟩ := fmaf_round_scaled (signed sp P) (eP - E).toNat eP
    rw [show eP - (((eP - E).toNat : Nat) : Int) = E by omega] at hr
    rw [ite_eq_right (fun h => hne (hz.1 h)), hr]
    congr 2
    · cases sp <;> simp [signed] <;> omega
    · cases sp <;> simp [signed]
  · rw [ite_eq_right hc]
    simp only
    -- `V = z·2^(e0 - E)`
    have hj1 : (eP - E).toNat = (eP - min eP eC).toNat + (min eP eC - E).toNat := by omega
    have hj2 : (eC - E).toNat = (eC - min eP eC).toNat + (min eP eC - E).toNat := by omega
    rw [hj1, hj2, Nat.pow_add, Nat.pow_add, ← Nat.mul_assoc, ← Nat.mul_assoc, fmaf_signed_mul,
      fmaf_signed_mul (σ := sc), ← Int.add_mul]
    generalize signed sp (P * 2 ^ (eP - min eP eC).toNat) +
      signed sc (mc * 2 ^ (eC - min eP eC).toNat) = z
    obtain ⟨hz, hr⟩ := fmaf_round_scaled z (min eP eC - E).toNat (min eP eC)
    by_cases h0 : z = 0
    · rw [ite_eq_left (hz.2 h0), ite_eq_left h0]
      rfl
    · rw [show min eP eC - (((min eP eC - E).toNat : Nat) : Int) = E by omega] at hr
      rw [ite_eq_right (fun h => h0 (hz.1 h)), ite_eq_right h0, hr]

/-! ## The sum -/

theorem sgBits_eq_iff (a b : Bool) : sgBits a = sgBits b ↔ a = b := by
  cases a <;> cases b <;> decide

/-- `fmafSum`: the rounding of `S = ±p ± q` at the exponent `e`, `0` for `S = 0`. -/
theorem fmaf_sum_eq (p q e : BitVec 64) (sp sc : Bool) (hp : p.toNat < 2 ^ 61) (hq : q.toNat < 2 ^ 61)
    (he1 : -700 ≤ e.toInt) (he2 : e.toInt ≤ 700) :
    fmafSum p q e (sgBits sp) (sgBits sc) =
      if signed sp p.toNat + signed sc q.toNat = 0 then 0#64
      else (Binary32.roundExact (decide (signed sp p.toNat + signed sc q.toNat < 0))
        (signed sp p.toNat + signed sc q.toNat).natAbs e.toInt).setWidth 64 := by
  unfold fmafSum
  by_cases hs : sp = sc
  · subst hs
    rw [ite_eq_left rfl]
    unfold fmafAdd
    have hsum : (q + p).toNat = q.toNat + p.toNat := by rw [BitVec.toNat_add]; omega
    by_cases h0 : q + p = 0#64
    · have : q.toNat + p.toNat = 0 := by rw [← hsum, h0]; rfl
      rw [ite_eq_left h0, ite_eq_left (by cases sp <;> simp [signed] <;> omega)]
    · have hne : q.toNat + p.toNat ≠ 0 := by
        intro h; apply h0; apply BitVec.eq_of_toNat_eq; rw [hsum, h]; rfl
      rw [ite_eq_right h0, ite_eq_right (by cases sp <;> simp [signed] <;> omega),
        fmaf_norm_eq sp _ _ (by omega) (by omega) he1 he2, hsum]
      congr 2
      · cases sp <;> simp [signed] <;> omega
      · cases sp <;> simp [signed] <;> omega
  · rw [ite_eq_right (by rw [sgBits_eq_iff]; exact hs)]
    have hsc : sc = !sp := by cases sp <;> cases sc <;> simp_all
    subst hsc
    unfold fmafSub
    have hd : (p - q).toInt = (p.toNat : Int) - q.toNat := by
      rw [BitVec.toInt_eq_toNat_cond, BitVec.toNat_sub]; split <;> omega
    by_cases hlt : (p - q).slt 0#64
    · have hpq : p.toNat < q.toNat := by
        rw [BitVec.slt_eq_decide, hd] at hlt; simp at hlt; omega
      rw [ite_eq_left hlt]
      have hneg : (-(p - q)).toNat = q.toNat - p.toNat := by
        rw [BitVec.toNat_neg, BitVec.toNat_sub]; omega
      rw [ite_eq_right (by cases sp <;> simp [signed] <;> omega),
        fmaf_norm_eq (!sp) _ _ (by omega) (by omega) he1 he2, hneg]
      congr 2
      · cases sp <;> simp [signed] <;> omega
      · cases sp <;> simp [signed] <;> omega
    · have hpq : q.toNat ≤ p.toNat := by
        rw [BitVec.slt_eq_decide, hd] at hlt; simp at hlt; omega
      rw [ite_eq_right hlt]
      have hsub : (p - q).toNat = p.toNat - q.toNat := by rw [BitVec.toNat_sub]; omega
      by_cases h0 : p - q = 0#64
      · have : p.toNat = q.toNat := by
          have := congrArg BitVec.toNat h0; rw [hsub] at this; simp at this; omega
        rw [ite_eq_left h0, ite_eq_left (by cases sp <;> simp [signed] <;> omega)]
      · have hne : p.toNat ≠ q.toNat := by
          intro h; apply h0; apply BitVec.eq_of_toNat_eq; rw [hsub, h]; simp
        rw [ite_eq_right h0, ite_eq_right (by cases sp <;> simp [signed] <;> omega),
          fmaf_norm_eq sp _ _ (by omega) (by omega) he1 he2, hsub]
        congr 2
        · cases sp <;> simp [signed] <;> omega
        · cases sp <;> simp [signed] <;> omega

/-! ## The main path -/

theorem fmafJamN_lt {v k : Nat} (hv : v < 2 ^ 61) : fmafJamN v k < 2 ^ 61 := by
  by_cases hl : v % 2 ^ k = 0
  · have h := fmafJamN_exact hl
    have : fmafJamN v k ≤ fmafJamN v k * 2 ^ k := Nat.le_mul_of_pos_right _ (Nat.two_pow_pos k)
    omega
  · obtain ⟨-, -, -, -, h⟩ := fmafJamN_lossy hl
    have hk : 1 ≤ k := by
      rcases Nat.eq_zero_or_pos k with h0 | h0
      · subst h0; exact absurd (Nat.mod_one v) hl
      · exact h0
    have : v / 2 ^ k ≤ v / 2 := Nat.div_le_div_left (Nat.le_trans (by decide) (Nat.pow_le_pow_right (by decide) hk)) (by decide)
    omega

theorem fmafJamN_le {v k : Nat} : fmafJamN v k ≤ v / 2 ^ k + 1 := by
  by_cases hl : v % 2 ^ k = 0
  · have h := fmafJamN_exact hl
    have := Nat.div_add_mod v (2 ^ k)
    rw [hl, Nat.add_zero] at this
    have : fmafJamN v k = v / 2 ^ k := by
      apply Nat.eq_of_mul_eq_mul_right (Nat.two_pow_pos k)
      rw [h, Nat.mul_comm]; omega
    omega
  · exact (fmafJamN_lossy hl).2.2.2.2

/-- No bit of `m·2^t` is lost by a shift up to `t`. -/
theorem fmaf_mod_pow_mul {m t k : Nat} (hk : k ≤ t) : (m * 2 ^ t) % 2 ^ k = 0 := by
  rw [show t = (t - k) + k by omega, Nat.pow_add, ← Nat.mul_assoc]
  exact Nat.mul_mod_left _ _

theorem fmaf_toInt_ofNat {n : Nat} (h : n < 2 ^ 63) : (BitVec.ofNat 64 n).toInt = n := by
  rw [BitVec.toInt_eq_toNat_cond]
  simp only [BitVec.toNat_ofNat]
  rw [Nat.mod_eq_of_lt (by omega)]
  split <;> omega

/-- **The main path.** On finite operands (`x`, `y` nonzero), `fmafMain` of the unpacked
significands and biased exponents is the model's rounding of `x·y + z`. -/
theorem fmaf_main_eq (ma mb mc ea eb ec : Nat) (sp sc : Bool)
    (hma1 : 1 ≤ ma) (hma2 : ma < 2 ^ 24) (hmb1 : 1 ≤ mb) (hmb2 : mb < 2 ^ 24) (hmc : mc < 2 ^ 24)
    (hea1 : 1 ≤ ea) (hea2 : ea ≤ 254) (heb1 : 1 ≤ eb) (heb2 : eb ≤ 254)
    (hec1 : 1 ≤ ec) (hec2 : ec ≤ 254)
    (hna : ma < 2 ^ 23 → ea = 1) (hnb : mb < 2 ^ 23 → eb = 1) (hnc : mc < 2 ^ 23 → ec = 1) :
    fmafMain (BitVec.ofNat 64 ma) (BitVec.ofNat 64 mb) (BitVec.ofNat 64 mc) (sgBits sp) (sgBits sc)
        (BitVec.ofNat 64 ec) (BitVec.ofNat 64 eb) (BitVec.ofNat 64 ea) =
      (fmafModel sp (ma * mb) ((ea : Int) + eb - 300) sc mc ((ec : Int) - 150)).setWidth 64 := by
  unfold fmafMain
  -- the operands and their exponents
  have hP1 : 1 ≤ ma * mb := Nat.one_le_iff_ne_zero.mpr (Nat.mul_ne_zero (by omega) (by omega))
  have hP2 : ma * mb < 2 ^ 48 := by
    calc ma * mb < 2 ^ 24 * 2 ^ 24 := Nat.mul_lt_mul_of_lt_of_lt hma2 hmb2
      _ = 2 ^ 48 := by rw [← Nat.pow_add]
  have hp : ((BitVec.ofNat 64 mb * BitVec.ofNat 64 ma) <<< 13).toNat = ma * mb * 2 ^ 13 := by
    rw [BitVec.toNat_shiftLeft, BitVec.toNat_mul, BitVec.toNat_ofNat, BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt (show mb < 2 ^ 64 by omega), Nat.mod_eq_of_lt (show ma < 2 ^ 64 by omega),
      Nat.mul_comm mb ma, Nat.mod_eq_of_lt (show ma * mb < 2 ^ 64 by omega), Nat.shiftLeft_eq,
      Nat.mod_eq_of_lt (by omega)]
  have hq : (BitVec.ofNat 64 mc <<< 37).toNat = mc * 2 ^ 37 := by
    rw [BitVec.toNat_shiftLeft, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (show mc < 2 ^ 64 by omega),
      Nat.shiftLeft_eq, Nat.mod_eq_of_lt (by omega)]
  have hpe : (BitVec.ofNat 64 eb + BitVec.ofNat 64 ea + 0xfffffffffffffec7#64).toInt =
      (ea : Int) + eb - 313 := by
    have h1 : (BitVec.ofNat 64 eb + BitVec.ofNat 64 ea).toInt = (ea : Int) + eb :=
      Muldf3.toInt_add_eq (fmaf_toInt_ofNat (by omega)) (fmaf_toInt_ofNat (by omega))
        (by omega) (by omega) (by omega) (by omega) (by omega)
    rw [Muldf3.toInt_add_const h1 _ (by omega) (by omega) (by decide) (by decide)]
    rfl
  have hqe : (BitVec.ofNat 64 ec + 0xffffffffffffff45#64).toInt = (ec : Int) - 187 := by
    rw [Muldf3.toInt_add_const (fmaf_toInt_ofNat (by omega)) _ (by omega) (by omega) (by decide)
      (by decide)]
    rfl
  generalize (BitVec.ofNat 64 mb * BitVec.ofNat 64 ma) <<< 13 = p at hp
  generalize BitVec.ofNat 64 mc <<< 37 = q at hq
  generalize BitVec.ofNat 64 eb + BitVec.ofNat 64 ea + 0xfffffffffffffec7#64 = pe at hpe
  generalize BitVec.ofNat 64 ec + 0xffffffffffffff45#64 = qe at hqe
  have hd : (pe - qe).toInt = ((ea : Int) + eb - 313) - ((ec : Int) - 187) :=
    Muldf3.toInt_sub_eq hpe hqe (by omega) (by omega) (by omega) (by omega) rfl
  have hp61 : p.toNat < 2 ^ 61 := by rw [hp]; omega
  have hq61 : q.toNat < 2 ^ 61 := by rw [hq]; omega
  by_cases hdn : (0xffffffffffffffff#64).slt (pe - qe)
  · -- `d ≥ 0`: `q` is shifted
    have hd0 : 0 ≤ (pe - qe).toInt := by
      have := BitVec.slt_iff_toInt_lt.mp hdn
      rw [show (0xffffffffffffffff#64).toInt = -1 from rfl] at this
      omega
    have hdk : (pe - qe).toNat = ((ea : Int) + eb - ec - 126).toNat := by
      have := BitVec.toInt_eq_toNat_cond (pe - qe)
      split at this <;> omega
    rw [ite_eq_left hdn, fmaf_sum_eq p _ pe sp sc hp61
      (by rw [fmaf_jam_toNat q _ (by omega)]; exact fmafJamN_lt hq61) (by omega) (by omega),
      fmaf_jam_toNat q _ (by omega), hdk, hpe]
    generalize hk : ((ea : Int) + eb - ec - 126).toNat = k at *
    obtain ⟨hz, hr⟩ := fmaf_jam_round sp sc p.toNat q.toNat k ((ea : Int) + eb - 313)
      (by rw [hp]; rw [Nat.mul_mod, show 2 ^ 13 % 2 = 0 by decide, Nat.mul_zero, Nat.zero_mod])
      (by
        intro hl
        have hk37 : 37 < k := by
          rcases Nat.lt_or_ge 37 k with h | h
          · exact h
          · exact absurd (by rw [hq]; exact fmaf_mod_pow_mul h) hl
        have hJ := @fmafJamN_le q.toNat k
        have : q.toNat / 2 ^ k < 2 ^ 23 := by
          rw [Nat.div_lt_iff_lt_mul (Nat.two_pow_pos _)]
          calc q.toNat < 2 ^ 61 := hq61
            _ = 2 ^ 23 * 2 ^ 38 := by rw [← Nat.pow_add]
            _ ≤ 2 ^ 23 * 2 ^ k := Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by decide) (by omega))
        by_cases hsub : ma < 2 ^ 23 ∧ mb < 2 ^ 23
        · right; have := hna hsub.1; have := hnb hsub.2; omega
        · left
          have : 2 ^ 23 ≤ ma * mb := by
            by_cases ha : ma < 2 ^ 23
            · have hb : ¬ mb < 2 ^ 23 := fun hb => hsub ⟨ha, hb⟩
              exact Nat.le_trans (Nat.not_lt.mp hb) (Nat.le_mul_of_pos_left _ (by omega))
            · exact Nat.le_trans (Nat.not_lt.mp ha) (Nat.le_mul_of_pos_right _ (by omega))
          rw [hp]
          have : 2 ^ 23 * 2 ^ 13 ≤ ma * mb * 2 ^ 13 := Nat.mul_le_mul_right _ this
          omega)
    -- the exact sum at `qe`, as the model's
    have hE : ((ea : Int) + eb - 313) - (k : Int) = (ec : Int) - 187 := by omega
    rw [hE] at hr
    have hV : signed sp (p.toNat * 2 ^ k) + signed sc q.toNat =
        signed sp (ma * mb * 2 ^ (((ea : Int) + eb - 300) - ((ec : Int) - 187)).toNat) +
          signed sc (mc * 2 ^ (((ec : Int) - 150) - ((ec : Int) - 187)).toNat) := by
      rw [hp, hq, Nat.mul_assoc, ← Nat.pow_add,
        show (((ea : Int) + eb - 300) - ((ec : Int) - 187)).toNat = 13 + k by omega,
        show (((ec : Int) - 150) - ((ec : Int) - 187)).toNat = 37 by omega]
    rw [hV] at hz hr
    rw [← fmaf_model_eq sp sc (ma * mb) mc _ _ ((ec : Int) - 187) hP1 (by omega) (by omega)]
    by_cases h0 : signed sp p.toNat + signed sc (fmafJamN q.toNat k) = 0
    · rw [ite_eq_left h0, ite_eq_left (hz.1 h0)]
    · rw [ite_eq_right h0, ite_eq_right (fun h => h0 (hz.2 h)), hr h0]
  · -- `d < 0`: `p` is shifted
    have hd0 : (pe - qe).toInt < 0 := by
      have h' : ¬ ((0xffffffffffffffff#64).slt (pe - qe) = true) := hdn
      rw [BitVec.slt_iff_toInt_lt, show (0xffffffffffffffff#64).toInt = -1 from rfl] at h'
      omega
    have hdk : (-(pe - qe)).toNat = ((ec : Int) + 126 - ea - eb).toNat := by
      have h1 : ((pe - qe).toNat : Int) = (pe - qe).toInt + 2 ^ 64 := by
        have := BitVec.toInt_eq_toNat_cond (pe - qe)
        split at this <;> omega
      have hn := (pe - qe).isLt
      rw [BitVec.toNat_neg]
      omega
    have hk0 : (0 : Int) ≤ (ec : Int) + 126 - ea - eb := by omega
    rw [ite_eq_right hdn, fmaf_sum_eq _ q qe sp sc
      (by rw [fmaf_jam_toNat p _ (by omega)]; exact fmafJamN_lt hp61) hq61 (by omega) (by omega),
      fmaf_jam_toNat p _ (by omega), hdk, hqe]
    generalize hk : ((ec : Int) + 126 - ea - eb).toNat = k at *
    obtain ⟨hz, hr⟩ := fmaf_jam_round sc sp q.toNat p.toNat k ((ec : Int) - 187)
      (by rw [hq]; rw [Nat.mul_mod, show 2 ^ 37 % 2 = 0 by decide, Nat.mul_zero, Nat.zero_mod])
      (by
        intro hl
        have hk13 : 13 < k := by
          rcases Nat.lt_or_ge 13 k with h | h
          · exact h
          · exact absurd (by rw [hp]; exact fmaf_mod_pow_mul h) hl
        have hJ := @fmafJamN_le p.toNat k
        have : p.toNat / 2 ^ k < 2 ^ 47 := by
          rw [Nat.div_lt_iff_lt_mul (Nat.two_pow_pos _)]
          calc p.toNat < 2 ^ 61 := hp61
            _ = 2 ^ 47 * 2 ^ 14 := by rw [← Nat.pow_add]
            _ ≤ 2 ^ 47 * 2 ^ k := Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by decide) (by omega))
        by_cases hsub : mc < 2 ^ 23
        · right; have := hnc hsub; omega
        · left
          rw [hq]
          have : 2 ^ 23 * 2 ^ 37 ≤ mc * 2 ^ 37 := Nat.mul_le_mul_right _ (Nat.not_lt.mp hsub)
          omega)
    have hE : ((ec : Int) - 187) - (k : Int) = (ea : Int) + eb - 313 := by
      rw [← hk, Int.toNat_of_nonneg hk0]; omega
    rw [hE] at hr
    have hV : signed sc (q.toNat * 2 ^ k) + signed sp p.toNat =
        signed sp (ma * mb * 2 ^ (((ea : Int) + eb - 300) - ((ea : Int) + eb - 313)).toNat) +
          signed sc (mc * 2 ^ (((ec : Int) - 150) - ((ea : Int) + eb - 313)).toNat) := by
      rw [hp, hq, Nat.mul_assoc, ← Nat.pow_add, Int.add_comm,
        show (((ea : Int) + eb - 300) - ((ea : Int) + eb - 313)).toNat = 13 by omega,
        show (((ec : Int) - 150) - ((ea : Int) + eb - 313)).toNat = 37 + k by omega]
    have hS : signed sp (fmafJamN p.toNat k) + signed sc q.toNat =
        signed sc q.toNat + signed sp (fmafJamN p.toNat k) := Int.add_comm _ _
    rw [hV] at hz hr
    rw [← fmaf_model_eq sp sc (ma * mb) mc _ _ ((ea : Int) + eb - 313) hP1 (by omega) (by omega), hS]
    by_cases h0 : signed sc q.toNat + signed sp (fmafJamN p.toNat k) = 0
    · rw [ite_eq_left h0, ite_eq_left (hz.1 h0)]
    · rw [ite_eq_right h0, ite_eq_right (fun h => h0 (hz.2 h)), hr h0]

end Builtins.Float.Fmaf
