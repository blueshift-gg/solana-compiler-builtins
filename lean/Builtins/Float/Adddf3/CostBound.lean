import Builtins.Float.Adddf3.Cost
import Builtins.Float.Adddf3.Math

/-!
# `__adddf3`: the CU bound 236 (proved)

`finiteCost_le`: on finite nonzero operands, `finiteCost a b ≤ 222`, so that the layer-1
annotation (`Builtins/Float/Adddf3/Annot.lean`), whose variants are the cost functions of
`Builtins/Float/Adddf3/Cost.lean`, comes out at `14 + 222 = 236` CUs.

The cost functions are bounded stage by stage: `packCost ≤ 15` (an exact tie),
`roundPackCost ≤ 34`, `subCost ≤ 85`, `alignedCost ≤ 88`, `normalizedCost ≤ 111`, so
`orderedCost ≤ 58 + 50 + 111 = 219` with both operands subnormal, at most
`58 + 2 + 111` or `11 + 50 + 111` otherwise. Only the first exceeds 217, and only by the
tie's 2 CUs, so the one fact needed is that **two subnormal operands never round a
tie** on that path:

* both are multiples of `2^-1074`: the normalized significands `Mx`, `My` are multiples
  of `2^(1 - X)` for their exponents `X ≤ 0` (`norm_spec`, `norm_granular`);
* `b`'s aligned significand `jam (8·My) k` (`k = Xx - Xy ≤ 1 - Xy`) drops nothing,
  so the difference `D = 8·Mx - 8·My / 2^k` is a multiple of `2^(4 - Xx)`
  (`sub_dvd`);
* the renormalization shifts `D` left by `s` and lowers the exponent by `s`, keeping it
  a multiple of `2^(4 - X)` for the new exponent `X ≤ 0`; the subnormal shift by
  `1 - X` (`jam`) then drops nothing and leaves the 3 guard bits `0`
  (`roundPackCost_exact`), so `packCost = 13` (`subCost_exact`).

A sum (`alignedCost false ≤ 13 + 34`) or a difference that needs no renormalization
(`6 + 34`) is far below the bound anyway, and so is a result with exponent at least 1
(`7 + 15`).
-/

namespace Builtins.Float.Adddf3

open Ieee754.Binary64

/-! ## Bounds without hypotheses -/

theorem packCost_le (x : BitVec 64) : packCost x ≤ 15 := by
  unfold packCost; simp only; repeat' split
  all_goals omega

theorem roundPackCost_le (e x : BitVec 64) : roundPackCost e x ≤ 34 := by
  unfold roundPackCost
  simp only
  split
  · omega
  · split
    · exact Nat.le_trans (Nat.add_le_add_left (packCost_le _) 19) (by omega)
    · exact Nat.le_trans (Nat.add_le_add_left (packCost_le _) 7) (by omega)

theorem subCost_le (e A B : BitVec 64) : subCost e A B ≤ 85 := by
  unfold subCost
  simp only
  split
  · omega
  · split
    · have := roundPackCost_le (e - (clz64 (A - B) - 8#64))
        ((A - B) <<< ((clz64 (A - B) - 8#64).toNat % 64))
      omega
    · have := roundPackCost_le e (A - B); omega

theorem alignedCost_false_le (e A B : BitVec 64) : alignedCost false e A B ≤ 47 := by
  unfold alignedCost
  simp only [Bool.false_eq_true, ↓reduceIte]
  split
  · have := roundPackCost_le (e + 1#64) ((A + B) >>> 1 ||| (A + B) &&& 1#64); omega
  · have := roundPackCost_le e (A + B); omega

theorem alignedCost_le (sub : Bool) (e A B : BitVec 64) : alignedCost sub e A B ≤ 88 := by
  cases sub
  · have := alignedCost_false_le e A B; omega
  · unfold alignedCost; have := subCost_le e A B; simp only [↓reduceIte]; omega

theorem alignCost_le (x : BitVec 64) : alignCost x ≤ 23 := by
  unfold alignCost; repeat' split
  all_goals omega

theorem normalizedCost_le (sub : Bool) (aExp aSig bExp bSig : BitVec 64) :
    normalizedCost sub aExp aSig bExp bSig ≤ 111 := by
  unfold normalizedCost
  have := alignCost_le (aExp - bExp)
  have := alignedCost_le sub aExp ((aSig ||| implicitBit) <<< 3)
    (alignSig (aExp - bExp) ((bSig ||| implicitBit) <<< 3))
  simp only
  omega

/-- `orderedCost` through the operands' normalized fields (`nExp`, `nSig`). -/
theorem orderedCost_eq (x y : BitVec 64) :
    orderedCost x y = (if expF x = 0 then 58 else 11) + ((if expF y = 0 then 50 else 2) +
      normalizedCost ((x ^^^ y) &&& signBit != 0) (nExp x) (nSig x) (nExp y) (nSig y)) := rfl

/-! ## Two subnormal operands: no tie -/

/-- Rounding a multiple of `2^(4 - X)` at an exponent `X ≤ 0`: the subnormal shift drops
nothing and leaves the guard bits `0`, so no tie. -/
theorem roundPackCost_exact {X x : BitVec 64} {XI : Int} (hX : X.toInt = XI)
    (h1 : -62 ≤ XI) (h2 : XI ≤ 0) (hx : 2 ^ (4 - XI).toNat ∣ x.toNat) :
    roundPackCost X x ≤ 32 := by
  have hn := Divdf3.toNat_of_toInt hX
  have hl := X.isLt
  unfold roundPackCost
  rw [slt_2046 hX, slt_one hX, decide_eq_false (by omega), decide_eq_true (by omega)]
  simp only [Bool.false_eq_true, ↓reduceIte]
  have hsh : (1#64 - X).toNat = (1 - XI).toNat := by
    rw [BitVec.toNat_sub, show (1#64).toNat = 1 from rfl]
    simp only [Nat.reducePow] at hn hl ⊢; omega
  have hsh2 : (64#64 - (1#64 - X)).toNat = 64 - (1 - XI).toNat := by
    rw [BitVec.toNat_sub, hsh, show (64#64).toNat = 64 from rfl]; omega
  rw [hsh, hsh2, Nat.mod_eq_of_lt (show (1 - XI).toNat < 64 by omega),
    Nat.mod_eq_of_lt (show 64 - (1 - XI).toNat < 64 by omega)]
  have hj := jam_toNat x (sh := (1 - XI).toNat) (by omega) (by omega)
  generalize (x >>> (1 - XI).toNat ||| if x <<< (64 - (1 - XI).toNat) ≠ 0#64 then 1#64 else 0#64)
    = T at hj
  obtain ⟨q, hq⟩ := hx
  have hp : 2 ^ (4 - XI).toNat = 2 ^ (1 - XI).toNat * 8 := by
    rw [show (4 - XI).toNat = (1 - XI).toNat + 3 by omega, Nat.pow_add]
  rw [hp, Nat.mul_assoc] at hq
  have hpos := Nat.two_pow_pos (1 - XI).toNat
  have hd : x.toNat % 2 ^ (1 - XI).toNat = 0 := by rw [hq]; exact Nat.mul_mod_right _ _
  rw [jam_of_dvd hd, hq, Nat.mul_div_cancel_left _ hpos] at hj
  have h7 : T &&& 7#64 = 0#64 := by
    apply BitVec.eq_of_toNat_eq
    rw [toNat_and_seven, hj, show (0#64).toNat = 0 from rfl]; exact Nat.mul_mod_right _ _
  unfold packCost
  simp only [h7]
  decide

/-- A difference of two multiples of `2^(4 - XI)` (no tie): the renormalization keeps
the result a multiple of `2^(4 - X)` at its exponent `X`. -/
theorem subCost_exact {aExp A B : BitVec 64} {XaI : Int} (hXa : aExp.toInt = XaI)
    (h1 : -51 ≤ XaI) (h2 : XaI ≤ 0) (hB : B.toNat ≤ A.toNat)
    (hdv : 2 ^ (4 - XaI).toNat ∣ A.toNat - B.toNat) :
    subCost aExp A B ≤ 83 := by
  unfold subCost
  simp only
  have hDt : (A - B).toNat = A.toNat - B.toNat := BitVec.toNat_sub_of_le (BitVec.le_def.2 hB)
  generalize A - B = D at hDt
  rw [← hDt] at hdv
  split
  · omega
  rename_i hz
  have hD0 : D.toNat ≠ 0 := fun h => hz (BitVec.eq_of_toNat_eq (by rw [h]; rfl))
  have htest : D < implicitBit <<< 3 ↔ D.toNat < 2 ^ 55 := by
    rw [show implicitBit <<< 3 = BitVec.ofNat 64 (2 ^ 55) from rfl, BitVec.lt_def,
      BitVec.toNat_ofNat]
  split
  · rename_i hlt
    have hlt := htest.1 hlt
    obtain ⟨hL1, hL2⟩ := log2_bounds hD0
    have hL : Nat.log2 D.toNat ≤ 54 := by
      have := (Nat.log2_lt hD0).2 hlt; omega
    have hge : 2 ^ (4 - XaI).toNat ≤ D.toNat := Nat.le_of_dvd (by omega) hdv
    rw [clz64_eq D hz]
    generalize Nat.log2 D.toNat = L at hL1 hL2 hL
    have hLlo : (4 - XaI).toNat ≤ L := by
      by_cases hc : (4 - XaI).toNat ≤ L
      · exact hc
      · have : 2 ^ (L + 1) ≤ 2 ^ (4 - XaI).toNat := Nat.pow_le_pow_right (by decide) (by omega)
        omega
    have hsh : (BitVec.ofNat 64 (63 - L) - 8#64).toNat = 55 - L := by
      rw [BitVec.toNat_sub, BitVec.toNat_ofNat, BitVec.toNat_ofNat]
      simp only [Nat.reducePow]; omega
    have hX : (aExp - (BitVec.ofNat 64 (63 - L) - 8#64)).toInt = XaI - (55 - L : Nat) := by
      apply Divdf3.toInt_of_toNat _ (by omega) (by omega)
      have hn := Divdf3.toNat_of_toInt hXa
      have := aExp.isLt
      rw [BitVec.toNat_sub, hsh]
      simp only [Nat.reducePow] at *; omega
    have hT : (D <<< ((BitVec.ofNat 64 (63 - L) - 8#64).toNat % 64)).toNat =
        D.toNat * 2 ^ (55 - L) := by
      rw [hsh, Nat.mod_eq_of_lt (by omega), BitVec.toNat_shiftLeft, Nat.shiftLeft_eq,
        Nat.mod_eq_of_lt]
      have : D.toNat * 2 ^ (55 - L) < 2 ^ (L + 1) * 2 ^ (55 - L) :=
        Nat.mul_lt_mul_of_pos_right hL2 (Nat.two_pow_pos _)
      rw [show 2 ^ (L + 1) * 2 ^ (55 - L) = 2 ^ 56 by rw [← Nat.pow_add]; congr 1; omega] at this
      simp only [Nat.reducePow] at this ⊢; omega
    have hdv' : 2 ^ (4 - (XaI - (55 - L : Nat))).toNat ∣
        (D <<< ((BitVec.ofNat 64 (63 - L) - 8#64).toNat % 64)).toNat := by
      rw [hT, show (4 - (XaI - (55 - L : Nat))).toNat = (4 - XaI).toNat + (55 - L) by omega,
        Nat.pow_add]
      exact Nat.mul_dvd_mul_right hdv _
    have := roundPackCost_exact hX (by omega) (by omega) hdv'
    omega
  · have := roundPackCost_le aExp D; omega

/-- With the alignment exact, the aligned difference of two operands that are multiples of
`2^-1074` is a multiple of `2^(4 - Xa)`. -/
theorem sub_dvd {Ma Mb k : Nat} {XaI XbI : Int} (hk : k = (XaI - XbI).toNat)
    (hab : XbI ≤ XaI) (hXa : XaI ≤ 1)
    (hga : 2 ^ (1 - XaI).toNat ∣ Ma) (hgb : 2 ^ (1 - XbI).toNat ∣ Mb) :
    8 * Mb % 2 ^ k = 0 ∧ 2 ^ (4 - XaI).toNat ∣ 8 * Ma - 8 * Mb / 2 ^ k := by
  obtain ⟨a', ha⟩ := hga
  obtain ⟨b', hb⟩ := hgb
  have hm : (1 - XbI).toNat = (1 - XaI).toNat + k := by omega
  rw [hm, Nat.pow_add] at hb
  rw [show (4 - XaI).toNat = 3 + (1 - XaI).toNat by omega]
  generalize (1 - XaI).toNat = m at ha hb ⊢
  subst ha hb
  have hpk := Nat.two_pow_pos k
  have e1 : 8 * (2 ^ m * 2 ^ k * b') = 2 ^ k * (8 * 2 ^ m * b') := by
    simp only [Nat.mul_assoc, Nat.mul_comm, Nat.mul_left_comm]
  rw [e1, Nat.mul_div_cancel_left _ hpk]
  refine ⟨Nat.mul_mod_right _ _, ?_⟩
  rw [Nat.pow_add, show 8 * (2 ^ m * a') = 2 ^ 3 * 2 ^ m * a' by
      simp only [Nat.mul_assoc],
    show 8 * 2 ^ m * b' = 2 ^ 3 * 2 ^ m * b' by rfl, ← Nat.mul_sub]
  exact Nat.dvd_mul_right _ _

/-- **The difference of two subnormal operands** costs at most 109 CUs from `e + 142`
(no tie). -/
theorem normalizedCost_exact {aExp aSig bExp bSig : BitVec 64} {Ma Mb : Nat}
    {XaI XbI : Int}
    (hMa : (aSig ||| implicitBit).toNat = Ma) (hMa1 : 2 ^ 52 ≤ Ma) (hMa2 : Ma < 2 ^ 53)
    (hMb : (bSig ||| implicitBit).toNat = Mb) (hMb1 : 2 ^ 52 ≤ Mb) (hMb2 : Mb < 2 ^ 53)
    (hXa : aExp.toInt = XaI) (hXb : bExp.toInt = XbI) (hab : XbI ≤ XaI)
    (hab2 : XaI = XbI → Mb ≤ Ma) (hXb1 : -51 ≤ XbI) (hXa2 : XaI ≤ 0)
    (hga : 2 ^ (1 - XaI).toNat ∣ Ma) (hgb : 2 ^ (1 - XbI).toNat ∣ Mb) :
    normalizedCost true aExp aSig bExp bSig ≤ 109 := by
  unfold normalizedCost
  simp only
  have := alignCost_le (aExp - bExp)
  have hA : ((aSig ||| implicitBit) <<< 3).toNat = 8 * Ma := by
    rw [BitVec.toNat_shiftLeft, hMa, Nat.shiftLeft_eq, Nat.mod_eq_of_lt (by omega)]; omega
  have hB : ((bSig ||| implicitBit) <<< 3).toNat = 8 * Mb := by
    rw [BitVec.toNat_shiftLeft, hMb, Nat.shiftLeft_eq, Nat.mod_eq_of_lt (by omega)]; omega
  generalize hk : (XaI - XbI).toNat = k
  have halign : (aExp - bExp).toNat = k := by
    have h1 := Divdf3.toNat_of_toInt hXa
    have h2 := Divdf3.toNat_of_toInt hXb
    have := aExp.isLt; have := bExp.isLt
    rw [BitVec.toNat_sub]
    simp only [Nat.reducePow] at *; omega
  have hB' := alignSig_toNat (aExp - bExp) _ halign (by rw [hB]; omega) (by rw [hB]; omega)
  rw [hB] at hB'
  generalize alignSig (aExp - bExp) ((bSig ||| implicitBit) <<< 3) = B' at hB'
  generalize (aSig ||| implicitBit) <<< 3 = A at hA
  obtain ⟨hmod, hdv⟩ := sub_dvd hk.symm hab (by omega) hga hgb
  rw [jam_of_dvd hmod] at hB'
  have hle : 8 * Mb / 2 ^ k ≤ 8 * Ma := by
    by_cases hk0 : k = 0
    · subst hk0; have := hab2 (by omega); simp; omega
    · have : 8 * Mb / 2 ^ k ≤ 8 * Mb / 2 ^ 1 := div_pow_le (by omega)
      simp only [Nat.reducePow] at *; omega
  unfold alignedCost
  simp only [↓reduceIte]
  have := subCost_exact (A := A) (B := B') hXa (by omega) hXa2 (by omega)
    (by rw [hA, hB']; exact hdv)
  omega

/-! ## The bound -/

/-- Two finite nonzero operands, `|y| ≤ |x|`: at most 217 CUs from `e + 22`. -/
theorem orderedCost_le {x y : BitVec 64} {mx my : Nat} {ex ey : Int}
    (hdx : decode x = .finite (Ieee754.Binary64.sign x) mx ex)
    (hdy : decode y = .finite (Ieee754.Binary64.sign y) my ey)
    (hxy : y.toNat % 2 ^ 63 ≤ x.toNat % 2 ^ 63) :
    orderedCost x y ≤ 217 := by
  rw [orderedCost_eq]
  have hn := normalizedCost_le ((x ^^^ y) &&& signBit != 0) (nExp x) (nSig x) (nExp y) (nSig y)
  by_cases hEx : expF x = 0
  · by_cases hEy : expF y = 0
    · simp only [hEx, hEy, ↓reduceIte]
      obtain ⟨u, hu, hMx, hMx1, hMx2, hXx, hXx1, hXx2, hex, hcx⟩ := norm_spec hdx
      obtain ⟨v, hv, hMy, hMy1, hMy2, hXy, hXy1, hXy2, hey, hcy⟩ := norm_spec hdy
      obtain ⟨hord1, hord2⟩ := norm_order hxy hMx1 hMx2 hMy1 hMy2 hcx hcy
      have hbx : biasedExp x = 0 := by
        have hEf : (expF x).toNat = biasedExp x := toNat_expF x
        rw [hEx] at hEf; exact hEf.symm
      have hu1 : 1 ≤ u := by
        rcases hcx with ⟨h, -⟩ | ⟨-, hm, -⟩
        · exact absurd hbx h
        · have : fraction x < 2 ^ 52 := Nat.mod_lt _ (by decide)
          by_cases hu0 : u = 0
          · subst hu0; rw [hm] at hMx1; simp at hMx1; omega
          · omega
      have hex' : ex = -1074 := by
        rcases hcx with ⟨h, -⟩ | ⟨-, -, he⟩
        · exact absurd hbx h
        · exact he
      cases hs : (x ^^^ y) &&& signBit != 0
      · -- a sum
        have := alignedCost_false_le (nExp x) ((nSig x ||| implicitBit) <<< 3)
          (alignSig (nExp x - nExp y) ((nSig y ||| implicitBit) <<< 3))
        have := alignCost_le (nExp x - nExp y)
        unfold normalizedCost; simp only; omega
      · have := normalizedCost_exact hMx hMx1 hMx2 hMy hMy1 hMy2 hXx hXy hord1 hord2 (by omega)
          (by omega) (norm_granular hex) (norm_granular hey)
        omega
    · simp only [hEx, hEy, ↓reduceIte]; omega
  · simp only [hEx, ↓reduceIte]; split <;> omega

/-- **On finite nonzero operands, at most 222 CUs from `e + 17`** (the entry test: neither
magnitude is `0` nor at least `inf_rep`). -/
theorem finiteCost_le (a b : BitVec 64)
    (ha : ¬ infRep - 1#64 ≤ (a &&& absMask) - 1#64)
    (hb : ¬ infRep - 1#64 ≤ (b &&& absMask) - 1#64) :
    finiteCost a b ≤ 222 := by
  rw [special_test] at ha hb
  rcases Divdf3.decode_cases a with ⟨-, hA⟩ | ⟨-, hA⟩ | ⟨-, hA⟩ | ⟨ma, ea, hda, -, -⟩
  · omega
  · omega
  · omega
  rcases Divdf3.decode_cases b with ⟨-, hB⟩ | ⟨-, hB⟩ | ⟨-, hB⟩ | ⟨mb, eb, hdb, -, -⟩
  · omega
  · omega
  · omega
  unfold finiteCost
  split
  · rename_i h
    rw [BitVec.lt_def, Divdf3.toNat_absMask, Divdf3.toNat_absMask] at h
    have := orderedCost_le hdb hda (by omega); omega
  · rename_i h
    rw [BitVec.lt_def, Divdf3.toNat_absMask, Divdf3.toNat_absMask] at h
    have := orderedCost_le hda hdb (by omega); omega

/-- With the operands swapped (`|a| < |b|`), 2 CUs less: at most 220 from `e + 17`. -/
theorem finiteCost_le_swap (a b : BitVec 64)
    (ha : ¬ infRep - 1#64 ≤ (a &&& absMask) - 1#64)
    (hb : ¬ infRep - 1#64 ≤ (b &&& absMask) - 1#64)
    (hs : a &&& absMask < b &&& absMask) :
    finiteCost a b ≤ 220 := by
  rw [special_test] at ha hb
  rcases Divdf3.decode_cases a with ⟨-, hA⟩ | ⟨-, hA⟩ | ⟨-, hA⟩ | ⟨ma, ea, hda, -, -⟩
  · omega
  · omega
  · omega
  rcases Divdf3.decode_cases b with ⟨-, hB⟩ | ⟨-, hB⟩ | ⟨-, hB⟩ | ⟨mb, eb, hdb, -, -⟩
  · omega
  · omega
  · omega
  unfold finiteCost
  rw [ite_eq_left hs]
  rw [BitVec.lt_def, Divdf3.toNat_absMask, Divdf3.toNat_absMask] at hs
  have := orderedCost_le hdb hda (by omega); omega

end Builtins.Float.Adddf3
