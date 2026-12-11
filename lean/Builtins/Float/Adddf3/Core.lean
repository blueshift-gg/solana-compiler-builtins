import Builtins.Float.Adddf3.Pack
import Builtins.Float.FloatundidfMath
import Builtins.Float.Divdf3.Special

/-!
# `__adddf3`, layer 2: the aligned sum or difference (proved)

`addNormalized_eq`: from two normalized significands `Ma, Mb ∈ [2^52, 2^53)` (implicit
bit included) with signed exponents `XbI ≤ XaI` (and `Mb ≤ Ma` when they are equal), the
transcription's `addNormalized` returns `roundExact s V (XbI - 1078)` for the exact
`V = 8·Ma·2^k ± 8·Mb` (`k = XaI - XbI`), or `+0` when `V = 0`.

* The 3 guard bits: `A = 8·Ma`, `B = 8·Mb`; the alignment `alignSig` is `jam B k`
  (`alignSig_toNat`; `1` when `k ≥ 64`).
* Sum: `A + jam B k = jam V k` (`jam_add`); a carry (`≥ 2^56`) is one more `jam` by `1`
  (`jam_jam`), the exponent one higher. Then `roundPack_eq` and `roundExact_jam`.
* Difference: `A - jam B k = jam V k` (`jam_sub`). Zero only for `V = 0`. At least
  `2^55`: as for the sum. Below `2^55`: the shift by `clz64 D - 8 = 55 - log2 D`
  (`clz64_eq`) is exact (`roundExact_mul_pow`); then either `D ≥ 2^54`
  (`roundExact_jam`), or `k ≤ 1`, where nothing was dropped (`D·2^k = V`). In that
  case the operands' granularity `2^(1-X)` (both are multiples of `2^-1074`) keeps the
  result exponent at least `-51`, so the subnormal shift is below 64.
-/

namespace Builtins.Float.Adddf3

open Ieee754.Binary64

/-- `clz64` is the `__floatundidf` leading-zero count. -/
theorem clz64_eq (x : BitVec 64) (hx : x ≠ 0) :
    clz64 x = BitVec.ofNat 64 (63 - Nat.log2 x.toNat) :=
  Builtins.Float.clz64_eq x hx

/-- The alignment of `b`'s significand is `jam`. -/
theorem alignSig_toNat (align B : BitVec 64) {k : Nat} (hk : align.toNat = k)
    (hB : B.toNat < 2 ^ 56) (hB0 : B.toNat ≠ 0) :
    (alignSig align B).toNat = jam B.toNat k := by
  unfold alignSig
  by_cases h0 : align = 0
  · rw [ite_eq_right (by simp [h0])]
    have : k = 0 := by rw [← hk, h0]; rfl
    rw [this, jam_zero]
  rw [ite_eq_left h0]
  have hk0 : k ≠ 0 := fun h => h0 (BitVec.eq_of_toNat_eq (by rw [hk, h]; rfl))
  by_cases h64 : align < 64#64
  · have hk64 : k < 64 := by rw [BitVec.lt_def, hk] at h64; exact h64
    rw [ite_eq_left h64]
    simp only
    have hs : (64#64 - align).toNat = 64 - k := by
      rw [BitVec.toNat_sub, hk, show (64#64).toNat = 64 from rfl]; omega
    rw [hs, hk, Nat.mod_eq_of_lt (show k < 64 by omega),
      Nat.mod_eq_of_lt (show 64 - k < 64 by omega)]
    exact jam_toNat B (by omega) (by omega)
  · have hk64 : ¬ k < 64 := by rw [BitVec.lt_def, hk] at h64; exact h64
    rw [ite_eq_right h64, jam_of_lt _ hB0]
    · rfl
    · exact Nat.lt_of_lt_of_le hB (Nat.pow_le_pow_right (by decide) (by omega))

/-- `jam B k` of a significand with 3 guard bits, aligned by `k ≥ 1`, is below `2^55`;
by `k ≥ 2`, at most `2·⌊B/8⌋ + 1`. -/
theorem jam_le (B k : Nat) : jam B k ≤ 2 * (B / 2 ^ (k + 1)) + 1 := by
  rw [jam_eq]; have := stk_le (B % 2 ^ (k + 1)); omega

theorem div_pow_le {B k j : Nat} (h : j ≤ k) : B / 2 ^ k ≤ B / 2 ^ j :=
  Nat.div_le_div_left (Nat.pow_le_pow_right (by decide) h) (Nat.two_pow_pos _)

/-- The carry's shift: `S >> 1 | S & 1` is `jam S 1`. -/
theorem carry_toNat (S : BitVec 64) : (S >>> 1 ||| S &&& 1#64).toNat = jam S.toNat 1 := by
  unfold jam stk
  rw [BitVec.toNat_or, BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow, BitVec.toNat_and,
    show (1#64).toNat = 1 from rfl, Nat.and_one_is_mod, Nat.pow_one]
  rcases Nat.mod_two_eq_zero_or_one S.toNat with h | h <;> simp [h]

/-- The bit `2^56` of a sum below `2^57`. -/
theorem carry_test (S : BitVec 64) (h : S.toNat < 2 ^ 57) :
    (S &&& implicitBit <<< 4 ≠ 0) ↔ 2 ^ 56 ≤ S.toNat := by
  rw [show implicitBit <<< 4 = BitVec.ofNat 64 (2 ^ 56) from rfl, ne_eq, ← BitVec.toNat_inj,
    BitVec.toNat_and, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by decide), Divdf3.and_two_pow_eq,
    Nat.testBit_eq_decide_div_mod_eq]
  have hp := Nat.two_pow_pos 56
  have : S.toNat / 2 ^ 56 < 2 := (Nat.div_lt_iff_lt_mul hp).2 (by simp only [Nat.reducePow] at h ⊢; omega)
  by_cases hc : 2 ^ 56 ≤ S.toNat
  · have : S.toNat / 2 ^ 56 = 1 := by have := (Nat.le_div_iff_mul_le hp).2 (by omega : 1 * 2 ^ 56 ≤ S.toNat); omega
    simp [this, hc]
  · have : S.toNat / 2 ^ 56 = 0 := Nat.div_eq_of_lt (by omega)
    simp [this, hc]

/-- **The sum.** -/
theorem addAligned_add (s : Bool) {aExp A B' : BitVec 64} {XaI : Int} {V k : Nat}
    (hXa : aExp.toInt = XaI) (h1 : -51 ≤ XaI) (h2 : XaI ≤ 2046)
    (hA1 : 2 ^ 55 ≤ A.toNat) (hA2 : A.toNat < 2 ^ 56) (hB : B'.toNat ≤ A.toNat)
    (hS : (A + B').toNat = jam V k) (hSv : (A + B').toNat = A.toNat + B'.toNat) :
    addAligned (BitVec.ofNat 64 (Ieee754.Binary64.signBit s)) false aExp A B' =
      roundExact s V (XaI - k - 1078) := by
  unfold addAligned
  simp only [Bool.false_eq_true, ↓reduceIte]
  have hlt : (A + B').toNat < 2 ^ 57 := by simp only [Nat.reducePow] at *; omega
  by_cases hc : 2 ^ 56 ≤ (A + B').toNat
  · rw [ite_eq_left ((carry_test _ hlt).2 hc)]
    have hj := carry_toNat (A + B')
    rw [hS, jam_jam] at hj
    have hjb := jam_eq (jam V k) 1
    rw [jam_jam, ← hS] at hjb
    have := stk_le ((A + B').toNat % 2 ^ (1 + 1))
    have hT1 : 2 ^ 55 ≤ ((A + B') >>> 1 ||| (A + B') &&& 1#64).toNat := by
      rw [hj, hjb]; simp only [Nat.reducePow] at *; omega
    have hT2 : ((A + B') >>> 1 ||| (A + B') &&& 1#64).toNat < 2 ^ 56 := by
      rw [hj, hjb]; simp only [Nat.reducePow] at *; omega
    have hX : (aExp + 1#64).toInt = XaI + 1 := by
      apply Divdf3.toInt_of_toNat _ (by omega) (by omega)
      have hn := Divdf3.toNat_of_toInt hXa
      have := aExp.isLt
      rw [BitVec.toNat_add, show (1#64).toNat = 1 from rfl]
      simp only [Nat.reducePow] at *; omega
    rw [roundPack_eq s hX (by omega) (by omega) _ hT1 hT2, hj,
      ← roundExact_jam s V (k + 1) (XaI + 1 - 1078) (by rw [← hj]; omega),
      show XaI + 1 - 1078 - ((k + 1 : Nat) : Int) = XaI - k - 1078 by omega]
  · rw [ite_eq_right (mt (carry_test _ hlt).1 hc),
      roundPack_eq s hXa (by omega) (by omega) _ (by omega) (by omega), hS,
      ← roundExact_jam s V k (XaI - 1078) (by rw [← hS]; simp only [Nat.reducePow] at *; omega),
      show XaI - 1078 - (k : Int) = XaI - k - 1078 by omega]

theorem jam_zero_left (k : Nat) : jam 0 k = 0 := by simp [jam, stk]

/-- **The difference.** `D = A - B' = jam V k`; when `D < 2^54` nothing was dropped
(`V = D·2^k`) and `D` is a multiple of `2^(4 - XaI)` (`hsmall`, from the operands'
granularity), which keeps the renormalized exponent at least `-62`. -/
theorem addAligned_sub (s : Bool) {aExp A B' : BitVec 64} {XaI : Int} {V k : Nat}
    (hXa : aExp.toInt = XaI) (h1 : -51 ≤ XaI) (h2 : XaI ≤ 2046)
    (hA2 : A.toNat < 2 ^ 56) (hB : B'.toNat ≤ A.toNat)
    (hD : A.toNat - B'.toNat = jam V k)
    (hsmall : A.toNat - B'.toNat ≠ 0 → A.toNat - B'.toNat < 2 ^ 54 → V = (A.toNat - B'.toNat) * 2 ^ k ∧
      (XaI < -7 → 2 ^ (4 - XaI).toNat ≤ A.toNat - B'.toNat)) :
    addAligned (BitVec.ofNat 64 (Ieee754.Binary64.signBit s)) true aExp A B' =
      if V = 0 then 0 else roundExact s V (XaI - k - 1078) := by
  unfold addAligned
  simp only [↓reduceIte]
  have hDt : (A - B').toNat = A.toNat - B'.toNat := BitVec.toNat_sub_of_le (BitVec.le_def.2 hB)
  generalize A - B' = D at hDt
  rw [← hDt] at hD hsmall
  by_cases hD0 : D.toNat = 0
  · have hz : D = 0 := BitVec.eq_of_toNat_eq (by rw [hD0]; rfl)
    have hV : V = 0 := eq_zero_of_jam (by rw [← hD, hD0])
    rw [ite_eq_left hz, ite_eq_left hV]
  have hz : ¬ D = 0 := fun h => hD0 (by rw [h]; rfl)
  have hV : ¬ V = 0 := fun h => hD0 (by rw [hD, h, jam_zero_left])
  rw [ite_eq_right hz, ite_eq_right hV]
  have hD2 : D.toNat < 2 ^ 56 := by omega
  have hrj : ∀ E : Int, 2 ^ 54 ≤ D.toNat →
      roundExact s D.toNat E = roundExact s V (E - k) := by
    intro E h; rw [hD]; exact (roundExact_jam s V k E (by omega)).symm
  have htest : D < implicitBit <<< 3 ↔ D.toNat < 2 ^ 55 := by
    rw [show implicitBit <<< 3 = BitVec.ofNat 64 (2 ^ 55) from rfl, BitVec.lt_def,
      BitVec.toNat_ofNat]
  by_cases hlt : D.toNat < 2 ^ 55
  · rw [ite_eq_left (htest.2 hlt)]
    have hDn : D.toNat ≠ 0 := hD0
    obtain ⟨hL1, hL2⟩ := log2_bounds hDn
    have hL : Nat.log2 D.toNat ≤ 54 := by
      have := (Nat.log2_lt hDn).2 hlt; omega
    rw [clz64_eq D hz]
    generalize Nat.log2 D.toNat = L at hL1 hL2 hL
    have hsh : (BitVec.ofNat 64 (63 - L) - 8#64).toNat = 55 - L := by
      rw [BitVec.toNat_sub, BitVec.toNat_ofNat, BitVec.toNat_ofNat]
      simp only [Nat.reducePow]; omega
    have hlow : -62 ≤ XaI - (55 - L : Nat) := by
      by_cases h54 : 2 ^ 54 ≤ D.toNat
      · have : 54 ≤ L := by
          by_cases hL' : 54 ≤ L
          · exact hL'
          · have : 2 ^ (L + 1) ≤ 2 ^ 54 := Nat.pow_le_pow_right (by decide) (by omega)
            omega
        omega
      · by_cases hX7 : XaI < -7
        · have hle := ((hsmall hD0 (by omega)).2 hX7)
          have : (4 - XaI).toNat ≤ L := by
            by_cases hc : (4 - XaI).toNat ≤ L
            · exact hc
            · have : 2 ^ (L + 1) ≤ 2 ^ (4 - XaI).toNat :=
                Nat.pow_le_pow_right (by decide) (by omega)
              omega
          omega
        · omega
    have hX : (aExp - (BitVec.ofNat 64 (63 - L) - 8#64)).toInt = XaI - (55 - L : Nat) := by
      apply Divdf3.toInt_of_toNat _ (by omega) (by omega)
      have hn := Divdf3.toNat_of_toInt hXa
      have := aExp.isLt
      rw [BitVec.toNat_sub, hsh]
      simp only [Nat.reducePow] at *; omega
    have hP : 2 ^ (55 - L) * 2 ^ L = 2 ^ 55 := by rw [← Nat.pow_add]; congr 1; omega
    have hT : (D <<< ((BitVec.ofNat 64 (63 - L) - 8#64).toNat % 64)).toNat =
        D.toNat * 2 ^ (55 - L) := by
      rw [hsh, Nat.mod_eq_of_lt (by omega), BitVec.toNat_shiftLeft, Nat.shiftLeft_eq,
        Nat.mod_eq_of_lt]
      have : D.toNat * 2 ^ (55 - L) < 2 ^ (L + 1) * 2 ^ (55 - L) :=
        Nat.mul_lt_mul_of_pos_right hL2 (Nat.two_pow_pos _)
      rw [show 2 ^ (L + 1) * 2 ^ (55 - L) = 2 ^ 56 by rw [← Nat.pow_add]; congr 1; omega] at this
      simp only [Nat.reducePow] at this ⊢; omega
    have hT1 : 2 ^ 55 ≤ D.toNat * 2 ^ (55 - L) := by
      rw [← hP, Nat.mul_comm (2 ^ (55 - L))]
      exact Nat.mul_le_mul_right _ hL1
    have hT2 : D.toNat * 2 ^ (55 - L) < 2 ^ 56 := by
      have : D.toNat * 2 ^ (55 - L) < 2 ^ (L + 1) * 2 ^ (55 - L) :=
        Nat.mul_lt_mul_of_pos_right hL2 (Nat.two_pow_pos _)
      rwa [show 2 ^ (L + 1) * 2 ^ (55 - L) = 2 ^ 56 by rw [← Nat.pow_add]; congr 1; omega] at this
    rw [roundPack_eq s hX hlow (by omega) _ (hT ▸ hT1) (hT ▸ hT2), hT,
      show XaI - ((55 - L : Nat) : Int) - 1078 = (XaI - 1078) - ((55 - L : Nat) : Int) by omega,
      roundExact_mul_pow]
    by_cases h54 : 2 ^ 54 ≤ D.toNat
    · rw [hrj _ h54]; congr 1; omega
    · rw [(hsmall hD0 (by omega)).1, show XaI - (k : Int) - 1078 = (XaI - 1078) - (k : Int) by omega,
        roundExact_mul_pow]
  · rw [ite_eq_right (mt htest.1 hlt)]
    rw [roundPack_eq s hXa (by omega) (by omega) _ (by omega) hD2, hrj _ (by omega)]
    congr 1; omega

/-- In a difference with `k ≤ 1` nothing is dropped, and a nonzero result is a multiple
of `2^(4 - XaI)` when the operands are multiples of `2^(1 - X)` (granularity
`2^-1074`). -/
theorem sub_granular {Ma Mb k D : Nat} {XaI XbI : Int} (hk : k = (XaI - XbI).toNat)
    (hab : XbI ≤ XaI) (hX7 : XaI < -7)
    (hga : 2 ^ (1 - XaI).toNat ∣ Ma) (hgb : 2 ^ (1 - XbI).toNat ∣ Mb)
    (hV : D * 2 ^ k = 8 * Ma * 2 ^ k - 8 * Mb) (hD0 : D ≠ 0) :
    2 ^ (4 - XaI).toNat ≤ D := by
  obtain ⟨a', ha⟩ := hga
  obtain ⟨b', hb⟩ := hgb
  have hm : (1 - XbI).toNat = (1 - XaI).toNat + k := by omega
  rw [hm, Nat.pow_add] at hb
  rw [show (4 - XaI).toNat = 3 + (1 - XaI).toNat by omega]
  generalize (1 - XaI).toNat = m at ha hb ⊢
  subst ha hb
  have e : 8 * (2 ^ m * a') * 2 ^ k - 8 * (2 ^ m * 2 ^ k * b') = (8 * 2 ^ m * (a' - b')) * 2 ^ k := by
    rw [Nat.mul_sub, Nat.sub_mul]
    congr 1
    · rw [Nat.mul_assoc 8 (2 ^ m), Nat.mul_assoc]
    · rw [Nat.mul_assoc 8 (2 ^ m), Nat.mul_assoc, Nat.mul_assoc, Nat.mul_assoc,
        Nat.mul_comm b' (2 ^ k)]
  rw [e] at hV
  have hD := Nat.eq_of_mul_eq_mul_right (Nat.two_pow_pos k) hV
  subst hD
  have h1 : 1 ≤ a' - b' := by
    rcases Nat.eq_zero_or_pos (a' - b') with h | h
    · rw [h, Nat.mul_zero] at hD0; exact absurd rfl hD0
    · exact h
  rw [Nat.pow_add]
  exact Nat.le_mul_of_pos_right _ h1

/-- **The aligned sum or difference** (see the module doc). -/
theorem addNormalized_eq (s sub : Bool) {aExp aSig bExp bSig : BitVec 64} {Ma Mb : Nat}
    {XaI XbI : Int}
    (hMa : (aSig ||| implicitBit).toNat = Ma) (hMa1 : 2 ^ 52 ≤ Ma) (hMa2 : Ma < 2 ^ 53)
    (hMb : (bSig ||| implicitBit).toNat = Mb) (hMb1 : 2 ^ 52 ≤ Mb) (hMb2 : Mb < 2 ^ 53)
    (hXa : aExp.toInt = XaI) (hXb : bExp.toInt = XbI) (hab : XbI ≤ XaI)
    (hab2 : XaI = XbI → Mb ≤ Ma) (hXb1 : -51 ≤ XbI) (hXa2 : XaI ≤ 2046)
    (hga : 2 ^ (1 - XaI).toNat ∣ Ma) (hgb : 2 ^ (1 - XbI).toNat ∣ Mb) :
    addNormalized (BitVec.ofNat 64 (Ieee754.Binary64.signBit s)) sub aExp aSig bExp bSig =
      let V := if sub then 8 * Ma * 2 ^ (XaI - XbI).toNat - 8 * Mb
        else 8 * Ma * 2 ^ (XaI - XbI).toNat + 8 * Mb
      if V = 0 then 0 else roundExact s V (XbI - 1078) := by
  unfold addNormalized
  simp only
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
  have hjle : jam (8 * Mb) k ≤ 8 * Ma := by
    by_cases hk0 : k = 0
    · subst hk0; rw [jam_zero]; have := hab2 (by omega); omega
    · have := jam_le (8 * Mb) k
      have := div_pow_le (B := 8 * Mb) (show 2 ≤ k + 1 by omega)
      simp only [Nat.reducePow] at *; omega
  have hle : 8 * Mb ≤ 8 * Ma * 2 ^ k := by
    by_cases hk0 : k = 0
    · subst hk0; have := hab2 (by omega); simp; omega
    · have : 2 ≤ 2 ^ k := by
        have := Nat.pow_le_pow_right (show 0 < 2 by decide) (show 1 ≤ k by omega); simpa using this
      have : 8 * Ma * 2 ≤ 8 * Ma * 2 ^ k := Nat.mul_le_mul_left _ this
      omega
  have hexp : XaI - (k : Int) - 1078 = XbI - 1078 := by omega
  cases sub
  · simp only [Bool.false_eq_true, ↓reduceIte]
    have hpos : 8 * Ma * 2 ^ k + 8 * Mb ≠ 0 := by omega
    rw [ite_eq_right hpos, ← hexp]
    apply addAligned_add s hXa (by omega) hXa2 (by omega) (by omega) (by omega)
    · rw [BitVec.toNat_add, hA, hB', Nat.mod_eq_of_lt (by omega),
        jam_add _ _ (show 8 * Ma % 2 = 0 by omega)]
    · rw [BitVec.toNat_add, hA, hB', Nat.mod_eq_of_lt (by omega)]
  · simp only [↓reduceIte]
    rw [← hexp]
    apply addAligned_sub s hXa (by omega) hXa2 (by omega) (by omega)
    · rw [hA, hB', jam_sub _ _ (show 8 * Ma % 2 = 0 by omega) hle]
    · rw [hA, hB']
      intro hD0 hsm
      have hk1 : k ≤ 1 := by
        by_cases hk2 : 2 ≤ k
        · exfalso
          have := jam_le (8 * Mb) k
          have := div_pow_le (B := 8 * Mb) (show 3 ≤ k + 1 by omega)
          simp only [Nat.reducePow] at *; omega
        · omega
      have hdv : (8 * Mb) % 2 ^ k = 0 := by
        rcases (show k = 0 ∨ k = 1 by omega) with rfl | rfl <;> simp <;> omega
      have hVd : (8 * Ma * 2 ^ k - 8 * Mb) % 2 ^ k = 0 := by
        rcases (show k = 0 ∨ k = 1 by omega) with rfl | rfl <;> simp <;> omega
      have hDV : 8 * Ma - jam (8 * Mb) k = (8 * Ma * 2 ^ k - 8 * Mb) / 2 ^ k := by
        rw [← jam_sub _ _ (show 8 * Ma % 2 = 0 by omega) hle, jam_of_dvd hVd]
      have hV : 8 * Ma * 2 ^ k - 8 * Mb = (8 * Ma - jam (8 * Mb) k) * 2 ^ k := by
        rw [hDV, Nat.div_mul_cancel (Nat.dvd_of_mod_eq_zero hVd)]
      refine ⟨hV, fun hX7 => ?_⟩
      exact sub_granular hk.symm hab hX7 hga hgb hV.symm hD0

end Builtins.Float.Adddf3
