import Builtins.Float.Divsf3.Impl
import Builtins.Float.Divsf3.Round
import Builtins.Float.Truncdfsf2Math
import Builtins.Float.Divdf3.Pack
import Builtins.Float.Divdf3.Norm

/-!
# `__divsf3`, layer 2: the division and the packing (proved)

`tail18_eq`: from the join `e + 18` on, the transcription returns the binary32 rounding
of the quotient `Q = ⌊N·2^24 / D⌋` with its sticky bit `[N·2^24 mod D ≠ 0]`, at the
exponent `eI - 151`, where `N ∈ [D, 2D)` and `D ∈ [2^23, 2^24)` are the significands and
`eI·2^23` is the register `e = xa - xb + (126 << 23)`:

* `0 ≤ eI ≤ 253`, a normal result: `((Q + 1) >> 1) + e`. A quotient of two 24-bit
  significands is never a tie at its last bit (`no_tie`: an odd `Q` with
  `N·2^24 = Q·D` needs `2^24 ∣ D`), so a set round bit always rounds up, and
  `Q ≤ 2^25 - 2` (`q_le`), so the significand never carries into the exponent;
* `eI ≥ 254`: `±∞`;
* `eI ≤ -25`: below half the smallest subnormal, `±0`;
* `-24 ≤ eI ≤ -1`: subnormal (or the smallest normal, by a carry), `2Q + sticky`
  rounded off by `2 - eI` bits by adding `2^(1 - eI) - 1` and the kept lsb (`rne_add`).
  The sticky bit is the bytecode's `Q·D mod 2^24 ≠ 0` (`sticky_iff`).
-/

namespace Builtins.Float.Divsf3

open Ieee754.Binary64 (shiftRightRNE roundMant log2_eq_of_bounds shiftRightRNE_le shiftRightRNE_ge
  shiftRightRNE_eq_add)
open Builtins.Float (rne_add toNat_or_bit31)
open Builtins.Float.Divdf3 (toNat_of_toInt toInt_of_toNat lowMask_table)

/-! ## Facts about the quotient -/

/-- A quotient of significands in `[2^23, 2^24)` is never a tie at its last bit. -/
theorem no_tie {N D Q : Nat} (hD : D < 2 ^ 24) (hD0 : 0 < D) (hQ : N * 2 ^ 24 = Q * D)
    (hodd : Q % 2 = 1) : False := by
  have h2 : Nat.Coprime 2 Q := by
    rw [Nat.coprime_iff_gcd_eq_one, Nat.gcd_rec, hodd, Nat.gcd_one_left]
  have hc : Nat.Coprime (2 ^ 24) Q := Nat.Coprime.pow_left 24 h2
  have hdvd : 2 ^ 24 ∣ Q * D := ⟨N, by rw [← hQ, Nat.mul_comm]⟩
  have := Nat.le_of_dvd hD0 (hc.dvd_of_dvd_mul_left hdvd)
  omega

/-- With `N < 2D`, the quotient `⌊N·2^24 / D⌋` is at most `2^25 - 2`. -/
theorem q_le {N D : Nat} (hD : D < 2 ^ 24) (hN : N < 2 * D) : N * 2 ^ 24 / D ≤ 2 ^ 25 - 2 := by
  have hD0 : 0 < D := by omega
  apply Nat.le_of_lt_succ
  apply (Nat.div_lt_iff_lt_mul hD0).2
  -- `N·2^24 ≤ (2D - 1)·2^24 < (2^25 - 1)·D`
  simp only [Nat.reducePow] at *
  omega

/-- The bytecode's sticky test: `Q·D mod 2^24 = 0` exactly when `D ∣ N·2^24`. -/
theorem sticky_iff {N D : Nat} (hD : D < 2 ^ 24) (hD0 : 0 < D) :
    (N * 2 ^ 24 / D * D) % 2 ^ 24 = 0 ↔ N * 2 ^ 24 % D = 0 := by
  have hdm := Nat.div_add_mod (N * 2 ^ 24) D
  have hr := Nat.mod_lt (N * 2 ^ 24) hD0
  generalize N * 2 ^ 24 / D = Q at hdm
  generalize hR : N * 2 ^ 24 % D = R at hdm hr
  -- `Q·D = N·2^24 - R`
  have hQD : Q * D + R = N * 2 ^ 24 := by rw [Nat.mul_comm]; exact hdm
  constructor
  · intro h
    -- `Q·D ≡ -R (mod 2^24)` with `0 ≤ R < 2^24`
    have : (Q * D + R) % 2 ^ 24 = R % 2 ^ 24 := by
      rw [Nat.add_mod, h, Nat.zero_add, Nat.mod_mod]
    rw [hQD, Nat.mul_mod_left, Nat.mod_eq_of_lt (by omega)] at this
    omega
  · intro h
    rw [h, Nat.add_zero] at hQD
    rw [hQD, Nat.mul_mod_left]

/-! ## Rounding the quotient -/

/-- A normal result: the quotient-plus-sticky `2Q + st` rounded off by two bits is
`(Q + 1) / 2` (no ties), packed under the exponent field `eI + 1`. -/
theorem roundExact32_normal_q (s : Bool) {Q st : Nat} {eI : Int} (hQ1 : 2 ^ 24 ≤ Q)
    (hQ2 : Q ≤ 2 ^ 25 - 2) (hst : st ≤ 1) (htie : Q % 2 = 1 → st = 1) (he1 : 0 ≤ eI)
    (he2 : eI ≤ 253) :
    Ieee754.Binary32.roundExact s (2 * Q + st) (eI - 151) =
      BitVec.ofNat 32 (Ieee754.Binary32.signBit s + (eI.toNat * 2 ^ 23 + (Q + 1) / 2)) := by
  have hlog : Nat.log2 (2 * Q + st) = 25 := log2_eq_of_bounds (by omega) (by omega)
  rw [roundExact32_eq_roundMant, ite_eq_right (by omega), hlog]
  have hq : Ieee754.Binary32.quantum (((25 : Nat) : Int) + (eI - 151)) = eI - 149 := by
    unfold Ieee754.Binary32.quantum; omega
  have hm : roundMant (2 * Q + st) (eI - 151) (eI - 149) = (Q + 1) / 2 := by
    unfold roundMant
    rw [ite_eq_right (by omega), show (eI - 149 - (eI - 151)).toNat = 2 by omega,
      shiftRightRNE_eq_add _ (by decide)]
    have h4 : (2 * Q + st) / 2 ^ 2 = Q / 2 := by omega
    have h5 : (2 * Q + st) % 2 ^ 2 = 2 * (Q % 2) + st := by omega
    rw [h4, h5]
    rcases Nat.mod_two_eq_zero_or_one Q with h | h
    · rw [ite_eq_right (by omega)]; omega
    · have := htie h
      rw [ite_eq_left (by omega)]; omega
  rw [hq, hm, ite_eq_right (by omega)]
  unfold Ieee754.Binary32.pack
  rw [ite_eq_right (by omega), ite_eq_right (by omega)]
  exact congrArg (BitVec.ofNat 32) (by omega)

/-- An overflow: `eI ≥ 254` gives `±∞`. -/
theorem roundExact32_huge_q (s : Bool) {Q st : Nat} {eI : Int} (hQ1 : 2 ^ 24 ≤ Q)
    (hQ2 : Q ≤ 2 ^ 25 - 2) (hst : st ≤ 1) (he : 254 ≤ eI) :
    Ieee754.Binary32.roundExact s (2 * Q + st) (eI - 151) = Ieee754.Binary32.infBits s := by
  have hlog : Nat.log2 (2 * Q + st) = 25 := log2_eq_of_bounds (by omega) (by omega)
  rw [roundExact32_eq_roundMant, ite_eq_right (by omega), hlog]
  have hq : Ieee754.Binary32.quantum (((25 : Nat) : Int) + (eI - 151)) = eI - 149 := by
    unfold Ieee754.Binary32.quantum; omega
  rw [hq]
  have hm : roundMant (2 * Q + st) (eI - 151) (eI - 149) ≤ 2 ^ 24 ∧
      2 ^ 23 ≤ roundMant (2 * Q + st) (eI - 151) (eI - 149) := by
    unfold roundMant
    rw [ite_eq_right (by omega), show (eI - 149 - (eI - 151)).toNat = 2 by omega]
    have := shiftRightRNE_le (2 * Q + st) 2
    have := shiftRightRNE_ge (2 * Q + st) 2
    simp only [Nat.reducePow] at *
    omega
  generalize roundMant (2 * Q + st) (eI - 151) (eI - 149) = r at hm
  unfold Ieee754.Binary32.pack
  split
  · rw [ite_eq_right (by omega), ite_eq_left (by omega)]
  · rw [ite_eq_right (by omega), ite_eq_left (by omega)]

/-- A subnormal (or zero) result, `-24 ≤ eI ≤ -1`: `2Q + st` rounded off by
`2 - eI` bits, under the sign. -/
theorem roundExact32_sub_q (s : Bool) {Q st : Nat} {eI : Int} (hQ1 : 2 ^ 24 ≤ Q)
    (hQ2 : Q ≤ 2 ^ 25 - 2) (hst : st ≤ 1) (he1 : -24 ≤ eI) (he2 : eI ≤ -1) :
    Ieee754.Binary32.roundExact s (2 * Q + st) (eI - 151) =
      BitVec.ofNat 32 (Ieee754.Binary32.signBit s + shiftRightRNE (2 * Q + st) (2 - eI).toNat) := by
  have hlog : Nat.log2 (2 * Q + st) = 25 := log2_eq_of_bounds (by omega) (by omega)
  rw [roundExact32_eq_roundMant, ite_eq_right (by omega), hlog]
  have hq : Ieee754.Binary32.quantum (((25 : Nat) : Int) + (eI - 151)) = -149 := by
    unfold Ieee754.Binary32.quantum; omega
  have hm : roundMant (2 * Q + st) (eI - 151) (-149) = shiftRightRNE (2 * Q + st) (2 - eI).toNat := by
    unfold roundMant
    rw [ite_eq_right (by omega)]; congr 1; omega
  rw [hq, hm]
  have hK : 3 ≤ (2 - eI).toNat := by omega
  have hle : shiftRightRNE (2 * Q + st) (2 - eI).toNat ≤ 2 ^ 23 := by
    have := shiftRightRNE_le (2 * Q + st) (2 - eI).toNat
    have h8 : 2 ^ 3 ≤ 2 ^ (2 - eI).toNat := Nat.pow_le_pow_right (by decide) hK
    have : (2 * Q + st) / 2 ^ (2 - eI).toNat < 2 ^ 23 :=
      (Nat.div_lt_iff_lt_mul (Nat.two_pow_pos _)).2 (by
        have := Nat.mul_le_mul_left (2 ^ 23) h8; simp only [Nat.reducePow] at *; omega)
    omega
  generalize shiftRightRNE (2 * Q + st) (2 - eI).toNat = r at hle
  rw [ite_eq_right (by omega)]
  unfold Ieee754.Binary32.pack
  by_cases hr : r < 2 ^ 23
  · rw [ite_eq_left hr]
  · rw [ite_eq_right hr, ite_eq_right (by omega)]
    exact congrArg (BitVec.ofNat 32) (by omega)

/-! ## The bytecode's tail -/

theorem toNat_or_sg (v sg : BitVec 64) (s : Bool) (hv : v.toNat < 2 ^ 31)
    (hsg : sg.toNat = Ieee754.Binary32.signBit s) :
    (v ||| sg).toNat = v.toNat + Ieee754.Binary32.signBit s := by
  rw [toNat_or_bit31 v sg (if s then 1 else 0) hv (by rw [hsg]; cases s <;> rfl)]
  cases s <;> rfl

theorem toNat_setWidth32 (x : Ieee754.Binary32.Bits) : (x.setWidth 64).toNat = x.toNat := by
  simp [BitVec.toNat_setWidth]; omega

theorem setWidth_ofNat32 {v : Nat} (h : v < 2 ^ 32) :
    ((BitVec.ofNat 32 v).setWidth 64).toNat = v := by
  rw [toNat_setWidth32, BitVec.toNat_ofNat, Nat.mod_eq_of_lt h]

theorem signBit_le (s : Bool) : Ieee754.Binary32.signBit s ≤ 2 ^ 31 := by
  cases s <;> simp [Ieee754.Binary32.signBit]

/-- The signed exponent field of `e` (`e >>ₛ 23`), for a register holding `eI · 2^23`. -/
theorem sshr23_toInt {e : BitVec 64} {eI : Int} (he : (e.toNat : Int) = (eI * 2 ^ 23) % 2 ^ 64)
    (h1 : -1000 ≤ eI) (h2 : eI ≤ 1000) : (e.sshiftRight 23).toInt = eI := by
  have hi : e.toInt = eI * 2 ^ 23 := toInt_of_toNat he (by omega) (by omega)
  rw [BitVec.toInt_sshiftRight, hi, Int.shiftRight_eq_div_pow]
  exact Int.mul_ediv_cancel _ (by decide)

/-- **From slot `e + 18`.** The bytecode's division and packing is the binary32 rounding
of the quotient `⌊N·2^24 / D⌋` with its sticky bit, at the exponent `eI - 151`. -/
theorem tail18_eq (s : Bool) {sg xa xb n d : BitVec 64} {N D : Nat} {eI : Int}
    (hsg : sg.toNat = Ieee754.Binary32.signBit s) (hn : n.toNat = N) (hd : d.toNat = D)
    (hD1 : 2 ^ 23 ≤ D) (hD2 : D < 2 ^ 24) (hN1 : D ≤ N) (hN2 : N < 2 * D)
    (he : ((xa - xb + 0x3f000000#64).toNat : Int) = (eI * 2 ^ 23) % 2 ^ 64)
    (he1 : -1000 ≤ eI) (he2 : eI ≤ 1000) :
    tail18 xa xb sg n d = (Ieee754.Binary32.roundExact s (qst N D 24) (eI - 151)).setWidth 64 := by
  have hD0 : 0 < D := by omega
  have hsb := signBit_le s
  -- the quotient
  have hq : ((n <<< 24) / d).toNat = N * 2 ^ 24 / D := by
    rw [BitVec.toNat_udiv, BitVec.toNat_shiftLeft, hn, hd, Nat.shiftLeft_eq,
      Nat.mod_eq_of_lt (by simp only [Nat.reducePow] at *; omega)]
  have hQ1 : 2 ^ 24 ≤ N * 2 ^ 24 / D :=
    (Nat.le_div_iff_mul_le hD0).2 (by rw [Nat.mul_comm]; exact Nat.mul_le_mul_right _ hN1)
  have hQ2 := q_le hD2 hN2
  have htie : (N * 2 ^ 24 / D) % 2 = 1 → (if N * 2 ^ 24 % D = 0 then 0 else 1) = 1 := by
    intro hodd
    by_cases h0 : N * 2 ^ 24 % D = 0
    · exfalso
      have hdm := Nat.div_add_mod (N * 2 ^ 24) D
      rw [h0, Nat.add_zero, Nat.mul_comm] at hdm
      exact no_tie hD2 hD0 hdm.symm hodd
    · rw [ite_eq_right h0]
  unfold qst tail18
  generalize hQ : N * 2 ^ 24 / D = Q at hq hQ1 hQ2 htie
  generalize hst : (if N * 2 ^ 24 % D = 0 then 0 else 1) = st at htie
  have hst1 : st ≤ 1 := by rw [← hst]; split <;> omega
  generalize (n <<< 24) / d = q at hq
  generalize hE : xa - xb + 0x3f000000#64 = e at he
  have hEt : e.toNat < 2 ^ 64 := e.isLt
  apply BitVec.eq_of_toNat_eq
  by_cases hnorm : e < 0x7f000000#64
  · -- a normal result
    rw [ite_eq_left hnorm]
    rw [BitVec.lt_def] at hnorm
    have h0 : 0 ≤ eI := by
      rcases Int.lt_or_le eI 0 with h | h
      · exfalso; simp only [BitVec.toNat_ofNat] at hnorm; omega
      · exact h
    have hb : eI ≤ 253 := by simp only [BitVec.toNat_ofNat] at hnorm; omega
    have hen : e.toNat = eI.toNat * 2 ^ 23 := by omega
    rw [roundExact32_normal_q s hQ1 hQ2 hst1 htie h0 hb, setWidth_ofNat32 (by omega)]
    have hv : (((q + 1#64) >>> 1) + e).toNat = (Q + 1) / 2 + eI.toNat * 2 ^ 23 := by
      rw [BitVec.toNat_add, BitVec.toNat_ushiftRight, BitVec.toNat_add, hq, hen]
      simp only [BitVec.toNat_ofNat, Nat.shiftRight_eq_div_pow]
      omega
    rw [toNat_or_sg _ _ s (by omega) hsg, hv]
    omega
  · rw [ite_eq_right hnorm]
    rw [BitVec.lt_def] at hnorm
    simp only [BitVec.toNat_ofNat] at hnorm
    have hf := sshr23_toInt he he1 he2
    have hout : eI < 0 ∨ 254 ≤ eI := by omega
    by_cases hover : (1#64).slt (e.sshiftRight 23) = true
    · -- an overflow
      rw [ite_eq_left hover]
      rw [BitVec.slt_iff_toInt_lt, hf] at hover
      have h254 : 254 ≤ eI := by
        rcases hout with h | h
        · simp at hover; omega
        · exact h
      rw [roundExact32_huge_q s hQ1 hQ2 hst1 h254]
      rw [show (sg ||| 0x7f800000#64) = (0x7f800000#64 ||| sg) from BitVec.or_comm _ _,
        toNat_or_sg _ _ s (by decide) hsg]
      unfold Ieee754.Binary32.infBits
      rw [setWidth_ofNat32 (by omega)]
      simp only [BitVec.toNat_ofNat]; omega
    · rw [ite_eq_right hover]
      have hover' : ¬ (1 : Int) < eI := by
        intro h; apply hover; rw [BitVec.slt_iff_toInt_lt, hf]; simpa using h
      have hneg : eI < 0 := by omega
      have ht : (1#64 - e.sshiftRight 23).toNat = (1 - eI).toNat := by
        have hfn := toNat_of_toInt hf
        have := (e.sshiftRight 23).isLt
        rw [BitVec.toNat_sub]
        simp only [BitVec.toNat_ofNat]
        omega
      by_cases hzero : 25#64 < 1#64 - e.sshiftRight 23
      · -- below half the smallest subnormal
        rw [ite_eq_left hzero]
        rw [BitVec.lt_def, ht] at hzero
        simp only [BitVec.toNat_ofNat] at hzero
        rw [roundExact32_small s (p := 26) (by omega) (by omega)]
        unfold Ieee754.Binary32.zeroBits
        rw [setWidth_ofNat32 (by omega), hsg]
      · -- subnormal
        rw [ite_eq_right hzero]
        rw [BitVec.lt_def, ht] at hzero
        simp only [BitVec.toNat_ofNat] at hzero
        have hsub1 : -24 ≤ eI := by omega
        rw [roundExact32_sub_q s hQ1 hQ2 hst1 hsub1 (by omega)]
        have hk : (2#64 - e.sshiftRight 23).toNat = (2 - eI).toNat := by
          have hfn := toNat_of_toInt hf
          have := (e.sshiftRight 23).isLt
          rw [BitVec.toNat_sub]
          simp only [BitVec.toNat_ofNat]
          omega
        -- the sticky bit
        have hstB : (if (q * d) &&& 0xffffff#64 = 0#64 then 0#64 else 1#64).toNat = st := by
          have hqd : ((q * d) &&& 0xffffff#64).toNat = Q * D % 2 ^ 24 := by
            rw [BitVec.toNat_and, BitVec.toNat_mul, hq, hd,
              Nat.mod_eq_of_lt (show Q * D < 2 ^ 64 from by
                have := Nat.mul_lt_mul_of_le_of_lt (show Q ≤ 2 ^ 25 by omega) hD2 (by decide)
                simp only [Nat.reducePow] at *; omega),
              show (0xffffff#64).toNat = 2 ^ 24 - 1 from rfl, Nat.and_two_pow_sub_one_eq_mod]
          have hiff := sticky_iff (N := N) hD2 hD0
          rw [hQ] at hiff
          rw [← hst]
          by_cases h0 : N * 2 ^ 24 % D = 0
          · rw [ite_eq_left h0, ite_eq_left (by apply BitVec.eq_of_toNat_eq; rw [hqd]; simpa using hiff.2 h0)]
            rfl
          · rw [ite_eq_right h0, ite_eq_right (by
              intro h; apply h0; apply hiff.1; rw [← hqd, h]; rfl)]
            rfl
        unfold tailSub
        simp only
        generalize (if (q * d) &&& 0xffffff#64 = 0#64 then 0#64 else 1#64) = stB at hstB
        have hw : ((q <<< 1) ||| stB).toNat = 2 * Q + st := by
          rw [BitVec.toNat_or, BitVec.toNat_shiftLeft, hq, hstB, Nat.shiftLeft_eq,
            Nat.mod_eq_of_lt (by omega), Nat.mul_comm, ← Nat.pow_one 2,
            ← Nat.two_pow_add_eq_or_of_lt (by omega)]
        generalize (q <<< 1) ||| stB = w at hw
        generalize hT : (1 - eI).toNat = T at ht
        generalize hK : (2 - eI).toNat = K at hk ⊢
        have hKT : K = T + 1 := by omega
        have hT64 : T < 64 := by omega
        have hK64 : K < 64 := by omega
        have hhalf : ((0xffffffffffffffff#64 <<< ((1#64 - e.sshiftRight 23).toNat % 64)) ^^^
            0xffffffffffffffff#64).toNat = 2 ^ T - 1 := by
          rw [ht, Nat.mod_eq_of_lt hT64]
          exact lowMask_table ⟨T, hT64⟩
        generalize ((0xffffffffffffffff#64 <<< ((1#64 - e.sshiftRight 23).toNat % 64)) ^^^
            0xffffffffffffffff#64) = half at hhalf
        rw [hk, Nat.mod_eq_of_lt hK64]
        have hW : 2 * Q + st < 2 ^ 26 := by omega
        have hpT : 2 ^ T ≤ 2 ^ 25 := Nat.pow_le_pow_right (by decide) (by omega)
        have hpK : 0 < 2 ^ K := Nat.two_pow_pos K
        have hr := rne_add (2 * Q + st) K (by omega)
        rw [show K - 1 = T by omega] at hr
        have hle := shiftRightRNE_le (2 * Q + st) K
        have hdiv : (2 * Q + st) / 2 ^ K ≤ 2 ^ 23 := by
          apply Nat.div_le_of_le_mul
          have : 2 ^ 3 ≤ 2 ^ K := Nat.pow_le_pow_right (by decide) (by omega)
          have := Nat.mul_le_mul_left (2 ^ 23) this
          simp only [Nat.reducePow] at *; omega
        have hv : ((w + half + (w >>> K &&& 1#64)) >>> K).toNat =
            shiftRightRNE (2 * Q + st) K := by
          rw [BitVec.toNat_ushiftRight, BitVec.toNat_add, BitVec.toNat_add, BitVec.toNat_and,
            BitVec.toNat_ushiftRight, hw, hhalf, show (1#64).toNat = 1 from rfl, Nat.and_one_is_mod,
            Nat.shiftRight_eq_div_pow, Nat.shiftRight_eq_div_pow,
            Nat.mod_eq_of_lt (show 2 * Q + st + (2 ^ T - 1) < 2 ^ 64 by
              simp only [Nat.reducePow] at *; omega),
            Nat.mod_eq_of_lt (show 2 * Q + st + (2 ^ T - 1) + (2 * Q + st) / 2 ^ K % 2 < 2 ^ 64 by
              have := Nat.mod_lt ((2 * Q + st) / 2 ^ K) (show 0 < 2 by decide)
              simp only [Nat.reducePow] at *; omega)]
          exact hr
        rw [toNat_or_sg _ _ s (by omega) hsg, hv, setWidth_ofNat32 (by omega)]
        omega

end Builtins.Float.Divsf3
