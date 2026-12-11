import Builtins.Float.Fma.Jam
import Builtins.Float.Fmaf.Norm
import Builtins.Float.Adddf3.Jam

/-!
# `fma`, layer 2: the normalization and the rounding

`fma_norm_eq`: `fmaNorm sh sl e sg` (`Builtins/Float/Fma/Impl.lean`) is the binary64
rounding of `S · 2^(e - 1147)`, `S = sh·2^64 + sl < 2^126`, under the sign bit `sg` (`+0`
for `S = 0`):

* `fma_round_eq`: `fmaRound w e sg` for `w ∈ [2^61, 2^62)` is `roundExact` of
  `w · 2^(e - 1083)` (`fma_rx_normal`, `fma_rx_over`, `fma_rx_sub`, with `rne_add` for the
  bytecode's round-half-to-even by addition);
* `fma_steps_eq`: the steps by 4, 2, 1 shift `w ∈ [2^54, 2^62)` to `[2^61, 2^62)` and
  lower `e` by the shift, and scaling the significand does not change the rounding;
* the top word with the low word's sticky bit is `fmafJamN S 64`, the jam by 64, which
  rounds as `S` does once it is at least `2^54` (`Adddf3.roundExact_jam`): directly when
  `sh ≥ 2^54`, else after the cold path's shifts by 62 (a zero top word), 32, 16, 8, the
  low word's top bits shifted in after the top word (`fma_funnel_eq`).
-/

namespace Builtins.Float.Fma

open Ieee754
open Ieee754.Binary64 (shiftRightRNE log2_eq_of_bounds log2_bounds roundExact_mul_pow)
open Builtins.Float.Muldf3 (shl shr)
open Builtins.Float.Fmaf (fmafJamN fmaf_shr_toNat fmaf_half_toNat fmaf_and1_toNat)

/-- The sign bit of a binary64 as a register: `2^63` or `0`. -/
def sgBits64 (s : Bool) : BitVec 64 := BitVec.ofNat 64 (Binary64.signBit s)

theorem sgBits64_toNat (s : Bool) : (sgBits64 s).toNat = Binary64.signBit s := by
  cases s <;> rfl

theorem fma_signBit_le (s : Bool) : Binary64.signBit s ≤ 2 ^ 63 := by
  cases s <;> simp [Binary64.signBit]

/-- `v ||| sgBits64 s` for `v < 2^63` is the sum. -/
theorem fma_or_sgBits_toNat (v : BitVec 64) (s : Bool) (hv : v.toNat < 2 ^ 63) :
    (v ||| sgBits64 s).toNat = v.toNat + Binary64.signBit s := by
  rw [BitVec.toNat_or, sgBits64_toNat]
  cases s
  · simp [Binary64.signBit]
  · simp only [Binary64.signBit, ite_true]
    exact Nat.or_two_pow_eq_add_of_lt hv

/-! ## The rounding -/

/-- The subnormal rounding (`e < 0`, as `e.toNat + B = 2^64`; the shift
`k = min (9 - e) 63`). -/
theorem fma_round_sub (s : Bool) (w e : BitVec 64) (h1 : 2 ^ 61 ≤ w.toNat) (h2 : w.toNat < 2 ^ 62)
    (B : Nat) (hB : e.toNat + B = 2 ^ 64) (_hB1 : 1 ≤ B) (hB2 : B ≤ 4000) :
    fmaRound w e (sgBits64 s) = Binary64.roundExact s w.toNat (-(B : Int) - 1083) := by
  have hen := e.isLt
  unfold fmaRound
  have hc1 : ¬ (e < 0x7fe#64) := by bv_omega
  have hc2 : (0xffffffffffffffff#64).slt e = false := by
    rw [BitVec.slt_eq_decide, BitVec.toInt_eq_toNat_cond e]
    simp only [decide_eq_false_iff_not]
    rw [show (0xffffffffffffffff#64).toInt = -1 from rfl]
    split <;> omega
  rw [ite_eq_right hc1, hc2]
  simp only [Bool.false_eq_true, ↓reduceIte]
  generalize hk : (if 9#64 - e < 0x3f#64 then 9#64 - e else 0x3f#64) = k
  have hkv : k.toNat = min (9 + B) 63 := by
    rw [← hk]; split <;> bv_omega
  have hk10 : 10 ≤ k.toNat := by omega
  have hk64 : k.toNat < 64 := by omega
  have hhalf := fmaf_half_toNat k (by omega) hk64
  have hhp := Nat.two_pow_pos (k.toNat - 1)
  have hhb : 2 ^ (k.toNat - 1) ≤ 2 ^ 62 := Nat.pow_le_pow_right (by decide) (by omega)
  have hsum : (w + (shl 1#64 k >>> 1) + (shr w k &&& 1#64) + 0xffffffffffffffff#64).toNat =
      w.toNat + (2 ^ (k.toNat - 1) - 1) + w.toNat / 2 ^ k.toNat % 2 := by
    have hl := fmaf_and1_toNat (shr w k)
    rw [fmaf_shr_toNat w k hk64] at hl
    have : w.toNat / 2 ^ k.toNat % 2 ≤ 1 := by omega
    rw [BitVec.toNat_add, BitVec.toNat_add, BitVec.toNat_add, hhalf, hl]
    simp only [BitVec.toNat_ofNat]
    omega
  have hr : (shr (w + (shl 1#64 k >>> 1) + (shr w k &&& 1#64) + 0xffffffffffffffff#64) k).toNat =
      shiftRightRNE w.toNat k.toNat := by
    rw [fmaf_shr_toNat _ k hk64, hsum]
    exact Builtins.Float.rne_add _ _ (by omega)
  -- `k` against the model's `9 + B`
  have hrne : shiftRightRNE w.toNat k.toNat =
      shiftRightRNE w.toNat (-1074 - (-(B : Int) - 1083)).toNat := by
    by_cases hlt : 9 + B ≤ 63
    · rw [show k.toNat = (-1074 - (-(B : Int) - 1083)).toNat by omega]
    · rw [Builtins.Float.shiftRightRNE_small _ _ (by omega)
          (Nat.lt_of_lt_of_le h2 (Nat.pow_le_pow_right (by decide) (by omega))),
        Builtins.Float.shiftRightRNE_small _ _ (by omega)
          (Nat.lt_of_lt_of_le h2 (Nat.pow_le_pow_right (by decide) (by omega)))]
  have hrle : shiftRightRNE w.toNat k.toNat ≤ 2 ^ 52 := by
    have := Binary64.shiftRightRNE_le w.toNat k.toNat
    have : w.toNat / 2 ^ k.toNat < 2 ^ 52 := by
      rw [Nat.div_lt_iff_lt_mul (Nat.two_pow_pos _)]
      calc w.toNat < 2 ^ 62 := h2
        _ = 2 ^ 52 * 2 ^ 10 := by rw [← Nat.pow_add]
        _ ≤ 2 ^ 52 * 2 ^ k.toNat := Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by decide) hk10)
    omega
  have hsb := fma_signBit_le s
  rw [fma_rx_sub s (-(B : Int) - 1083) h1 h2 (by omega), ← hrne]
  apply BitVec.eq_of_toNat_eq
  rw [fma_or_sgBits_toNat _ _ (by rw [hr]; omega), hr, BitVec.toNat_ofNat,
    Nat.mod_eq_of_lt (by omega)]
  omega

/-- The overflow (`2046 ≤ e < 2^63`): `±∞`. -/
theorem fma_round_over (s : Bool) (w e : BitVec 64) (h1 : 2 ^ 61 ≤ w.toNat) (h2 : w.toNat < 2 ^ 62)
    (hb1 : 2046 ≤ e.toNat) (hb2 : e.toNat < 2 ^ 63) :
    fmaRound w e (sgBits64 s) = Binary64.roundExact s w.toNat ((e.toNat : Int) - 1083) := by
  unfold fmaRound
  have hc1 : ¬ (e < 0x7fe#64) := by bv_omega
  have hc2 : (0xffffffffffffffff#64).slt e = true := by
    rw [BitVec.slt_eq_decide, BitVec.toInt_eq_toNat_cond e]
    simp only [decide_eq_true_eq]
    rw [show (0xffffffffffffffff#64).toInt = -1 from rfl]
    split <;> omega
  rw [ite_eq_right hc1, hc2]
  simp only [↓reduceIte]
  rw [fma_rx_over s h1 h2 hb1]
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.or_comm, fma_or_sgBits_toNat _ _ (by simp)]
  cases s <;> simp [Binary64.infBits, Binary64.signBit]

/-- The normal rounding (`e ≤ 2045`). -/
theorem fma_round_normal (s : Bool) (w e : BitVec 64) (h1 : 2 ^ 61 ≤ w.toNat)
    (h2 : w.toNat < 2 ^ 62) (hb : e.toNat ≤ 2045) :
    fmaRound w e (sgBits64 s) = Binary64.roundExact s w.toNat ((e.toNat : Int) - 1083) := by
  unfold fmaRound
  have hc1 : e < 0x7fe#64 := by bv_omega
  rw [ite_eq_left hc1]
  have hl := fmaf_and1_toNat (w >>> 9)
  rw [BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow] at hl
  have hnum : (w + (w >>> 9 &&& 1#64) + 0xff#64).toNat =
      w.toNat + (2 ^ (9 - 1) - 1) + w.toNat / 2 ^ 9 % 2 := by
    rw [BitVec.toNat_add, BitVec.toNat_add, hl]
    simp only [BitVec.toNat_ofNat]
    have : w.toNat / 2 ^ 9 % 2 ≤ 1 := by omega
    omega
  have hround : ((w + (w >>> 9 &&& 1#64) + 0xff#64) >>> 9).toNat = shiftRightRNE w.toNat 9 := by
    rw [BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow, hnum]
    exact Builtins.Float.rne_add _ _ (by decide)
  have hr1 := Binary64.shiftRightRNE_le w.toNat 9
  have hr2 : w.toNat / 2 ^ 9 < 2 ^ 53 := (Nat.div_lt_iff_lt_mul (Nat.two_pow_pos _)).2 (by omega)
  have hexp : (e <<< 52).toNat = e.toNat * 2 ^ 52 := by
    rw [BitVec.toNat_shiftLeft, Nat.shiftLeft_eq]
    apply Nat.mod_eq_of_lt
    omega
  have hsb := fma_signBit_le s
  rw [fma_rx_normal s h1 h2 hb]
  apply BitVec.eq_of_toNat_eq
  have hv : ((w + (w >>> 9 &&& 1#64) + 0xff#64) >>> 9 + e <<< 52).toNat =
      shiftRightRNE w.toNat 9 + e.toNat * 2 ^ 52 := by
    rw [BitVec.toNat_add, hround, hexp]
    apply Nat.mod_eq_of_lt
    omega
  rw [fma_or_sgBits_toNat _ _ (by rw [hv]; omega), hv, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  omega

/-- `fmaRound` for any small `e`: the rounding of `w · 2^(e - 1083)`. -/
theorem fma_round_eq (s : Bool) (w e : BitVec 64) (h1 : 2 ^ 61 ≤ w.toNat) (h2 : w.toNat < 2 ^ 62)
    (hb1 : -4000 ≤ e.toInt) (hb2 : e.toInt ≤ 4000) :
    fmaRound w e (sgBits64 s) = Binary64.roundExact s w.toNat (e.toInt - 1083) := by
  have hbe := BitVec.toInt_eq_toNat_cond e
  have hbn := e.isLt
  by_cases hn : e.toInt < 0
  · rw [fma_round_sub s w e h1 h2 (-e.toInt).toNat (by split at hbe <;> omega) (by omega) (by omega)]
    congr 1; omega
  · have hpos : e.toInt = e.toNat := by split at hbe <;> omega
    rw [hpos]
    by_cases hov : 2046 ≤ e.toNat
    · exact fma_round_over s w e h1 h2 hov (by split at hbe <;> omega)
    · exact fma_round_normal s w e h1 h2 (by omega)

/-! ## The steps by 4, 2, 1 -/

/-- Shifting the significand left by `j` and lowering `e` by `j` (`cj = -j`) does not
change the rounding. -/
theorem fma_shift_case (s : Bool) (x e cj : BitVec 64) (j : Nat) (hcj : cj.toInt = -(j : Int))
    (hj : j ≤ 64) (hx : x.toNat * 2 ^ j < 2 ^ 64) (hb1 : -5000 ≤ e.toInt) (hb2 : e.toInt ≤ 5000) :
    (x <<< j).toNat = x.toNat * 2 ^ j ∧ (e + cj).toInt = e.toInt - j ∧
    Binary64.roundExact s (x <<< j).toNat ((e + cj).toInt - 1083) =
      Binary64.roundExact s x.toNat (e.toInt - 1083) := by
  have hsh : (x <<< j).toNat = x.toNat * 2 ^ j := by
    rw [BitVec.toNat_shiftLeft, Nat.shiftLeft_eq, Nat.mod_eq_of_lt hx]
  have hbe : (e + cj).toInt = e.toInt - j :=
    by rw [Muldf3.toInt_add_const rfl cj (by omega) (by omega) (by omega) (by omega), hcj]; omega
  refine ⟨hsh, hbe, ?_⟩
  rw [hsh, hbe, show e.toInt - (j : Int) - 1083 = (e.toInt - 1083) - j by omega, roundExact_mul_pow]

theorem fma_step1_eq (s : Bool) (x e : BitVec 64) (h1 : 2 ^ 60 ≤ x.toNat) (h2 : x.toNat < 2 ^ 62)
    (hb1 : -3999 ≤ e.toInt) (hb2 : e.toInt ≤ 4000) :
    fmaStep1 x e (sgBits64 s) = Binary64.roundExact s x.toNat (e.toInt - 1083) := by
  unfold fmaStep1
  split
  · exact fma_round_eq s x e (by bv_omega) h2 (by omega) (by omega)
  · rename_i h
    obtain ⟨hs, hb, hr⟩ := fma_shift_case s x e 0xffffffffffffffff#64 1 rfl (by omega) (by omega)
      (by omega) (by omega)
    rw [fma_round_eq s _ _ (by rw [hs]; bv_omega) (by rw [hs]; bv_omega) (by omega) (by omega), hr]

theorem fma_step2_eq (s : Bool) (x e : BitVec 64) (h1 : 2 ^ 58 ≤ x.toNat) (h2 : x.toNat < 2 ^ 62)
    (hb1 : -3997 ≤ e.toInt) (hb2 : e.toInt ≤ 4000) :
    fmaStep2 x e (sgBits64 s) = Binary64.roundExact s x.toNat (e.toInt - 1083) := by
  unfold fmaStep2
  split
  · exact fma_step1_eq s x e (by bv_omega) h2 (by omega) (by omega)
  · rename_i h
    obtain ⟨hs, hb, hr⟩ := fma_shift_case s x e 0xfffffffffffffffe#64 2 rfl (by omega) (by bv_omega)
      (by omega) (by omega)
    rw [fma_step1_eq s _ _ (by rw [hs]; bv_omega) (by rw [hs]; bv_omega) (by omega) (by omega), hr]

/-- **The steps.** `fmaSteps w e sg`, `w ∈ [2^54, 2^62)`, is the binary64 rounding of
`w · 2^(e - 1083)` under the sign `s`. -/
theorem fma_steps_eq (s : Bool) (x e : BitVec 64) (h1 : 2 ^ 54 ≤ x.toNat) (h2 : x.toNat < 2 ^ 62)
    (hb1 : -3993 ≤ e.toInt) (hb2 : e.toInt ≤ 4000) :
    fmaSteps x e (sgBits64 s) = Binary64.roundExact s x.toNat (e.toInt - 1083) := by
  unfold fmaSteps
  split
  · exact fma_step2_eq s x e (by bv_omega) h2 (by omega) (by omega)
  · rename_i h
    obtain ⟨hs, hb, hr⟩ := fma_shift_case s x e 0xfffffffffffffffc#64 4 rfl (by omega) (by bv_omega)
      (by omega) (by omega)
    rw [fma_step2_eq s _ _ (by rw [hs]; bv_omega) (by rw [hs]; bv_omega) (by omega) (by omega), hr]

/-! ## The top word with the low word's sticky bit -/

/-- `fmafJamN` is `Adddf3.jam`. -/
theorem fma_jamN_eq_jam (v k : Nat) : fmafJamN v k = Adddf3.jam v k := rfl

/-- Rounding `S` at `E` is rounding `W = fmafJamN S 64` at `E + 64` once `W ≥ 2^54`. -/
theorem fma_rx_jam64 (s : Bool) (S : Nat) (E : Int) (h : 2 ^ 54 ≤ fmafJamN S 64) :
    Binary64.roundExact s S E = Binary64.roundExact s (fmafJamN S 64) (E + 64) := by
  rw [fma_jamN_eq_jam] at h ⊢
  rw [← Adddf3.roundExact_jam s S 64 (E + 64) h]
  congr 1; omega

/-- The bit `sl ≠ 0`. -/
theorem fma_stk_toNat (sl : BitVec 64) :
    (if sl ≠ 0#64 then 1#64 else 0#64).toNat = if sl.toNat = 0 then 0 else 1 := by
  by_cases h : sl = 0#64
  · subst h; rfl
  · have : sl.toNat ≠ 0 := fun h' => h (BitVec.eq_of_toNat_eq h')
    rw [ite_eq_left h, ite_eq_right this]; rfl

/-- The hot path's word: the top word with the low word's sticky bit is the jam by 64. -/
theorem fma_hot_word (sh sl : BitVec 64) :
    (sh ||| (if sl ≠ 0#64 then 1#64 else 0#64)).toNat = fmafJamN (sh.toNat * 2 ^ 64 + sl.toNat) 64 := by
  have h := fma_jamN_high sh.toNat sl.toNat 0 sl.isLt
  rw [Nat.zero_add] at h
  rw [h, BitVec.toNat_or, fma_stk_toNat]
  unfold fmafJamN
  rw [Nat.mod_one, ite_eq_left rfl, Nat.or_zero, Nat.pow_zero, Nat.div_one]

/-! ## The cold path -/

/-- The funnel's word: `sh' = sh·2^N` with the low word's top `N` bits after it and the
rest of the low word as a sticky bit, the jam by 64 of `(sh·2^64 + sl)·2^N`. -/
theorem fma_funnel_word (sh' sl n : BitVec 64) (N sh : Nat) (hN : n.toNat = N) (hN63 : N ≤ 63)
    (hsh : sh'.toNat = sh * 2 ^ N) :
    (shr (sl >>> 1) ((0x3f#64 - n) <<< 32 >>> 32) ||| sh' |||
        (if shl sl n ≠ 0#64 then 1#64 else 0#64)).toNat =
      fmafJamN ((sh * 2 ^ 64 + sl.toNat) * 2 ^ N) 64 := by
  have hm : ((0x3f#64 - n) <<< 32 >>> 32).toNat = 63 - N := by
    rw [Builtins.Mul64.toNat_lo32, BitVec.toNat_sub]
    simp only [BitVec.toNat_ofNat]
    omega
  have hsr : (shr (sl >>> 1) ((0x3f#64 - n) <<< 32 >>> 32)).toNat = sl.toNat / 2 ^ (64 - N) := by
    rw [fmaf_shr_toNat _ _ (by omega), hm, BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow,
      Nat.div_div_eq_div_mul, ← Nat.pow_add]
    congr 2; omega
  have hsl : (shl sl n).toNat = sl.toNat * 2 ^ N % 2 ^ 64 := by
    simp only [shl, BitVec.toNat_shiftLeft, hN, Nat.shiftLeft_eq, Nat.mod_eq_of_lt (show N < 64 by omega)]
  have hst : (if shl sl n ≠ 0#64 then 1#64 else 0#64).toNat =
      if sl.toNat * 2 ^ N % 2 ^ 64 = 0 then 0 else 1 := by
    rw [fma_stk_toNat, hsl]
  -- the value in words
  have hpN := Nat.two_pow_pos N
  have hq : sl.toNat / 2 ^ (64 - N) < 2 ^ N := by
    rw [Nat.div_lt_iff_lt_mul (Nat.two_pow_pos _), ← Nat.pow_add]
    exact Nat.lt_of_lt_of_le sl.isLt (Nat.pow_le_pow_right (by decide) (by omega))
  have hV : (sh * 2 ^ 64 + sl.toNat) * 2 ^ N =
      (sh * 2 ^ N + sl.toNat / 2 ^ (64 - N)) * 2 ^ 64 + sl.toNat * 2 ^ N % 2 ^ 64 := by
    have h1 : sl.toNat * 2 ^ N = sl.toNat * 2 ^ N / 2 ^ 64 * 2 ^ 64 + sl.toNat * 2 ^ N % 2 ^ 64 :=
      (Nat.div_add_mod' _ _).symm
    have h2 : sl.toNat * 2 ^ N / 2 ^ 64 = sl.toNat / 2 ^ (64 - N) := by
      rw [show (2 : Nat) ^ 64 = 2 ^ N * 2 ^ (64 - N) by rw [← Nat.pow_add]; congr 1; omega,
        ← Nat.div_div_eq_div_mul, Nat.mul_div_cancel _ hpN]
    rw [Nat.add_mul, Nat.add_mul, Nat.mul_assoc, Nat.mul_comm (2 ^ 64) (2 ^ N), ← Nat.mul_assoc,
      Nat.add_assoc, ← h2, ← h1]
  have hjam := fma_jamN_high (sh * 2 ^ N + sl.toNat / 2 ^ (64 - N)) (sl.toNat * 2 ^ N % 2 ^ 64) 0
    (Nat.mod_lt _ (by decide))
  rw [Nat.zero_add] at hjam
  rw [hV, hjam, BitVec.toNat_or, BitVec.toNat_or, hsr, hsh, hst]
  unfold fmafJamN
  rw [Nat.mod_one, ite_eq_left rfl, Nat.or_zero, Nat.pow_zero, Nat.div_one, ← Nat.shiftLeft_eq,
    Nat.shiftLeft_add_eq_or_of_lt hq, Nat.or_comm (sh <<< N)]

/-- A word in `[2^54, 2^62)` and its or with a bit. -/
theorem fma_or_bit_lt {H t : Nat} (hH : H < 2 ^ 62) (ht : t ≤ 1) : H ||| t < 2 ^ 62 :=
  Nat.or_lt_two_pow hH (by omega)

/-- The funnel: the jam by 64 of `V·2^N` (in `[2^54, 2^62)`) at `e - N`, then the steps:
the rounding of `V` at `e - 1147`. -/
theorem fma_funnel_eq (s : Bool) (sh' sl n e : BitVec 64) (N sh : Nat) (hN : n.toNat = N)
    (hN63 : N ≤ 63) (hsh : sh'.toNat = sh * 2 ^ N)
    (hW1 : 2 ^ 54 ≤ fmafJamN ((sh * 2 ^ 64 + sl.toNat) * 2 ^ N) 64)
    (hW2 : fmafJamN ((sh * 2 ^ 64 + sl.toNat) * 2 ^ N) 64 < 2 ^ 62)
    (hb1 : -3900 ≤ e.toInt) (hb2 : e.toInt ≤ 3900) :
    fmaFunnel sh' sl n e (sgBits64 s) =
      Binary64.roundExact s (sh * 2 ^ 64 + sl.toNat) (e.toInt - 1147) := by
  unfold fmaFunnel
  have hw := fma_funnel_word sh' sl n N sh hN hN63 hsh
  have he : (e - n).toInt = e.toInt - N :=
    Muldf3.toInt_sub_eq rfl (show n.toInt = N by rw [BitVec.toInt_eq_toNat_cond]; split <;> omega)
      (by omega) (by omega) (by omega) (by omega) rfl
  rw [fma_steps_eq s _ _ (by rw [hw]; exact hW1) (by rw [hw]; exact hW2) (by omega) (by omega),
    hw, he, ← roundExact_mul_pow s _ (e.toInt - 1147) N]
  rw [fma_rx_jam64 s _ _ hW1]
  congr 1; omega

/-- The bounds of the funnel's word, `H = sh·2^N + sl / 2^(64 - N)` or-ed with a bit. -/
theorem fma_funnel_bounds (sh sl N : Nat) (hsl : sl < 2 ^ 64) (hN : N ≤ 62)
    (hlt : sh * 2 ^ N < 2 ^ 62) :
    sh * 2 ^ N ≤ fmafJamN ((sh * 2 ^ 64 + sl) * 2 ^ N) 64 ∧
    sl / 2 ^ (64 - N) ≤ fmafJamN ((sh * 2 ^ 64 + sl) * 2 ^ N) 64 ∧
    fmafJamN ((sh * 2 ^ 64 + sl) * 2 ^ N) 64 < 2 ^ 62 := by
  have hpN := Nat.two_pow_pos N
  have hq : sl / 2 ^ (64 - N) < 2 ^ N := by
    rw [Nat.div_lt_iff_lt_mul (Nat.two_pow_pos _), ← Nat.pow_add]
    exact Nat.lt_of_lt_of_le hsl (Nat.pow_le_pow_right (by decide) (by omega))
  have hV : (sh * 2 ^ 64 + sl) * 2 ^ N =
      (sh * 2 ^ N + sl / 2 ^ (64 - N)) * 2 ^ 64 + sl * 2 ^ N % 2 ^ 64 := by
    have h1 : sl * 2 ^ N = sl * 2 ^ N / 2 ^ 64 * 2 ^ 64 + sl * 2 ^ N % 2 ^ 64 :=
      (Nat.div_add_mod' _ _).symm
    have h2 : sl * 2 ^ N / 2 ^ 64 = sl / 2 ^ (64 - N) := by
      rw [show (2 : Nat) ^ 64 = 2 ^ N * 2 ^ (64 - N) by rw [← Nat.pow_add]; congr 1; omega,
        ← Nat.div_div_eq_div_mul, Nat.mul_div_cancel _ hpN]
    rw [Nat.add_mul, Nat.add_mul, Nat.mul_assoc, Nat.mul_comm (2 ^ 64) (2 ^ N), ← Nat.mul_assoc,
      Nat.add_assoc, ← h2, ← h1]
  have hjam := fma_jamN_high (sh * 2 ^ N + sl / 2 ^ (64 - N)) (sl * 2 ^ N % 2 ^ 64) 0
    (Nat.mod_lt _ (by decide))
  rw [Nat.zero_add] at hjam
  rw [hV, hjam]
  unfold fmafJamN
  rw [Nat.mod_one, ite_eq_left rfl, Nat.or_zero, Nat.pow_zero, Nat.div_one]
  -- `sh·2^N + q` with `q < 2^N`, below `2^62`
  have hsh1 : (sh + 1) * 2 ^ N ≤ 2 ^ 62 := by
    have : sh < 2 ^ (62 - N) := by
      rw [show (2 : Nat) ^ 62 = 2 ^ (62 - N) * 2 ^ N by rw [← Nat.pow_add]; congr 1; omega] at hlt
      exact Nat.lt_of_mul_lt_mul_right hlt
    calc (sh + 1) * 2 ^ N ≤ 2 ^ (62 - N) * 2 ^ N := Nat.mul_le_mul_right _ this
      _ = 2 ^ 62 := by rw [← Nat.pow_add]; congr 1; omega
  rw [Nat.add_mul, Nat.one_mul] at hsh1
  have hH : sh * 2 ^ N + sl / 2 ^ (64 - N) < 2 ^ 62 := by omega
  have hst : (if sl * 2 ^ N % 2 ^ 64 = 0 then 0 else 1) ≤ 1 := by split <;> omega
  refine ⟨Nat.le_trans (Nat.le_add_right _ _) Nat.left_le_or,
    Nat.le_trans (Nat.le_add_left _ _) Nat.left_le_or, fma_or_bit_lt hH hst⟩

/-- The shift by 8 (`e + 305`), then the funnel. -/
theorem fma_cs3_eq (s : Bool) (sh' sl n e : BitVec 64) (N sh : Nat) (hN : n.toNat = N)
    (hN48 : N ≤ 48) (hsh : sh'.toNat = sh * 2 ^ N) (hlt : sh * 2 ^ N < 2 ^ 62)
    (h1 : 1 ≤ sh → 2 ^ 46 ≤ sh * 2 ^ N) (h0 : sh = 0 → N = 48 ∧ 2 ^ 62 ≤ sl.toNat)
    (hb1 : -3800 ≤ e.toInt) (hb2 : e.toInt ≤ 3800) :
    fmaCS3 sh' sl n e (sgBits64 s) =
      Binary64.roundExact s (sh * 2 ^ 64 + sl.toNat) (e.toInt - 1147) := by
  unfold fmaCS3
  split
  · rename_i h
    have hsh1 : 1 ≤ sh := by
      rcases Nat.eq_zero_or_pos sh with h' | h'
      · subst h'; rw [Nat.zero_mul] at hsh; exfalso; bv_omega
      · exact h'
    obtain ⟨b1, -, b3⟩ := fma_funnel_bounds sh sl.toNat N sl.isLt (by omega) hlt
    exact fma_funnel_eq s sh' sl n e N sh hN (by omega) hsh (by bv_omega) b3 (by omega) (by omega)
  · rename_i h
    have hlt' : sh * 2 ^ N < 2 ^ 54 := by rw [← hsh]; bv_omega
    have hN' : (n + 8#64).toNat = N + 8 := by rw [BitVec.toNat_add]; simp; omega
    have hsh' : (sh' <<< 8).toNat = sh * 2 ^ (N + 8) := by
      rw [BitVec.toNat_shiftLeft, hsh, Nat.shiftLeft_eq, Nat.pow_add, ← Nat.mul_assoc,
        Nat.mod_eq_of_lt (by omega)]
    have hlt8 : sh * 2 ^ (N + 8) < 2 ^ 62 := by rw [Nat.pow_add, ← Nat.mul_assoc]; omega
    obtain ⟨b1, b2, b3⟩ := fma_funnel_bounds sh sl.toNat (N + 8) sl.isLt (by omega) hlt8
    refine fma_funnel_eq s _ sl _ e (N + 8) sh hN' (by omega) hsh' ?_ b3 (by omega) (by omega)
    rcases Nat.eq_zero_or_pos sh with h' | h'
    · obtain ⟨hN48', hsl⟩ := h0 h'
      have h8 : 64 - (N + 8) = 8 := by omega
      rw [h8] at b2
      have : 2 ^ 54 ≤ sl.toNat / 2 ^ 8 := (Nat.le_div_iff_mul_le (Nat.two_pow_pos _)).2 (by omega)
      omega
    · have := h1 h'
      have : 2 ^ 54 ≤ sh * 2 ^ (N + 8) := by rw [Nat.pow_add, ← Nat.mul_assoc]; omega
      omega

/-- The shift by 16 (`e + 300`). -/
theorem fma_cs2_eq (s : Bool) (sh' sl n e : BitVec 64) (N sh : Nat) (hN : n.toNat = N)
    (hN32 : N = 0 ∨ N = 32) (hsh : sh'.toNat = sh * 2 ^ N) (hlt : sh * 2 ^ N < 2 ^ 62)
    (h1 : 1 ≤ sh → 2 ^ 30 ≤ sh * 2 ^ N) (h0 : sh = 0 → N = 32 ∧ 2 ^ 62 ≤ sl.toNat)
    (hb1 : -3700 ≤ e.toInt) (hb2 : e.toInt ≤ 3700) :
    fmaCS2 sh' sl n e (sgBits64 s) =
      Binary64.roundExact s (sh * 2 ^ 64 + sl.toNat) (e.toInt - 1147) := by
  unfold fmaCS2
  split
  · rename_i h
    have hsh1 : 1 ≤ sh := by
      rcases Nat.eq_zero_or_pos sh with h' | h'
      · subst h'; rw [Nat.zero_mul] at hsh; exfalso; bv_omega
      · exact h'
    exact fma_cs3_eq s sh' sl n e N sh hN (by omega) hsh hlt (fun _ => by bv_omega)
      (fun h' => by omega) (by omega) (by omega)
  · rename_i h
    have hlt' : sh * 2 ^ N < 2 ^ 46 := by rw [← hsh]; bv_omega
    have hN' : (n ||| 0x10#64).toNat = N + 16 := by
      rw [BitVec.toNat_or, hN]
      rcases hN32 with h' | h' <;> subst h' <;> rfl
    have hsh' : (sh' <<< 16).toNat = sh * 2 ^ (N + 16) := by
      rw [BitVec.toNat_shiftLeft, hsh, Nat.shiftLeft_eq, Nat.pow_add, ← Nat.mul_assoc,
        Nat.mod_eq_of_lt (by omega)]
    have hlt16 : sh * 2 ^ (N + 16) < 2 ^ 62 := by rw [Nat.pow_add, ← Nat.mul_assoc]; omega
    refine fma_cs3_eq s _ sl _ e (N + 16) sh hN' (by omega) hsh' hlt16 (fun h' => ?_)
      (fun h' => ?_) (by omega) (by omega)
    · have := h1 h'
      rw [Nat.pow_add, ← Nat.mul_assoc]; omega
    · obtain ⟨hN', hsl⟩ := h0 h'; omega

/-- The shift by 32 (`e + 296`), from a top word below `2^62`. -/
theorem fma_cs1_eq (s : Bool) (sh sl e : BitVec 64) (hlt : sh.toNat < 2 ^ 62)
    (h0 : sh.toNat = 0 → 2 ^ 62 ≤ sl.toNat) (hb1 : -3600 ≤ e.toInt) (hb2 : e.toInt ≤ 3600) :
    fmaCS1 sh sl e (sgBits64 s) =
      Binary64.roundExact s (sh.toNat * 2 ^ 64 + sl.toNat) (e.toInt - 1147) := by
  unfold fmaCS1
  split
  · rename_i h
    have h30 : 2 ^ 30 ≤ sh.toNat := by bv_omega
    have := fma_cs2_eq s sh sl 0#64 e 0 sh.toNat rfl (Or.inl rfl) (by rw [Nat.pow_zero, Nat.mul_one])
      (by rw [Nat.pow_zero, Nat.mul_one]; exact hlt) (fun _ => by rw [Nat.pow_zero, Nat.mul_one]; exact h30)
      (fun h' => by omega) (by omega) (by omega)
    exact this
  · rename_i h
    have hlt' : sh.toNat < 2 ^ 30 := by bv_omega
    have hsh' : (sh <<< 32).toNat = sh.toNat * 2 ^ 32 := by
      rw [BitVec.toNat_shiftLeft, Nat.shiftLeft_eq, Nat.mod_eq_of_lt (by omega)]
    exact fma_cs2_eq s _ sl 0x20#64 e 32 sh.toNat rfl (Or.inr rfl) hsh' (by omega)
      (fun _ => by omega) (fun h' => ⟨rfl, h0 h'⟩) (by omega) (by omega)

/-- From `e + 284`: a top word below `2^54`. -/
theorem fma_cold_norm_eq (s : Bool) (sh sl e : BitVec 64) (hlt : sh.toNat < 2 ^ 54)
    (hb1 : -3400 ≤ e.toInt) (hb2 : e.toInt ≤ 3400) :
    fmaColdNorm sh sl e (sgBits64 s) =
      if sh.toNat * 2 ^ 64 + sl.toNat = 0 then 0#64
      else Binary64.roundExact s (sh.toNat * 2 ^ 64 + sl.toNat) (e.toInt - 1147) := by
  unfold fmaColdNorm
  by_cases hz : sl ||| sh = 0#64
  · rw [ite_eq_left hz]
    rw [BitVec.or_eq_zero_iff] at hz
    rw [ite_eq_left (by rw [hz.1, hz.2]; rfl)]
  · rw [ite_eq_right hz]
    have hV : sh.toNat * 2 ^ 64 + sl.toNat ≠ 0 := by
      intro h; apply hz; rw [BitVec.or_eq_zero_iff]
      constructor <;> apply BitVec.eq_of_toNat_eq <;> simp <;> (try omega)
    rw [ite_eq_right hV]
    by_cases h0 : sh ≠ 0#64
    · rw [ite_eq_left h0]
      exact fma_cs1_eq s sh sl e (by omega) (fun h => absurd (BitVec.eq_of_toNat_eq h) h0)
        (by omega) (by omega)
    · rw [ite_eq_right h0]
      have hsh0 : sh.toNat = 0 := by simp at h0; rw [h0]; rfl
      have hsl0 : sl.toNat ≠ 0 := by omega
      have he : (e + 0xffffffffffffffc2#64).toInt = e.toInt - 62 :=
        Muldf3.toInt_add_const rfl _ (by omega) (by omega) (by decide) (by decide)
      have hs1 : (sl >>> 2).toNat = sl.toNat / 4 := by
        rw [BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow]
      have hs2 : (sl <<< 62).toNat = sl.toNat % 4 * 2 ^ 62 := by
        rw [BitVec.toNat_shiftLeft, Nat.shiftLeft_eq]
        have := sl.isLt
        omega
      rw [fma_cs1_eq s _ _ _ (by rw [hs1]; omega) (fun h => by rw [hs2]; rw [hs1] at h; omega)
        (by omega) (by omega), hs1, hs2, he, hsh0, Nat.zero_mul, Nat.zero_add,
        show sl.toNat / 4 * 2 ^ 64 + sl.toNat % 4 * 2 ^ 62 = sl.toNat * 2 ^ 62 by omega,
        show e.toInt - 62 - 1147 = (e.toInt - 1147) - ((62 : Nat) : Int) by omega,
        roundExact_mul_pow]

/-- **The normalization and rounding.** `fmaNorm sh sl e sg`, `S = sh·2^64 + sl < 2^126`, is
the binary64 rounding of `S · 2^(e - 1147)` under the sign `s`, `+0` for `S = 0`. -/
theorem fma_norm_eq (s : Bool) (sh sl e : BitVec 64) (hlt : sh.toNat < 2 ^ 62)
    (hb1 : -3400 ≤ e.toInt) (hb2 : e.toInt ≤ 3400) :
    fmaNorm sh sl e (sgBits64 s) =
      if sh.toNat * 2 ^ 64 + sl.toNat = 0 then 0#64
      else Binary64.roundExact s (sh.toNat * 2 ^ 64 + sl.toNat) (e.toInt - 1147) := by
  unfold fmaNorm
  by_cases h : 0x3fffffffffffff#64 < sh
  · rw [ite_eq_left h]
    have h54 : 2 ^ 54 ≤ sh.toNat := by bv_omega
    have hw := fma_hot_word sh sl
    have hst : (if sl ≠ 0#64 then 1#64 else 0#64).toNat ≤ 1 := by
      rw [fma_stk_toNat]; split <;> omega
    have hw2 : (sh ||| (if sl ≠ 0#64 then 1#64 else 0#64)).toNat < 2 ^ 62 := by
      rw [BitVec.toNat_or]; exact fma_or_bit_lt hlt hst
    have hw1 : 2 ^ 54 ≤ (sh ||| (if sl ≠ 0#64 then 1#64 else 0#64)).toNat := by
      rw [BitVec.toNat_or]; exact Nat.le_trans h54 Nat.left_le_or
    have hne : sh.toNat * 2 ^ 64 + sl.toNat ≠ 0 := by omega
    rw [ite_eq_right hne, fma_steps_eq s _ _ hw1 hw2 (by omega) (by omega), hw,
      fma_rx_jam64 s (sh.toNat * 2 ^ 64 + sl.toNat) _ (by rw [← hw]; exact hw1)]
    congr 1; omega
  · rw [ite_eq_right h]
    exact fma_cold_norm_eq s sh sl e (by bv_omega) hb1 hb2

end Builtins.Float.Fma
