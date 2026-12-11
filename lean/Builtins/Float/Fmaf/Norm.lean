import Builtins.Float.Fmaf.Impl
import Builtins.Float.Fmaf.Round
import Builtins.Float.Truncdfsf2Math
import Builtins.Float.Muldf3.Pack

/-!
# `fmaf`, layer 2: the normalization and the rounding

`fmaf_norm_eq`: `fmafNorm s e sg` (`Builtins/Float/Fmaf/Impl.lean`) is the binary32
rounding of `s · 2^e` under the sign bit `sg`, zero-extended, for `1 ≤ s < 2^62`:

* `fmaf_round_eq`: `fmafRound n be sg` for `n ∈ [2^61, 2^62)` is `roundExact` of
  `n · 2^(be - 188)` (`fmaf_rx_normal`, `fmaf_rx_over`, `fmaf_rx_sub`, with `rne_add` for
  the bytecode's round-half-to-even by addition);
* the steps of the binary search (`fmafStep1` … `fmafStep15`, `fmafNorm`) shift `s` to
  `[2^61, 2^62)` and lower `be` by the shift (`fmaf_stepN_eq`), and scaling the
  significand does not change the rounding (`fmaf_rx_mul_pow`).
-/

namespace Builtins.Float.Fmaf

open Ieee754
open Ieee754.Binary64 (shiftRightRNE log2_eq_of_bounds log2_bounds)
open Builtins.Float.Muldf3 (shl shr)

/-- The sign bit of a binary32 as a 64-bit register: `2^31` or `0`. -/
def sgBits (s : Bool) : BitVec 64 := BitVec.ofNat 64 (Binary32.signBit s)

theorem sgBits_toNat (s : Bool) : (sgBits s).toNat = Binary32.signBit s := by
  cases s <;> rfl

theorem signBit32_le (s : Bool) : Binary32.signBit s ≤ 2 ^ 31 := by
  cases s <;> simp [Binary32.signBit]

/-- `v ||| sgBits s` for `v < 2^31` is the sum. -/
theorem or_sgBits_toNat (v : BitVec 64) (s : Bool) (hv : v.toNat < 2 ^ 31) :
    (v ||| sgBits s).toNat = v.toNat + Binary32.signBit s := by
  rw [BitVec.toNat_or, sgBits_toNat]
  cases s
  · simp [Binary32.signBit]
  · simp only [Binary32.signBit, ite_true]
    exact Nat.or_two_pow_eq_add_of_lt hv

/-- A 32-bit pattern zero-extended: its value. -/
theorem setWidth32_toNat (x : BitVec 32) : (x.setWidth 64).toNat = x.toNat := by
  simp [BitVec.toNat_setWidth]; omega

theorem ofNat32_setWidth (n : Nat) (h : n < 2 ^ 32) :
    (BitVec.ofNat 32 n).setWidth 64 = BitVec.ofNat 64 n := by
  apply BitVec.eq_of_toNat_eq
  rw [setWidth32_toNat]
  simp only [BitVec.toNat_ofNat]
  omega

/-- A shift by a register below 64. -/
theorem fmaf_shr_toNat (x k : BitVec 64) (hk : k.toNat < 64) :
    (shr x k).toNat = x.toNat / 2 ^ k.toNat := by
  simp only [shr, BitVec.toNat_ushiftRight, Nat.mod_eq_of_lt hk, Nat.shiftRight_eq_div_pow]

theorem fmaf_half_toNat (k : BitVec 64) (hk1 : 1 ≤ k.toNat) (hk : k.toNat < 64) :
    (shl 1#64 k >>> 1).toNat = 2 ^ (k.toNat - 1) := by
  simp only [shl, BitVec.toNat_ushiftRight, BitVec.toNat_shiftLeft, Nat.mod_eq_of_lt hk,
    BitVec.toNat_ofNat, Nat.shiftLeft_eq, Nat.shiftRight_eq_div_pow]
  rw [show 1 % 2 ^ 64 = 1 from rfl, Nat.one_mul,
    Nat.mod_eq_of_lt (Nat.pow_lt_pow_right (by decide) hk),
    show k.toNat = (k.toNat - 1) + 1 by omega, Nat.pow_succ, Nat.mul_div_cancel _ (by decide),
    Nat.add_sub_cancel]

theorem fmaf_and1_toNat (x : BitVec 64) : (x &&& 1#64).toNat = x.toNat % 2 := by
  rw [BitVec.toNat_and, show (1#64).toNat = 2 ^ 1 - 1 from rfl, Nat.and_two_pow_sub_one_eq_mod]

/-! ## The rounding -/

/-- The subnormal rounding (`be ≤ 0`, as `be.toNat = 0` or `≥ 2^63`; the shift
`k = min (39 - be) 63`). -/
theorem fmaf_round_sub (s : Bool) (n be : BitVec 64) (h1 : 2 ^ 61 ≤ n.toNat) (h2 : n.toNat < 2 ^ 62)
    (B : Nat) (hB : be.toNat + B = 2 ^ 64 ∨ (be.toNat = 0 ∧ B = 0)) (hB2 : B ≤ 1000) :
    fmafRound n be (sgBits s) =
      (Binary32.roundExact s n.toNat (-(B : Int) - 188)).setWidth 64 := by
  have hbn := be.isLt
  unfold fmafRound
  have hc1 : ¬ (be + 0xffffffffffffffff#64 < 0xfe#64) := by bv_omega
  have hc2 : (0#64).slt be = false := by
    rw [BitVec.slt_eq_decide, BitVec.toInt_eq_toNat_cond be]
    simp only [BitVec.toInt_zero, decide_eq_false_iff_not]
    split <;> omega
  rw [ite_eq_right hc1, hc2]
  simp only [Bool.false_eq_true, ↓reduceIte]
  generalize hk : (if 0x27#64 - be < 0x3f#64 then 0x27#64 - be else 0x3f#64) = k
  have hkv : k.toNat = min (39 + B) 63 := by
    rw [← hk]; split <;> bv_omega
  have hk39 : 39 ≤ k.toNat := by omega
  have hk64 : k.toNat < 64 := by omega
  have hhalf := fmaf_half_toNat k (by omega) hk64
  have hhp := Nat.two_pow_pos (k.toNat - 1)
  have hhb : 2 ^ (k.toNat - 1) ≤ 2 ^ 62 := Nat.pow_le_pow_right (by decide) (by omega)
  have hsum : (n + (shl 1#64 k >>> 1) + (shr n k &&& 1#64) + 0xffffffffffffffff#64).toNat =
      n.toNat + (2 ^ (k.toNat - 1) - 1) + n.toNat / 2 ^ k.toNat % 2 := by
    have hl := fmaf_and1_toNat (shr n k)
    rw [fmaf_shr_toNat n k hk64] at hl
    have : n.toNat / 2 ^ k.toNat % 2 ≤ 1 := by omega
    rw [BitVec.toNat_add, BitVec.toNat_add, BitVec.toNat_add, hhalf, hl]
    simp only [BitVec.toNat_ofNat]
    omega
  have hr : (shr (n + (shl 1#64 k >>> 1) + (shr n k &&& 1#64) + 0xffffffffffffffff#64) k).toNat =
      shiftRightRNE n.toNat k.toNat := by
    rw [fmaf_shr_toNat _ k hk64, hsum]
    exact rne_add _ _ (by omega)
  -- `k` against the model's `39 + B`
  have hrne : shiftRightRNE n.toNat k.toNat =
      shiftRightRNE n.toNat (-149 - (-(B : Int) - 188)).toNat := by
    by_cases hlt : 39 + B ≤ 63
    · rw [show k.toNat = (-149 - (-(B : Int) - 188)).toNat by omega]
    · rw [shiftRightRNE_small _ _ (by omega)
          (Nat.lt_of_lt_of_le h2 (Nat.pow_le_pow_right (by decide) (by omega))),
        shiftRightRNE_small _ _ (by omega)
          (Nat.lt_of_lt_of_le h2 (Nat.pow_le_pow_right (by decide) (by omega)))]
  have hrle : shiftRightRNE n.toNat k.toNat ≤ 2 ^ 23 := by
    have := Binary64.shiftRightRNE_le n.toNat k.toNat
    have : n.toNat / 2 ^ k.toNat < 2 ^ 23 := by
      rw [Nat.div_lt_iff_lt_mul (Nat.two_pow_pos _)]
      calc n.toNat < 2 ^ 62 := h2
        _ = 2 ^ 23 * 2 ^ 39 := by rw [← Nat.pow_add]
        _ ≤ 2 ^ 23 * 2 ^ k.toNat := Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by decide) hk39)
    omega
  have hsb := signBit32_le s
  rw [fmaf_rx_sub s (-(B : Int) - 188) h1 h2 (by omega), ← hrne,
    ofNat32_setWidth _ (by omega)]
  apply BitVec.eq_of_toNat_eq
  rw [or_sgBits_toNat _ _ (by rw [hr]; omega), hr, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  omega

/-- The overflow (`255 ≤ be < 2^63`): `±∞`. -/
theorem fmaf_round_over (s : Bool) (n be : BitVec 64) (h1 : 2 ^ 61 ≤ n.toNat) (h2 : n.toNat < 2 ^ 62)
    (hb1 : 255 ≤ be.toNat) (hb2 : be.toNat < 2 ^ 63) :
    fmafRound n be (sgBits s) =
      (Binary32.roundExact s n.toNat ((be.toNat : Int) - 188)).setWidth 64 := by
  unfold fmafRound
  have hc1 : ¬ (be + 0xffffffffffffffff#64 < 0xfe#64) := by bv_omega
  have hc2 : (0#64).slt be = true := by
    rw [BitVec.slt_eq_decide, BitVec.toInt_eq_toNat_cond be]
    simp only [BitVec.toInt_zero, decide_eq_true_eq]
    split <;> omega
  rw [ite_eq_right hc1, hc2]
  simp only [↓reduceIte]
  rw [fmaf_rx_over s h1 h2 hb1]
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.or_comm, or_sgBits_toNat _ _ (by simp), setWidth32_toNat]
  cases s <;> simp [Binary32.infBits, Binary32.signBit]

/-- The normal rounding (`1 ≤ be ≤ 254`). -/
theorem fmaf_round_normal (s : Bool) (n be : BitVec 64) (h1 : 2 ^ 61 ≤ n.toNat)
    (h2 : n.toNat < 2 ^ 62) (hb1 : 1 ≤ be.toNat) (hb2 : be.toNat ≤ 254) :
    fmafRound n be (sgBits s) =
      (Binary32.roundExact s n.toNat ((be.toNat : Int) - 188)).setWidth 64 := by
  unfold fmafRound
  have hc1 : be + 0xffffffffffffffff#64 < 0xfe#64 := by bv_omega
  rw [ite_eq_left hc1]
  have hl := fmaf_and1_toNat (n >>> 38)
  rw [BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow] at hl
  have hnum : (n + (n >>> 38 &&& 1#64) + 0x1fffffffff#64).toNat =
      n.toNat + (2 ^ (38 - 1) - 1) + n.toNat / 2 ^ 38 % 2 := by
    rw [BitVec.toNat_add, BitVec.toNat_add, hl]
    simp only [BitVec.toNat_ofNat]
    have : n.toNat / 2 ^ 38 % 2 ≤ 1 := by omega
    omega
  have hround : ((n + (n >>> 38 &&& 1#64) + 0x1fffffffff#64) >>> 38).toNat =
      shiftRightRNE n.toNat 38 := by
    rw [BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow, hnum]
    exact rne_add _ _ (by decide)
  have hr1 := Binary64.shiftRightRNE_le n.toNat 38
  have hr2 : n.toNat / 2 ^ 38 < 2 ^ 24 := (Nat.div_lt_iff_lt_mul (Nat.two_pow_pos _)).2 (by omega)
  have hexp : ((be + 0xffffffffffffffff#64) <<< 23).toNat = (be.toNat - 1) * 2 ^ 23 := by
    have : (be + 0xffffffffffffffff#64).toNat = be.toNat - 1 := by bv_omega
    rw [BitVec.toNat_shiftLeft, this, Nat.shiftLeft_eq]
    apply Nat.mod_eq_of_lt
    omega
  have hsb := signBit32_le s
  rw [fmaf_rx_normal s h1 h2 hb1 hb2, ofNat32_setWidth _ (by omega)]
  apply BitVec.eq_of_toNat_eq
  have hv : ((n + (n >>> 38 &&& 1#64) + 0x1fffffffff#64) >>> 38 +
      (be + 0xffffffffffffffff#64) <<< 23).toNat =
      shiftRightRNE n.toNat 38 + (be.toNat - 1) * 2 ^ 23 := by
    rw [BitVec.toNat_add, hround, hexp]
    apply Nat.mod_eq_of_lt
    omega
  rw [or_sgBits_toNat _ _ (by rw [hv]; omega), hv, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  omega

/-- `fmafRound` for any small `be`: the rounding of `n · 2^(be - 188)`. -/
theorem fmaf_round_eq (s : Bool) (n be : BitVec 64) (h1 : 2 ^ 61 ≤ n.toNat) (h2 : n.toNat < 2 ^ 62)
    (hb1 : -1000 ≤ be.toInt) (hb2 : be.toInt ≤ 1000) :
    fmafRound n be (sgBits s) = (Binary32.roundExact s n.toNat (be.toInt - 188)).setWidth 64 := by
  have hbe := BitVec.toInt_eq_toNat_cond be
  have hbn := be.isLt
  by_cases hn : be.toInt ≤ 0
  · rw [fmaf_round_sub s n be h1 h2 (-be.toInt).toNat (by split at hbe <;> omega) (by omega)]
    congr 2; omega
  · have hpos : be.toInt = be.toNat := by split at hbe <;> omega
    rw [hpos]
    by_cases hov : 255 ≤ be.toNat
    · exact fmaf_round_over s n be h1 h2 hov (by split at hbe <;> omega)
    · exact fmaf_round_normal s n be h1 h2 (by omega) (by omega)

/-! ## The normalization -/

/-- Shifting the significand left by `j` and lowering `be` by `j` (`cj = -j`) does not
change the rounding. -/
theorem fmaf_shift_case (s : Bool) (x be cj : BitVec 64) (j : Nat) (hcj : cj.toInt = -(j : Int))
    (hj : j ≤ 64) (hx : x.toNat * 2 ^ j < 2 ^ 64) (hb1 : -2000 ≤ be.toInt) (hb2 : be.toInt ≤ 2000) :
    (x <<< j).toNat = x.toNat * 2 ^ j ∧ (be + cj).toInt = be.toInt - j ∧
    Binary32.roundExact s (x <<< j).toNat ((be + cj).toInt - 188) =
      Binary32.roundExact s x.toNat (be.toInt - 188) := by
  have hsh : (x <<< j).toNat = x.toNat * 2 ^ j := by
    rw [BitVec.toNat_shiftLeft, Nat.shiftLeft_eq, Nat.mod_eq_of_lt hx]
  have hbe : (be + cj).toInt = be.toInt - j :=
    by rw [Muldf3.toInt_add_const rfl cj (by omega) (by omega) (by omega) (by omega), hcj]; omega
  refine ⟨hsh, hbe, ?_⟩
  rw [hsh, hbe, show be.toInt - (j : Int) - 188 = (be.toInt - 188) - j by omega, fmaf_rx_mul_pow]

theorem fmaf_step1_eq (s : Bool) (x be : BitVec 64) (h1 : 2 ^ 60 ≤ x.toNat) (h2 : x.toNat < 2 ^ 62)
    (hb1 : -999 ≤ be.toInt) (hb2 : be.toInt ≤ 1000) :
    fmafStep1 x be (sgBits s) = (Binary32.roundExact s x.toNat (be.toInt - 188)).setWidth 64 := by
  unfold fmafStep1
  split
  · exact fmaf_round_eq s x be (by bv_omega) h2 (by omega) (by omega)
  · rename_i h
    obtain ⟨hs, hb, hr⟩ := fmaf_shift_case s x be 0xffffffffffffffff#64 1 rfl (by omega) (by omega)
      (by omega) (by omega)
    rw [fmaf_round_eq s _ _ (by rw [hs]; bv_omega) (by rw [hs]; bv_omega) (by omega) (by omega), hr]

theorem fmaf_norm2_eq (s : Bool) (x be : BitVec 64) (h1 : 2 ^ 58 ≤ x.toNat) (h2 : x.toNat < 2 ^ 62)
    (hb1 : -997 ≤ be.toInt) (hb2 : be.toInt ≤ 1000) :
    fmafNorm2 x be (sgBits s) = (Binary32.roundExact s x.toNat (be.toInt - 188)).setWidth 64 := by
  unfold fmafNorm2
  split
  · rename_i h
    obtain ⟨hs, hb, hr⟩ := fmaf_shift_case s x be 0xfffffffffffffffe#64 2 rfl (by omega) (by bv_omega)
      (by omega) (by omega)
    rw [fmaf_step1_eq s _ _ (by rw [hs]; bv_omega) (by rw [hs]; bv_omega) (by omega) (by omega), hr]
  · exact fmaf_step1_eq s x be (by bv_omega) h2 (by omega) (by omega)

theorem fmaf_step4_eq (s : Bool) (x be : BitVec 64) (h1 : 2 ^ 54 ≤ x.toNat) (h2 : x.toNat < 2 ^ 62)
    (hb1 : -993 ≤ be.toInt) (hb2 : be.toInt ≤ 1000) :
    fmafStep4 x be (sgBits s) = (Binary32.roundExact s x.toNat (be.toInt - 188)).setWidth 64 := by
  unfold fmafStep4
  split
  · exact fmaf_norm2_eq s x be (by bv_omega) h2 (by omega) (by omega)
  · rename_i h
    obtain ⟨hs, hb, hr⟩ := fmaf_shift_case s x be 0xfffffffffffffffc#64 4 rfl (by omega) (by bv_omega)
      (by omega) (by omega)
    rw [fmaf_norm2_eq s _ _ (by rw [hs]; bv_omega) (by rw [hs]; bv_omega) (by omega) (by omega), hr]

theorem fmaf_step8_eq (s : Bool) (x be : BitVec 64) (h1 : 2 ^ 46 ≤ x.toNat) (h2 : x.toNat < 2 ^ 62)
    (hb1 : -985 ≤ be.toInt) (hb2 : be.toInt ≤ 1000) :
    fmafStep8 x be (sgBits s) = (Binary32.roundExact s x.toNat (be.toInt - 188)).setWidth 64 := by
  unfold fmafStep8
  split
  · exact fmaf_step4_eq s x be (by bv_omega) h2 (by omega) (by omega)
  · rename_i h
    obtain ⟨hs, hb, hr⟩ := fmaf_shift_case s x be 0xfffffffffffffff8#64 8 rfl (by omega) (by bv_omega)
      (by omega) (by omega)
    rw [fmaf_step4_eq s _ _ (by rw [hs]; bv_omega) (by rw [hs]; bv_omega) (by omega) (by omega), hr]

theorem fmaf_step15_eq (s : Bool) (x be : BitVec 64) (h1 : 2 ^ 31 ≤ x.toNat) (h2 : x.toNat < 2 ^ 62)
    (hb1 : -970 ≤ be.toInt) (hb2 : be.toInt ≤ 1000) :
    fmafStep15 x be (sgBits s) = (Binary32.roundExact s x.toNat (be.toInt - 188)).setWidth 64 := by
  unfold fmafStep15
  split
  · exact fmaf_step8_eq s x be (by bv_omega) h2 (by omega) (by omega)
  · rename_i h
    obtain ⟨hs, hb, hr⟩ := fmaf_shift_case s x be 0xfffffffffffffff1#64 15 rfl (by omega) (by bv_omega)
      (by omega) (by omega)
    rw [fmaf_step8_eq s _ _ (by rw [hs]; bv_omega) (by rw [hs]; bv_omega) (by omega) (by omega), hr]

/-- **The normalization and rounding.** `fmafNorm x e sg`, `1 ≤ x < 2^62`, is the binary32
rounding of `x · 2^e` under the sign `s`, zero-extended. -/
theorem fmaf_norm_eq (s : Bool) (x e : BitVec 64) (h1 : 1 ≤ x.toNat) (h2 : x.toNat < 2 ^ 62)
    (he1 : -700 ≤ e.toInt) (he2 : e.toInt ≤ 700) :
    fmafNorm x e (sgBits s) = (Binary32.roundExact s x.toNat e.toInt).setWidth 64 := by
  have hb : (e + 0xbc#64).toInt = e.toInt + 188 :=
    Muldf3.toInt_add_const rfl _ (by omega) (by omega) (by decide) (by decide)
  unfold fmafNorm
  split
  · rw [fmaf_norm2_eq s _ _ (by bv_omega) h2 (by omega) (by omega), hb]
    congr 2; omega
  · split
    · rename_i _ h
      have hs : (x <<< 31).toNat = x.toNat * 2 ^ 31 := by
        rw [BitVec.toNat_shiftLeft, Nat.shiftLeft_eq, Nat.mod_eq_of_lt (by bv_omega)]
      have hb' : (e + 0x9d#64).toInt = e.toInt + 157 :=
        Muldf3.toInt_add_const rfl _ (by omega) (by omega) (by decide) (by decide)
      rw [fmaf_step15_eq s _ _ (by rw [hs]; omega) (by rw [hs]; bv_omega) (by omega) (by omega), hs, hb',
        show e.toInt + 157 - 188 = e.toInt - ((31 : Nat) : Int) by omega, fmaf_rx_mul_pow]
    · rw [fmaf_step15_eq s _ _ (by bv_omega) h2 (by omega) (by omega), hb]
      congr 2; omega

end Builtins.Float.Fmaf
