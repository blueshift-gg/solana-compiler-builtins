import Builtins.Float.Fma.Jam
import Builtins.Float.Fma.Norm

/-!
# `fma`, layer 2: the alignment

The four branches of `fmaMain`'s alignment (`Builtins/Float/Fma/Impl.lean`), as words: each
is the jam (`fmafJamN`) of the shifted operand, `q = m_z·2^72` or `p = ph·2^64 + pl`, by the
difference of the exponents of their last bits.

* `fma_align_qs`: `q` by `d < 64` (exact: `q` has 72 trailing zeros);
* `fma_align_qb`: `q` by `d ≥ 64`, into the low word (`fmafJam`, capped at 63);
* `fma_align_ps`: `p` by `1 ≤ k < 64`, the high word's low bits into the low word, with the
  low word's sticky bit;
* `fma_align_pb`: `p` by `k ≥ 64`, the high word's jam with the low word's sticky bit.
-/

namespace Builtins.Float.Fma

open Builtins.Float.Muldf3 (shl shr)
open Builtins.Float.Fmaf (fmafJamN fmafJam fmaf_jam_toNat fmaf_shr_toNat fmaf_mask_toNat)

/-- `q` shifted by `d < 64`: `(m_z·2^8) >> d` and `(m_z·2^9) << (63 - d)` are the words of
`m_z·2^(72 - d)`, which is the jam (nothing lost). -/
theorem fma_align_qs (mc D : BitVec 64) (hmc : mc.toNat < 2 ^ 53) (d : Nat)
    (hD : D.toNat = d + 1022) (hd : d < 64) :
    (shr (mc <<< 8) (D + 0xfffffffffffffc02#64)).toNat * 2 ^ 64 +
        (shl (mc <<< 9) (0x43d#64 - D)).toNat =
      fmafJamN (mc.toNat * 2 ^ 72) d := by
  have h8 : (mc <<< 8).toNat = mc.toNat * 2 ^ 8 := by
    rw [BitVec.toNat_shiftLeft, Nat.shiftLeft_eq, Nat.mod_eq_of_lt (by omega)]
  have h9 : (mc <<< 9).toNat = mc.toNat * 2 ^ 9 := by
    rw [BitVec.toNat_shiftLeft, Nat.shiftLeft_eq, Nat.mod_eq_of_lt (by omega)]
  have hs1 : (D + 0xfffffffffffffc02#64).toNat = d := by
    rw [BitVec.toNat_add]; simp only [BitVec.toNat_ofNat]; omega
  have hs2 : (0x43d#64 - D).toNat = 63 - d := by
    rw [BitVec.toNat_sub]; simp only [BitVec.toNat_ofNat]; omega
  have hpd := Nat.two_pow_pos d
  -- the exact value
  have hX : mc.toNat * 2 ^ 72 = mc.toNat * 2 ^ (72 - d) * 2 ^ d := by
    rw [Nat.mul_assoc, ← Nat.pow_add, Nat.sub_add_cancel (by omega : d ≤ 72)]
  have hjam : fmafJamN (mc.toNat * 2 ^ 72) d = mc.toNat * 2 ^ (72 - d) := by
    unfold fmafJamN
    rw [hX, Nat.mul_mod_left, ite_eq_left rfl, Nat.or_zero, Nat.mul_div_cancel _ hpd]
  rw [hjam, fmaf_shr_toNat _ _ (by omega), hs1, h8]
  have hl : (shl (mc <<< 9) (0x43d#64 - D)).toNat = mc.toNat * 2 ^ (72 - d) % 2 ^ 64 := by
    simp only [shl, BitVec.toNat_shiftLeft, hs2, h9, Nat.shiftLeft_eq,
      Nat.mod_eq_of_lt (show 63 - d < 64 by omega)]
    rw [Nat.mul_assoc, ← Nat.pow_add, show 9 + (63 - d) = 72 - d by omega]
  have hh : mc.toNat * 2 ^ 8 / 2 ^ d = mc.toNat * 2 ^ (72 - d) / 2 ^ 64 := by
    rw [show (2 : Nat) ^ 64 = 2 ^ (64 - d) * 2 ^ d by
        rw [← Nat.pow_add, Nat.sub_add_cancel (by omega : d ≤ 64)],
      ← Nat.div_div_eq_div_mul,
      show mc.toNat * 2 ^ (72 - d) = mc.toNat * 2 ^ 8 * 2 ^ (64 - d) by
        rw [Nat.mul_assoc, ← Nat.pow_add, show 8 + (64 - d) = 72 - d by omega],
      Nat.mul_div_cancel _ (Nat.two_pow_pos _)]
  rw [hl, hh, Nat.div_add_mod']

/-- `q` shifted by `d ≥ 64`: the high word `0`, the low word `fmafJam (m_z·2^8) (d - 64)`. -/
theorem fma_align_qb (mc D : BitVec 64) (hmc : mc.toNat < 2 ^ 53) (d : Nat)
    (hD : D.toNat = d + 1022) (hd : 64 ≤ d) (hd2 : d < 2 ^ 62) :
    (0#64).toNat * 2 ^ 64 + (fmafJam (mc <<< 8) (D + 0xfffffffffffffbc2#64)).toNat =
      fmafJamN (mc.toNat * 2 ^ 72) d := by
  have h8 : (mc <<< 8).toNat = mc.toNat * 2 ^ 8 := by
    rw [BitVec.toNat_shiftLeft, Nat.shiftLeft_eq, Nat.mod_eq_of_lt (by omega)]
  have hs : (D + 0xfffffffffffffbc2#64).toNat = d - 64 := by
    rw [BitVec.toNat_add]; simp only [BitVec.toNat_ofNat]; omega
  rw [fmaf_jam_toNat _ _ (by rw [h8]; omega), h8, hs, BitVec.toNat_ofNat, Nat.zero_mul,
    Nat.zero_add]
  have h := fma_jamN_high (mc.toNat * 2 ^ 8) 0 (d - 64) (by decide)
  rw [Nat.add_zero, show d - 64 + 64 = d by omega, Nat.mul_assoc, ← Nat.pow_add] at h
  rw [h]; simp

/-- `p` shifted by `1 ≤ k < 64`. -/
theorem fma_align_ps (ph pl D : BitVec 64) (hph : ph.toNat < 2 ^ 63) (k : Nat)
    (hk : (0x3fe#64 - D).toNat = k) (hk1 : 1 ≤ k) (hk2 : k < 64) :
    (shr ph (0x3fe#64 - D)).toNat * 2 ^ 64 +
        (shr ((pl &&& (shl 0xffffffffffffffff#64 (0x3fe#64 - D) ^^^ 0xffffffffffffffff#64)) +
            (shl 0xffffffffffffffff#64 (0x3fe#64 - D) ^^^ 0xffffffffffffffff#64)) (0x3fe#64 - D) |||
          (shl (ph <<< 1) (((0x3fe#64 - D) ^^^ 0xffffffffffffffff#64) &&& 0x3f#64) |||
            shr pl ((0x3fe#64 - D) &&& 0x3f#64))).toNat =
      fmafJamN (ph.toNat * 2 ^ 64 + pl.toNat) k := by
  generalize 0x3fe#64 - D = K at hk ⊢
  have hmask := fmaf_mask_toNat K (by omega)
  rw [hk] at hmask
  have hpk := Nat.two_pow_pos k
  -- the sticky bit
  have hst : (shr ((pl &&& (shl 0xffffffffffffffff#64 K ^^^ 0xffffffffffffffff#64)) +
      (shl 0xffffffffffffffff#64 K ^^^ 0xffffffffffffffff#64)) K).toNat =
      if pl.toNat % 2 ^ k = 0 then 0 else 1 := by
    have hand : (pl &&& (shl 0xffffffffffffffff#64 K ^^^ 0xffffffffffffffff#64)).toNat =
        pl.toNat % 2 ^ k := by
      rw [BitVec.toNat_and, hmask, Nat.and_two_pow_sub_one_eq_mod]
    have hkb : 2 ^ k ≤ 2 ^ 63 := Nat.pow_le_pow_right (by decide) (by omega)
    have hmr := Nat.mod_lt pl.toNat hpk
    rw [fmaf_shr_toNat _ _ (by omega), BitVec.toNat_add, hand, hmask, hk,
      Nat.mod_eq_of_lt (by omega)]
    split
    · rename_i h; rw [h, Nat.zero_add]; exact Nat.div_eq_of_lt (by omega)
    · exact Nat.div_eq_of_lt_le (by omega) (by omega)
  -- `ph`'s low `k` bits, above `pl / 2^k`
  have hhi : (shl (ph <<< 1) ((K ^^^ 0xffffffffffffffff#64) &&& 0x3f#64)).toNat =
      ph.toNat % 2 ^ k * 2 ^ (64 - k) := by
    have hm : ((K ^^^ 0xffffffffffffffff#64) &&& 0x3f#64).toNat = 63 - k := by
      rw [show (0xffffffffffffffff#64 : BitVec 64) = BitVec.allOnes 64 from rfl,
        BitVec.xor_allOnes, BitVec.toNat_and, BitVec.toNat_not,
        show (0x3f#64).toNat = 2 ^ 6 - 1 from rfl, Nat.and_two_pow_sub_one_eq_mod]
      omega
    have h1 : (ph <<< 1).toNat = ph.toNat * 2 := by
      rw [BitVec.toNat_shiftLeft, Nat.shiftLeft_eq, Nat.mod_eq_of_lt (by omega), Nat.pow_one]
    simp only [shl, BitVec.toNat_shiftLeft, hm, h1, Nat.shiftLeft_eq,
      Nat.mod_eq_of_lt (show 63 - k < 64 by omega)]
    rw [Nat.mul_assoc, ← Nat.pow_succ', show (63 - k).succ = 64 - k by omega]
    -- `ph·2^(64-k) mod 2^64 = (ph mod 2^k)·2^(64-k)`
    rw [show (2 : Nat) ^ 64 = 2 ^ k * 2 ^ (64 - k) by
        rw [← Nat.pow_add, Nat.add_sub_cancel' (by omega : k ≤ 64)],
      Nat.mul_mod_mul_right]
  have hlo : (shr pl (K &&& 0x3f#64)).toNat = pl.toNat / 2 ^ k := by
    have hm : (K &&& 0x3f#64).toNat = k := by
      rw [BitVec.toNat_and, show (0x3f#64).toNat = 2 ^ 6 - 1 from rfl,
        Nat.and_two_pow_sub_one_eq_mod, hk]; omega
    rw [fmaf_shr_toNat _ _ (by omega), hm]
  rw [fma_jamN_low _ _ _ pl.isLt hk1 hk2, fmaf_shr_toNat _ _ (by omega), hk, BitVec.toNat_or,
    BitVec.toNat_or, hst, hhi, hlo]
  congr 1
  have hq : pl.toNat / 2 ^ k < 2 ^ (64 - k) := by
    rw [Nat.div_lt_iff_lt_mul hpk, ← Nat.pow_add]
    exact Nat.lt_of_lt_of_le pl.isLt (Nat.pow_le_pow_right (by decide) (by omega))
  rw [← Nat.shiftLeft_eq, Nat.shiftLeft_add_eq_or_of_lt hq, Nat.or_comm]

/-- `p` shifted by `k ≥ 64`. -/
theorem fma_align_pb (ph pl D : BitVec 64) (hph : ph.toNat < 2 ^ 63) (k : Nat)
    (hk : (0x3be#64 - D).toNat = k - 64) (hk1 : 64 ≤ k) :
    (0#64).toNat * 2 ^ 64 +
        (fmafJam ph (0x3be#64 - D) ||| (if pl ≠ 0#64 then 1#64 else 0#64)).toNat =
      fmafJamN (ph.toNat * 2 ^ 64 + pl.toNat) k := by
  have h := fma_jamN_high ph.toNat pl.toNat (k - 64) pl.isLt
  rw [Nat.sub_add_cancel hk1] at h
  rw [BitVec.toNat_ofNat, Nat.zero_mul, Nat.zero_add, BitVec.toNat_or, fmaf_jam_toNat _ _ hph,
    hk, fma_stk_toNat, h]

end Builtins.Float.Fma
