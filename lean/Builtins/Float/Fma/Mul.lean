import Builtins.Float.Fma.Impl
import Builtins.Lemmas.Mul64

/-!
# `fma`, layer 2: the 106-bit product

`fma_mul_eq`: for significands `ma, mb < 2^53`, `fmaMain`'s 32-bit-limb product
(`Builtins/Float/Fma/Impl.lean`) is the exact `ma·mb·2^19` as `ph·2^64 + pl`. The limbs
are those of `ma·2^10` (`ah = ma >> 22 < 2^31`, `al = (ma mod 2^22)·2^10`) and `mb·2^9`
(`bh = mb >> 23 < 2^30`, `bl = (mb mod 2^23)·2^9`); the middle sum
`al·bh + ah·bl + (al·bl >> 32)` stays below `2^64` (each cross product below `2^63`, one
below `2^62`), so no carry is lost.
-/

namespace Builtins.Float.Fma

open Builtins.Mul64

-- `omega` certificates with 64- to 128-bit constants nest deeply.
set_option maxRecDepth 100000

theorem fma_limbA (m : Nat) : m / 2 ^ 22 * 2 ^ 32 + m % 2 ^ 22 * 2 ^ 10 = m * 2 ^ 10 := by omega

theorem fma_limbB (m : Nat) : m / 2 ^ 23 * 2 ^ 32 + m % 2 ^ 23 * 2 ^ 9 = m * 2 ^ 9 := by omega

/-- The schoolbook product by 32-bit limbs. -/
theorem fma_limbs_mul (ah al bh bl : Nat) :
    (ah * 2 ^ 32 + al) * (bh * 2 ^ 32 + bl) =
      ah * bh * 2 ^ 64 + (al * bh + ah * bl) * 2 ^ 32 + al * bl := by
  have e1 : ah * 2 ^ 32 * (bh * 2 ^ 32) = ah * bh * 2 ^ 64 := by
    rw [Nat.mul_mul_mul_comm ah (2 ^ 32) bh (2 ^ 32), ← Nat.pow_add]
  have e2 : ah * 2 ^ 32 * bl = ah * bl * 2 ^ 32 := by
    rw [Nat.mul_assoc, Nat.mul_comm (2 ^ 32), ← Nat.mul_assoc]
  have e3 : al * (bh * 2 ^ 32) = al * bh * 2 ^ 32 := by rw [Nat.mul_assoc]
  rw [Nat.add_mul, Nat.mul_add, Nat.mul_add, e1, e2, e3]
  generalize ah * bh = u
  generalize ah * bl = v
  generalize al * bh = w
  generalize al * bl = x
  omega

/-- The carry chain: the middle sum's high half into the high word. -/
theorem fma_mul_chain (q0 q1 q2 q3 : Nat) :
    ((q1 + q2 + q0 / 2 ^ 32) / 2 ^ 32 + q3) * 2 ^ 64 +
        ((q1 + q2 + q0 / 2 ^ 32) % 2 ^ 32 * 2 ^ 32 + q0 % 2 ^ 32) =
      q3 * 2 ^ 64 + (q1 + q2) * 2 ^ 32 + q0 := by
  omega

/-- **The significand product.** -/
theorem fma_mul_eq (ma mb : BitVec 64) (ha : ma.toNat < 2 ^ 53) (hb : mb.toNat < 2 ^ 53) :
    ((ma <<< 42 >>> 32 * mb >>> 23 + ma >>> 22 * mb <<< 41 >>> 32 +
          (ma <<< 42 >>> 32 * mb <<< 41 >>> 32) >>> 32) >>> 32 + ma >>> 22 * mb >>> 23).toNat *
        2 ^ 64 +
      ((ma <<< 42 >>> 32 * mb >>> 23 + ma >>> 22 * mb <<< 41 >>> 32 +
          (ma <<< 42 >>> 32 * mb <<< 41 >>> 32) >>> 32) <<< 32 |||
        (ma <<< 42 >>> 32 * mb <<< 41 >>> 32) <<< 32 >>> 32).toNat =
      ma.toNat * mb.toNat * 2 ^ 19 := by
  -- the limbs
  have hal : (ma <<< 42 >>> 32).toNat = ma.toNat % 2 ^ 22 * 2 ^ 10 := by
    rw [BitVec.toNat_ushiftRight, BitVec.toNat_shiftLeft, Nat.shiftLeft_eq,
      Nat.shiftRight_eq_div_pow]
    omega
  have hah : (ma >>> 22).toNat = ma.toNat / 2 ^ 22 := by
    rw [BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow]
  have hbl : (mb <<< 41 >>> 32).toNat = mb.toNat % 2 ^ 23 * 2 ^ 9 := by
    rw [BitVec.toNat_ushiftRight, BitVec.toNat_shiftLeft, Nat.shiftLeft_eq,
      Nat.shiftRight_eq_div_pow]
    omega
  have hbh : (mb >>> 23).toNat = mb.toNat / 2 ^ 23 := by
    rw [BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow]
  generalize ma <<< 42 >>> 32 = al at hal ⊢
  generalize ma >>> 22 = ah at hah ⊢
  generalize mb <<< 41 >>> 32 = bl at hbl ⊢
  generalize mb >>> 23 = bh at hbh ⊢
  have bal : al.toNat < 2 ^ 32 := by omega
  have bah : ah.toNat < 2 ^ 31 := by omega
  have bbl : bl.toNat < 2 ^ 32 := by omega
  have bbh : bh.toNat < 2 ^ 30 := by omega
  have hprod : ma.toNat * mb.toNat * 2 ^ 19 =
      ah.toNat * bh.toNat * 2 ^ 64 + (al.toNat * bh.toNat + ah.toNat * bl.toNat) * 2 ^ 32 +
        al.toNat * bl.toNat := by
    rw [← fma_limbs_mul, hal, hah, hbl, hbh, fma_limbA, fma_limbB,
      Nat.mul_mul_mul_comm ma.toNat (2 ^ 10) mb.toNat (2 ^ 9), ← Nat.pow_add]
  rw [hprod]
  -- the limb products, exact
  have p0 : (al * bl).toNat = al.toNat * bl.toNat := toNat_limb_mul bal bbl
  have p1 : (al * bh).toNat = al.toNat * bh.toNat := toNat_limb_mul bal (by omega)
  have p2 : (ah * bl).toNat = ah.toNat * bl.toNat := toNat_limb_mul (by omega) bbl
  have p3 : (ah * bh).toNat = ah.toNat * bh.toNat := toNat_limb_mul (by omega) (by omega)
  have b0 : al.toNat * bl.toNat < 2 ^ 64 := lt_two_pow_add_of_mul bal bbl
  have b1 : al.toNat * bh.toNat < 2 ^ 62 := lt_two_pow_add_of_mul bal bbh
  have b2 : ah.toNat * bl.toNat < 2 ^ 63 := lt_two_pow_add_of_mul bah bbl
  have b3 : ah.toNat * bh.toNat < 2 ^ 61 := lt_two_pow_add_of_mul bah bbh
  clear hprod hal hah hbl hbh ha hb
  generalize al * bl = t0 at p0 ⊢
  generalize al * bh = x1 at p1 ⊢
  generalize ah * bl = x2 at p2 ⊢
  generalize ah * bh = x3 at p3 ⊢
  -- the middle sum, without a wrap
  have hmid : (x1 + x2 + t0 >>> 32).toNat = x1.toNat + x2.toNat + t0.toNat / 2 ^ 32 := by
    rw [BitVec.toNat_add, BitVec.toNat_add, toNat_hi32, p0, p1, p2]
    rw [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]
  generalize x1 + x2 + t0 >>> 32 = mid at hmid ⊢
  have hmid' : mid.toNat < 2 ^ 64 := mid.isLt
  have hhi : (mid >>> 32 + x3).toNat = mid.toNat / 2 ^ 32 + x3.toNat := by
    rw [BitVec.toNat_add, toNat_hi32, Nat.mod_eq_of_lt (by rw [p3]; omega)]
  have hlo : (mid <<< 32 ||| t0 <<< 32 >>> 32).toNat =
      mid.toNat % 2 ^ 32 * 2 ^ 32 + t0.toNat % 2 ^ 32 := by
    rw [BitVec.toNat_or, toNat_lo32, BitVec.toNat_shiftLeft, Nat.shiftLeft_eq]
    have hm : mid.toNat * 2 ^ 32 % 2 ^ 64 = mid.toNat % 2 ^ 32 * 2 ^ 32 := by
      rw [show (2 : Nat) ^ 64 = 2 ^ 32 * 2 ^ 32 by rw [← Nat.pow_add], Nat.mul_mod_mul_right]
    rw [hm, ← Nat.shiftLeft_eq, ← Nat.shiftLeft_add_eq_or_of_lt (Nat.mod_lt _ (by decide)),
      Nat.shiftLeft_eq]
  rw [hhi, hlo, hmid, p0, p1, p2, p3]
  exact fma_mul_chain _ _ _ _

end Builtins.Float.Fma
