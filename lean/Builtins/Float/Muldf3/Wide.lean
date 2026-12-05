import Builtins.Float.Muldf3.Impl
import Builtins.Lemmas.Mul64

/-!
# `__muldf3`, layer 2: the 64×64→128 significand product (proved)

`wideMul_spec`: for significands `x, y < 2^53`, `wideMul x y` (`widen_mul_u64(x |
implicit_bit, (y | implicit_bit) << 11)` in 32-bit limbs, as the bytecode computes it)
is the exact 128-bit product: `hi·2^64 + lo = (x | 2^52)·((y | 2^52)·2^11)`, and the
bytecode's `loTop >> 63` is bit 63 of `lo`.

* `limbs_spec`: the schoolbook carry chain on four 32-bit limbs (`aHi < 2^21`) never
  wraps, and reassembles the product (`Builtins.Mul64.mul_limbs`). Each product of two
  limbs is an opaque atom for `omega`.
* `or_two_pow_of_lt`: or-ing the implicit bit into a number below `2^(k+1)` is
  `2^k + n mod 2^k`; so `aHi = (x >> 32) | 2^20` and `bHi = ((y << 11) >> 32) | 2^31`
  are the high limbs of `x | 2^52` and `(y | 2^52)·2^11`.
-/

namespace Builtins.Float.Muldf3

open Builtins.Mul64

-- `omega` certificates with 64- to 128-bit constants nest deeply.
set_option maxRecDepth 4000

/-- Or-ing bit `k` into a number below `2^(k+1)`. -/
theorem or_two_pow_of_lt {n k : Nat} (h : n < 2 ^ (k + 1)) :
    n ||| 2 ^ k = 2 ^ k + n % 2 ^ k := by
  have hk : 2 ^ (k + 1) = 2 * 2 ^ k := by rw [Nat.pow_succ, Nat.mul_comm]
  by_cases hn : n < 2 ^ k
  · rw [Nat.or_two_pow_eq_add_of_lt hn, Nat.mod_eq_of_lt hn, Nat.add_comm]
  · have hr : n - 2 ^ k < 2 ^ k := by omega
    have e := Nat.or_two_pow_eq_add_of_lt hr
    have hm : n % 2 ^ k = n - 2 ^ k := by
      rw [show n = (n - 2 ^ k) + 2 ^ k * 1 by omega, Nat.add_mul_mod_self_left,
        Nat.mod_eq_of_lt hr]
      omega
    rw [hm, show n = n - 2 ^ k + 2 ^ k by omega, ← e, Nat.or_assoc, Nat.or_self, e]
    omega

theorem limb_div (h : Nat) {l : Nat} (hl : l < 2 ^ 32) :
    (h * 2 ^ 32 + l) / 2 ^ 32 = h ∧ (h * 2 ^ 32 + l) % 2 ^ 32 = l := by omega

/-- `wideMul`'s carry chain from its four limbs. -/
def wideLimbs (aLo aHi bLo bHi : BitVec 64) : Wide :=
  let t0 := bLo * aLo
  let t1 := (t0 >>> 32) + aHi * bLo
  let t2 := ((t1 <<< 32) >>> 32) + bHi * aLo
  let hi := (t1 >>> 32) + bHi * aHi + (t2 >>> 32)
  let loTop := t2 <<< 32
  ⟨loTop, loTop ||| ((t0 <<< 32) >>> 32), hi⟩

theorem wideMul_eq (x y : BitVec 64) :
    wideMul x y = wideLimbs ((x <<< 32) >>> 32) ((x >>> 32) ||| 0x100000#64)
      (((y <<< 11) <<< 32) >>> 32) (((y <<< 11) >>> 32) ||| 0x80000000#64) := rfl

/-- The carry chain of `widen_mul_u64` on 32-bit limbs (`aHi` has at most 21 bits). -/
theorem limbs_spec (aLo aHi bLo bHi : BitVec 64) (h1 : aLo.toNat < 2 ^ 32)
    (h2 : aHi.toNat < 2 ^ 21) (h3 : bLo.toNat < 2 ^ 32) (h4 : bHi.toNat < 2 ^ 32) :
    (wideLimbs aLo aHi bLo bHi).hi.toNat * 2 ^ 64 + (wideLimbs aLo aHi bLo bHi).lo.toNat =
      (aHi.toNat * 2 ^ 32 + aLo.toNat) * (bHi.toNat * 2 ^ 32 + bLo.toNat) ∧
    (wideLimbs aLo aHi bLo bHi).loTop.toNat / 2 ^ 63 =
      (wideLimbs aLo aHi bLo bHi).lo.toNat / 2 ^ 63 := by
  simp only [wideLimbs]
  -- the limb products, exact
  have p0 : (bLo * aLo).toNat = bLo.toNat * aLo.toNat := toNat_limb_mul h3 h1
  have p1 : (aHi * bLo).toNat = aHi.toNat * bLo.toNat :=
    toNat_limb_mul (by omega) h3
  have p2 : (bHi * aLo).toNat = bHi.toNat * aLo.toNat := toNat_limb_mul h4 h1
  have p3 : (bHi * aHi).toNat = bHi.toNat * aHi.toNat := toNat_limb_mul h4 (by omega)
  have b0 := limb_mul_le (k := 32) h3 h1
  have b1 : aHi.toNat * bLo.toNat < 2 ^ 21 * 2 ^ 32 :=
    Nat.mul_lt_mul_of_lt_of_lt h2 h3
  have b2 := limb_mul_le (k := 32) h4 h1
  have b3 : bHi.toNat * aHi.toNat < 2 ^ 32 * 2 ^ 21 :=
    Nat.mul_lt_mul_of_lt_of_lt h4 h2
  -- the product in limbs
  have ⟨d1, d2⟩ := limb_div aHi.toNat h1
  have ⟨d3, d4⟩ := limb_div bHi.toNat h3
  have hm := mul_limbs (aHi.toNat * 2 ^ 32 + aLo.toNat) (bHi.toNat * 2 ^ 32 + bLo.toNat) 32
  rw [d1, d2, d3, d4] at hm
  rw [hm]
  clear hm d1 d2 d3 d4
  generalize bLo * aLo = t0 at p0 ⊢
  -- t1
  have ht1 : ((t0 >>> 32) + aHi * bLo).toNat = t0.toNat / 2 ^ 32 + aHi.toNat * bLo.toNat := by
    rw [BitVec.toNat_add, toNat_hi32, p1]
    simp only [Nat.reducePow] at b0 b1 p0 ⊢; omega
  generalize (t0 >>> 32) + aHi * bLo = t1 at ht1 ⊢
  have ht2 : ((t1 <<< 32 >>> 32) + bHi * aLo).toNat = t1.toNat % 2 ^ 32 + bHi.toNat * aLo.toNat := by
    rw [BitVec.toNat_add, toNat_lo32, p2]
    simp only [Nat.reducePow] at b2 ⊢; omega
  generalize (t1 <<< 32 >>> 32) + bHi * aLo = t2 at ht2 ⊢
  have hhi : ((t1 >>> 32) + bHi * aHi + (t2 >>> 32)).toNat =
      t1.toNat / 2 ^ 32 + bHi.toNat * aHi.toNat + t2.toNat / 2 ^ 32 := by
    rw [BitVec.toNat_add, BitVec.toNat_add, toNat_hi32, toNat_hi32, p3]
    have := t2.isLt
    simp only [Nat.reducePow] at b3 ht1 b0 b1 p0 this ⊢; omega
  have hlt : (t2 <<< 32).toNat = t2.toNat % 2 ^ 32 * 2 ^ 32 := by
    rw [BitVec.toNat_shiftLeft, Nat.shiftLeft_eq]
    have := t2.isLt
    simp only [Nat.reducePow] at this ⊢; omega
  have hlo : ((t2 <<< 32) ||| (t0 <<< 32 >>> 32)).toNat =
      t2.toNat % 2 ^ 32 * 2 ^ 32 + t0.toNat % 2 ^ 32 := by
    rw [BitVec.toNat_or, hlt, toNat_lo32, ← Nat.shiftLeft_eq,
      ← Nat.shiftLeft_add_eq_or_of_lt (Nat.mod_lt _ (by decide))]
  rw [hhi, hlo, hlt]
  have h0 : t0.toNat % 2 ^ 32 < 2 ^ 32 := Nat.mod_lt _ (by decide)
  refine ⟨?_, by omega⟩
  rw [Nat.mul_comm aLo.toNat bHi.toNat, Nat.mul_comm aLo.toNat bLo.toNat,
    Nat.mul_comm aHi.toNat bHi.toNat]
  rw [← p0] at b0
  generalize bLo.toNat * aLo.toNat = q0 at *
  generalize aHi.toNat * bLo.toNat = q1 at *
  generalize bHi.toNat * aLo.toNat = q2 at *
  generalize bHi.toNat * aHi.toNat = q3 at *
  simp only [Nat.reducePow, Nat.reduceMul] at *
  omega

/-- `x`'s limbs with the implicit bit. -/
theorem limbs_a {a : Nat} (_ : a < 2 ^ 53) :
    (2 ^ 20 + a / 2 ^ 32 % 2 ^ 20) * 2 ^ 32 + a % 2 ^ 32 = 2 ^ 52 + a % 2 ^ 52 := by
  omega

/-- `y << 11`'s limbs with the implicit bit. -/
theorem limbs_b {b : Nat} (_ : b < 2 ^ 53) :
    (2 ^ 31 + b * 2 ^ 11 / 2 ^ 32 % 2 ^ 31) * 2 ^ 32 + b * 2 ^ 11 % 2 ^ 32 =
      (2 ^ 52 + b % 2 ^ 52) * 2 ^ 11 := by
  omega

/-- **The significand product.** For `x, y < 2^53`, `wideMul x y` is the exact product
`(x | 2^52)·((y | 2^52)·2^11)` as `hi·2^64 + lo`, and `loTop` has `lo`'s bit 63. -/
theorem wideMul_spec (x y : BitVec 64) (hx : x.toNat < 2 ^ 53) (hy : y.toNat < 2 ^ 53) :
    (wideMul x y).hi.toNat * 2 ^ 64 + (wideMul x y).lo.toNat =
      (x.toNat ||| 2 ^ 52) * ((y.toNat ||| 2 ^ 52) * 2 ^ 11) ∧
    (wideMul x y).loTop.toNat / 2 ^ 63 = (wideMul x y).lo.toNat / 2 ^ 63 := by
  have haL := toNat_lo32 x
  have haH : ((x >>> 32) ||| 0x100000#64).toNat = 2 ^ 20 + x.toNat / 2 ^ 32 % 2 ^ 20 := by
    rw [BitVec.toNat_or, toNat_hi32, show (0x100000#64).toNat = 2 ^ 20 from rfl,
      or_two_pow_of_lt (by omega)]
  have hyy : (y <<< 11).toNat = y.toNat * 2 ^ 11 := by
    rw [BitVec.toNat_shiftLeft, Nat.shiftLeft_eq, Nat.mod_eq_of_lt (by omega)]
  have hbL : ((y <<< 11) <<< 32 >>> 32).toNat = y.toNat * 2 ^ 11 % 2 ^ 32 := by
    rw [toNat_lo32, hyy]
  have hbH : (((y <<< 11) >>> 32) ||| 0x80000000#64).toNat =
      2 ^ 31 + y.toNat * 2 ^ 11 / 2 ^ 32 % 2 ^ 31 := by
    rw [BitVec.toNat_or, toNat_hi32, hyy, show (0x80000000#64).toNat = 2 ^ 31 from rfl,
      or_two_pow_of_lt (by omega)]
  have hl := limbs_spec (x <<< 32 >>> 32) ((x >>> 32) ||| 0x100000#64)
    ((y <<< 11) <<< 32 >>> 32) (((y <<< 11) >>> 32) ||| 0x80000000#64)
    (by rw [haL]; omega) (by rw [haH]; omega) (by rw [hbL]; omega) (by rw [hbH]; omega)
  rw [wideMul_eq]
  refine ⟨?_, hl.2⟩
  rw [hl.1, haL, haH, hbL, hbH, or_two_pow_of_lt hx, or_two_pow_of_lt hy]
  clear hl haL haH hbL hbH hyy
  generalize x.toNat = a at hx
  generalize y.toNat = b at hy
  rw [limbs_a hx, limbs_b hy]

end Builtins.Float.Muldf3
