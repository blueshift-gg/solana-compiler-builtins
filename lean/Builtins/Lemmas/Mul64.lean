/-!
# Multiword multiplication lemmas

The multiplication facts that the `__multi3` proof (128-bit product) and the u128
division proofs (`__udivti3`, `__umodti3`) need, and no more: this is not a general
theory of multiword arithmetic. The `Nat` lemmas hold for any limb width (`k`, `n`);
the `BitVec` lemmas are about 64-bit words with 32-bit limbs, spelled the way the
compiler emits them (`x <<< 32 >>> 32`, `x >>> 32`), and their concatenation into 128
bits. `mulhi_limbs` and `lt_two_pow_add_of_mul` are not used by any current proof.
Every proof is kernel-checked (`propext`, `Classical.choice`, `Quot.sound` only): no
`bv_decide` and no `native_decide`.

The method these lemmas support: `omega` decides linear arithmetic over `Nat`/`Int`,
with `/` and `%` by literals, but not products of two variables. So a proof

1. names each product of two variables as an opaque atom (`generalize`), and
2. states the few nonlinear facts it needs about those atoms with the lemmas
   below: the size of a limb product (`limb_mul_le`), the schoolbook
   decomposition of a product into 32-bit limbs (`mul_limbs`), and the reduction
   of a double-width product modulo `2^(2n)` (`mul_double_mod`).

What remains is linear in the atoms, and `omega` closes it, `/ 2^32`, `% 2^32`
and `% 2^64` included.

## Contents

* `Nat` level:
  * `lt_two_pow_add_of_mul`: `a < 2^m`, `b < 2^n` ⇒ `a * b < 2^(m+n)`.
  * `limb_mul_le`: two `k`-bit limbs multiply to at most `(2^k - 1)^2`, so a
    32×32 product plus a 32-bit carry fits in 64 bits.
  * `div_lt_of_lt_mul`: the high limb `x / 2^k` of `x < 2^(2k)` is `< 2^k`.
  * `mul_limbs`: `x * y` from the four products of the `k`-bit limbs of `x`, `y`
    (the 32×32→64 decomposition).
  * `mulhi_limbs`: the carry chain compiler-rt uses for the high word of a
    64×64→128 product (`t`, `u` below), as an equation for `x * y`.
  * `mul_double_mod`: `(xh·2^n + xl)(yh·2^n + yl) mod 2^(2n)` only needs `xl·yl`
    and the cross terms modulo `2^n`; `xh·yh` drops out.
* `BitVec` level:
  * `toNat_append_eq`: `(x ++ y).toNat = x.toNat * 2^n + y.toNat`.
  * `append_eq_iff_toNat`: equality of concatenations as a `Nat` equation.
  * `append_inj64`: a concatenation with a 64-bit low word determines both words.
  * `toNat_mul_of_lt`: `(x * y).toNat = x.toNat * y.toNat` when the product does
    not wrap.
  * `toNat_lo32`, `toNat_hi32`: the low and high 32-bit limbs of a 64-bit word as
    the shifts the compiler emits (`x <<< 32 >>> 32`, `x >>> 32`).
  * `toNat_limb_mul`: the product of two 32-bit limbs is exact.
  * `or_lo32_eq_add`: `x ||| (y <<< 32 >>> 32)` is a sum when `x`'s low 32 bits
    are zero (how compiler-rt packs a low word).
  * `toNat_mul_append`: `((ah ++ al) * (bh ++ bl)).toNat` as a `Nat` modulo
    `2^128` (the `BitVec 128` product, read in `Nat`).
-/

namespace Builtins.Mul64

/-! ## `Nat` -/

theorem lt_two_pow_add_of_mul {a b m n : Nat} (ha : a < 2 ^ m) (hb : b < 2 ^ n) :
    a * b < 2 ^ (m + n) := by
  rw [Nat.pow_add]
  exact Nat.mul_lt_mul_of_lt_of_lt ha hb

/-- Two `k`-bit limbs multiply to at most `(2^k - 1)^2 = 2^(2k) - 2^(k+1) + 1`, which
leaves room for two more `k`-bit addends below `2^(2k)`. -/
theorem limb_mul_le {a b k : Nat} (ha : a < 2 ^ k) (hb : b < 2 ^ k) :
    a * b ≤ (2 ^ k - 1) * (2 ^ k - 1) :=
  Nat.mul_le_mul (by omega) (by omega)

/-- The high limb of a `2k`-bit number is a `k`-bit number. -/
theorem div_lt_of_lt_mul {x k : Nat} (h : x < 2 ^ k * 2 ^ k) : x / 2 ^ k < 2 ^ k :=
  Nat.div_lt_of_lt_mul h

/-- Schoolbook multiplication by `k`-bit limbs: with `x = x1·2^k + x0` and
`y = y1·2^k + y0`,
`x·y = x1·y1·2^(2k) + (x1·y0 + x0·y1)·2^k + x0·y0`. -/
theorem mul_limbs (x y k : Nat) :
    x * y = x / 2 ^ k * (y / 2 ^ k) * (2 ^ k * 2 ^ k) +
      (x / 2 ^ k * (y % 2 ^ k) + x % 2 ^ k * (y / 2 ^ k)) * 2 ^ k +
      x % 2 ^ k * (y % 2 ^ k) := by
  conv => lhs; rw [← Nat.div_add_mod x (2 ^ k), ← Nat.div_add_mod y (2 ^ k)]
  generalize x / 2 ^ k = x1, x % 2 ^ k = x0, y / 2 ^ k = y1, y % 2 ^ k = y0, 2 ^ k = K
  simp only [Nat.mul_add, Nat.mul_comm, Nat.mul_left_comm]
  omega

/-- The high word of a `2k × 2k → 4k`-bit product the way compiler-rt computes it
from `k`-bit limbs (for `k = 32`: `__multi3`'s `__mulddi3`). With
`t = x0·y0 / 2^k + x1·y0` and `u = t mod 2^k + x0·y1`:
`x·y = (x1·y1 + t / 2^k + u / 2^k)·2^(2k) + (u mod 2^k)·2^k + x0·y0 mod 2^k`.
(The low word is the last two terms, the high word the first factor.) -/
theorem mulhi_limbs (x y k : Nat) :
    let x0 := x % 2 ^ k; let x1 := x / 2 ^ k; let y0 := y % 2 ^ k; let y1 := y / 2 ^ k
    let t := x0 * y0 / 2 ^ k + x1 * y0
    let u := t % 2 ^ k + x0 * y1
    x * y = (x1 * y1 + t / 2 ^ k + u / 2 ^ k) * (2 ^ k * 2 ^ k) +
      u % 2 ^ k * 2 ^ k + x0 * y0 % 2 ^ k := by
  intro x0 x1 y0 y1 t u
  rw [mul_limbs x y k]
  -- The three carries, as linear equations between named products (`omega` treats a
  -- product of two variables as an atom, matched syntactically).
  have e1 := Nat.div_add_mod' (x0 * y0) (2 ^ k)
  have e2 := congrArg (· * 2 ^ k) (Nat.div_add_mod' t (2 ^ k))
  have e3 := congrArg (· * 2 ^ k) (Nat.div_add_mod' u (2 ^ k))
  simp only [x0, x1, y0, y1, t, u] at e1 e2 e3 ⊢
  generalize 2 ^ k = K at *
  simp only [Nat.add_mul, Nat.mul_assoc] at e1 e2 e3 ⊢
  omega

/-- A product of double-width numbers modulo `2^(2n)`: the high×high term is a
multiple of `2^(2n)`, and the cross terms only matter modulo `2^n`. -/
theorem mul_double_mod (xh xl yh yl n : Nat) :
    (xh * 2 ^ n + xl) * (yh * 2 ^ n + yl) % (2 ^ n * 2 ^ n) =
      (xl * yl + (xh * yl + xl * yh) % 2 ^ n * 2 ^ n) % (2 ^ n * 2 ^ n) := by
  have e : (xh * 2 ^ n + xl) * (yh * 2 ^ n + yl) =
      xl * yl + (xh * yl + xl * yh) * 2 ^ n + xh * yh * (2 ^ n * 2 ^ n) := by
    simp only [Nat.mul_add, Nat.add_mul, Nat.mul_assoc, Nat.mul_comm, Nat.mul_left_comm]
    omega
  rw [e, Nat.add_mul_mod_self_right]
  have hm : ∀ c, c * 2 ^ n % (2 ^ n * 2 ^ n) = c % 2 ^ n * 2 ^ n := by
    intro c; rw [Nat.mul_mod_mul_right]
  rw [← hm, Nat.add_mod_mod]

/-! ## `BitVec` -/

theorem toNat_append_eq {m n : Nat} (x : BitVec m) (y : BitVec n) :
    (x ++ y).toNat = x.toNat * 2 ^ n + y.toNat := by
  rw [BitVec.toNat_append, ← Nat.shiftLeft_add_eq_or_of_lt y.isLt, Nat.shiftLeft_eq]

theorem append_eq_iff_toNat {m n : Nat} {x x' : BitVec m} {y y' : BitVec n} :
    x ++ y = x' ++ y' ↔ x.toNat * 2 ^ n + y.toNat = x'.toNat * 2 ^ n + y'.toNat := by
  rw [← toNat_append_eq, ← toNat_append_eq]
  exact ⟨congrArg _, BitVec.eq_of_toNat_eq⟩

/-- A concatenation with a 64-bit low word determines both words. -/
theorem append_inj64 {m : Nat} {x x' : BitVec m} {y y' : BitVec 64} (h : x ++ y = x' ++ y') :
    x = x' ∧ y = y' := by
  rw [append_eq_iff_toNat] at h
  have := y.isLt
  have := y'.isLt
  exact ⟨BitVec.eq_of_toNat_eq (by omega), BitVec.eq_of_toNat_eq (by omega)⟩

theorem toNat_mul_of_lt {w : Nat} {x y : BitVec w} (h : x.toNat * y.toNat < 2 ^ w) :
    (x * y).toNat = x.toNat * y.toNat := by
  rw [BitVec.toNat_mul, Nat.mod_eq_of_lt h]

/-- The low 32-bit limb, as the compiler extracts it (`lsh 32; rsh 32`). -/
theorem toNat_lo32 (x : BitVec 64) : (x <<< 32 >>> 32).toNat = x.toNat % 2 ^ 32 := by
  rw [BitVec.toNat_ushiftRight, BitVec.toNat_shiftLeft, Nat.shiftLeft_eq,
    Nat.shiftRight_eq_div_pow]
  have := x.isLt
  omega

/-- The high 32-bit limb (`rsh 32`). -/
theorem toNat_hi32 (x : BitVec 64) : (x >>> 32).toNat = x.toNat / 2 ^ 32 := by
  rw [BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow]

theorem toNat_lo32_lt (x : BitVec 64) : (x <<< 32 >>> 32).toNat < 2 ^ 32 := by
  rw [toNat_lo32]; omega

theorem toNat_hi32_lt (x : BitVec 64) : (x >>> 32).toNat < 2 ^ 32 := by
  rw [toNat_hi32]; have := x.isLt; omega

/-- A product of two 32-bit limbs does not wrap in 64 bits. -/
theorem toNat_limb_mul {x y : BitVec 64} (hx : x.toNat < 2 ^ 32) (hy : y.toNat < 2 ^ 32) :
    (x * y).toNat = x.toNat * y.toNat :=
  toNat_mul_of_lt (lt_two_pow_add_of_mul hx hy)

/-- Packing a low limb under a value whose low 32 bits are zero: the `or` is a sum. -/
theorem or_lo32_eq_add (x y : BitVec 64) (hx : x.toNat % 2 ^ 32 = 0) :
    x ||| y <<< 32 >>> 32 = x + y <<< 32 >>> 32 := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_or, BitVec.toNat_add, toNat_lo32]
  have hy : y.toNat % 2 ^ 32 < 2 ^ 32 := Nat.mod_lt _ (by decide)
  have hx' : x.toNat = x.toNat / 2 ^ 32 * 2 ^ 32 := by
    have := Nat.div_add_mod x.toNat (2 ^ 32); omega
  rw [hx', ← Nat.shiftLeft_eq, ← Nat.shiftLeft_add_eq_or_of_lt hy, Nat.shiftLeft_eq]
  have := x.isLt
  omega

/-- The `BitVec 128` product of two concatenations, in `Nat`. -/
theorem toNat_mul_append (ah al bh bl : BitVec 64) :
    ((ah ++ al) * (bh ++ bl)).toNat =
      (ah.toNat * 2 ^ 64 + al.toNat) * (bh.toNat * 2 ^ 64 + bl.toNat) % 2 ^ 128 := by
  rw [BitVec.toNat_mul, toNat_append_eq, toNat_append_eq]

end Builtins.Mul64
