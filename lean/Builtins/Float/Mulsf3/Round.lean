import Ieee754.Binary32
import Builtins.Float.Round
import Builtins.Float.Truncdfsf2Math

/-!
# `__mulsf3`: rounding a normalized product to binary32

Facts about `Binary32.roundExact` of a value `P · 2^(E - 299)` with `2^47 ≤ P < 2^48`,
the form `__mulsf3` brings every product into (`P` the 48-bit significand product,
normalized; `E` the exponent sum the bytecode carries, `ea + eb - 2 + t`), and the sticky
shift of its subnormal results. Nothing here mentions bytecode.

* `mulsf_roundExact_mul_pow`: scaling the exact significand by `2^j` and the exponent by
  `-j` does not change the rounded value (the binary32 twin of `roundExact_mul_pow`);
* `mulsf_round_normal`, `mulsf_round_sub`, `mulsf_round_tiny`: the result by its binade
  (normal or overflowing, `126 ≤ E`; subnormal or zero, `E < 126`; below half the
  smallest subnormal), through `__truncdfsf2`'s lemmas (`roundExact32_normal`,
  `roundExact32_sub`) on `P · 2^5`;
* `mulsf_sticky`: rounding `(P >> s) | sticky` off 24 bits is rounding `P` off `24 + s`.
-/

namespace Builtins.Float

open Ieee754
open Ieee754.Binary64 (shiftRightRNE)

/-- Scaling the exact significand by `2^j` and the exponent by `-j` does not change the
binary32 rounding. -/
theorem mulsf_roundExact_mul_pow (s : Bool) (m : Nat) (e : Int) (j : Nat) :
    Binary32.roundExact s (m * 2 ^ j) (e - j) = Binary32.roundExact s m e := by
  by_cases hm : m = 0
  · subst hm; simp [Binary32.roundExact]
  have hm' : m * 2 ^ j ≠ 0 := Nat.mul_ne_zero hm (by have := Nat.two_pow_pos j; omega)
  have hq : (((Nat.log2 (m * 2 ^ j)) : Int) + (e - j)) = (Nat.log2 m : Int) + e := by
    rw [Binary64.log2_mul_pow hm]; push_cast; omega
  have hR := Binary64.roundMant_mul_pow m e (Binary32.quantum ((Nat.log2 m : Int) + e)) j
  unfold Binary64.roundMant at hR
  unfold Binary32.roundExact
  rw [ite_eq_right hm', ite_eq_right hm]
  simp only [hq, hR]

/-- A normalized product in the normal range (`126 ≤ E`): the 24 low bits rounded off, a
carry rolling into the exponent field, `±∞` from the field `255` up. -/
theorem mulsf_round_normal (s : Bool) (P : Nat) (E : Int) (h1 : 2 ^ 47 ≤ P) (h2 : P < 2 ^ 48)
    (hE : 126 ≤ E) :
    Binary32.roundExact s P (E - 299) =
      if 255 * 2 ^ 23 ≤ (E - 126).toNat * 2 ^ 23 + shiftRightRNE P 24 then Binary32.infBits s
      else BitVec.ofNat 32 (Binary32.signBit s + ((E - 126).toNat * 2 ^ 23 +
        shiftRightRNE P 24)) := by
  have h := roundExact32_normal s (P * 2 ^ 5) (E + 771).toNat (by omega) (by omega) (by omega)
  rw [show (((E + 771).toNat : Nat) : Int) - 1075 = (E - 299) - (5 : Nat) by omega,
    mulsf_roundExact_mul_pow, show (E + 771).toNat - 897 = (E - 126).toNat by omega,
    show 29 = 24 + 5 from rfl, Binary64.shiftRightRNE_mul_pow P (by decide)] at h
  exact h

/-- A normalized product below the normal range (`E < 126`): rounded off `150 - E` bits
(a carry gives `MIN_POSITIVE`), under the sign. -/
theorem mulsf_round_sub (s : Bool) (P : Nat) (E : Int) (h1 : 2 ^ 47 ≤ P) (h2 : P < 2 ^ 48)
    (hE : E < 126) (hE0 : -771 ≤ E) :
    Binary32.roundExact s P (E - 299) =
      BitVec.ofNat 32 (Binary32.signBit s + shiftRightRNE P (150 - E).toNat) := by
  have h := roundExact32_sub s (P * 2 ^ 5) (E + 771).toNat (by omega) (by omega) (by omega)
  rw [show (((E + 771).toNat : Nat) : Int) - 1075 = (E - 299) - (5 : Nat) by omega,
    mulsf_roundExact_mul_pow, show 926 - (E + 771).toNat = (150 - E).toNat + 5 by omega,
    Binary64.shiftRightRNE_mul_pow P (by omega)] at h
  exact h

/-- A value below `2^-150` rounds to `±0`: `N < 2^L` with `L + e ≤ -150`. -/
theorem mulsf_round_tiny (s : Bool) (N L : Nat) (e : Int) (hN : N < 2 ^ L)
    (hL : (L : Int) + e ≤ -150) :
    Binary32.roundExact s N e = Binary32.zeroBits s := by
  by_cases hN0 : N = 0
  · subst hN0; simp [Binary32.roundExact]
  have hlog : Nat.log2 N < L := (Nat.log2_lt hN0).2 hN
  unfold Binary32.roundExact
  rw [ite_eq_right hN0]
  have hq : Binary32.quantum ((Nat.log2 N : Int) + e) = -149 := by
    unfold Binary32.quantum; omega
  simp only [hq]
  have hk : 2 ^ L ≤ 2 ^ ((-149 - e).toNat - 1) := Nat.pow_le_pow_right (by decide) (by omega)
  rw [ite_eq_right (show ¬ ((-149 : Int) ≤ e) by omega),
    shiftRightRNE_small N _ (by omega) (by omega), ite_eq_right (by decide)]
  unfold Binary32.pack Binary32.zeroBits
  rw [ite_eq_left (by decide)]
  rfl

/-- `h ||| 1` sets the lowest bit of `h`. -/
theorem mulsf_or_one (h : Nat) : h ||| 1 = 2 * (h / 2) + 1 := by
  apply Nat.eq_of_testBit_eq; intro i
  rw [Nat.testBit_or]
  cases i with
  | zero =>
    rw [Nat.testBit_zero, Nat.testBit_zero, Nat.testBit_zero]
    simp only [show (2 * (h / 2) + 1) % 2 = 1 by omega, show (1 : Nat) % 2 = 1 from rfl]
    simp
  | succ i =>
    rw [Nat.testBit_succ, Nat.testBit_succ, Nat.testBit_succ,
      show (2 * (h / 2) + 1) / 2 = h / 2 by omega, show (1 : Nat) / 2 = 0 from rfl,
      Nat.zero_testBit, Bool.or_false]

/-- The sticky shift of a subnormal result: `P` shifted right by `s ≥ 1`, its lowest bit set
if a bit shifted out is (`c`), rounded off 24 bits, is `P` rounded off `24 + s`. -/
theorem mulsf_sticky (P s c : Nat) (hs : 1 ≤ s) (hc : c = if P % 2 ^ s = 0 then 0 else 1) :
    shiftRightRNE (P / 2 ^ s ||| c) 24 = shiftRightRNE P (24 + s) := by
  generalize hQ : P / 2 ^ s = Q
  -- `H = Q` but for its lowest bit, set if `c = 1`
  have hH : ∃ H, Q ||| c = H ∧ H / 2 = Q / 2 ∧ H % 2 = (if c = 1 then 1 else Q % 2) := by
    refine ⟨Q ||| c, rfl, ?_⟩
    split at hc
    · subst hc; simp
    · subst hc; rw [mulsf_or_one]; simp; omega
  obtain ⟨H, hHd, d2, m2⟩ := hH
  rw [hHd, Binary64.shiftRightRNE_eq_round_sticky H (by decide),
    Binary64.shiftRightRNE_eq_round_sticky P (by omega)]
  have hp := Nat.two_pow_pos s
  -- the quotients
  have dq : ∀ k, P / 2 ^ (k + 1 + s) = H / 2 ^ (k + 1) := by
    intro k
    rw [Nat.pow_add, Nat.mul_comm, ← Nat.div_div_eq_div_mul, hQ, Nat.pow_succ, Nat.mul_comm,
      ← Nat.div_div_eq_div_mul, ← Nat.div_div_eq_div_mul, d2]
  rw [show 24 - 1 = 22 + 1 from rfl, show 24 + s - 1 = 22 + 1 + s by omega,
    show (24 : Nat) = 23 + 1 from rfl, show 23 + 1 + s = 23 + 1 + s from rfl, dq 23, dq 22]
  -- the sticky parts
  have e1 : H % 2 ^ (22 + 1) = H % 2 + 2 * (H / 2 % 2 ^ 22) := by
    rw [Nat.pow_succ, Nat.mul_comm, Nat.mod_mul]
  have e2 : P % 2 ^ (22 + 1 + s) = P % 2 ^ s + 2 ^ s * (Q % 2 ^ (22 + 1)) := by
    rw [Nat.add_comm (22 + 1) s, Nat.pow_add, Nat.mod_mul, hQ]
  have e3 : Q % 2 ^ (22 + 1) = Q % 2 + 2 * (Q / 2 % 2 ^ 22) := by
    rw [Nat.pow_succ, Nat.mul_comm, Nat.mod_mul]
  have st : H % 2 ^ (22 + 1) = 0 ↔ P % 2 ^ (22 + 1 + s) = 0 := by
    rw [e1, e2, d2, m2]
    constructor
    · intro h
      have hq : Q % 2 ^ (22 + 1) = 0 := by split at h <;> omega
      split at h
      · omega
      · split at hc
        · rw [hq]; omega
        · omega
    · intro h
      have h1 : P % 2 ^ s = 0 := by omega
      have h2 : 2 ^ s * (Q % 2 ^ (22 + 1)) = 0 := by omega
      have h3 : Q % 2 ^ (22 + 1) = 0 := by
        rcases Nat.mul_eq_zero.mp h2 with h | h
        · omega
        · exact h
      rw [ite_eq_left h1] at hc
      rw [hc, ite_eq_right (by decide)]
      omega
  have hc' : (H / 2 ^ (22 + 1) % 2 = 1 ∧ (H % 2 ^ (22 + 1) ≠ 0 ∨ H / 2 ^ (23 + 1) % 2 = 1)) ↔
      (H / 2 ^ (22 + 1) % 2 = 1 ∧ (P % 2 ^ (22 + 1 + s) ≠ 0 ∨ H / 2 ^ (23 + 1) % 2 = 1)) :=
    and_congr Iff.rfl (or_congr (not_congr st) Iff.rfl)
  by_cases h : H / 2 ^ (22 + 1) % 2 = 1 ∧ (H % 2 ^ (22 + 1) ≠ 0 ∨ H / 2 ^ (23 + 1) % 2 = 1)
  · rw [ite_eq_left h, ite_eq_left (hc'.1 h)]
  · rw [ite_eq_right h, ite_eq_right (fun h' => h (hc'.2 h'))]

end Builtins.Float
