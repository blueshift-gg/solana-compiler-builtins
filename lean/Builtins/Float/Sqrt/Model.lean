import Ieee754.Binary64.Sqrt
import Builtins.Float.SqrtMath

/-!
# `sqrt`: the model's result on a positive finite operand

`sqrt_finite_eq`: for a positive finite `x = m·2^e`, if the model's scaled significand
`n = m·2^k` (`k = 110` or `111`, `e - k` even) is `N·4^t` (`t ≥ 1`) for an `N` in
`[2^104, 2^106)` and `F` is the integer nearest `√N` (`(2F - 1)² < 4N < (2F + 1)²`,
with `G = 2F - 1`), then `Binary64.sqrt x` packs `F` (with its implicit bit, a carry to
`2^53` rolling into the exponent field) under the exponent field
`(e - k)/2 - 1 + (53 + t) + 1022`: `roundNearestEven` is `roundExact` of `2r + sticky`
(`r = ⌊√n⌋ ∈ [2^(52+t), 2^(53+t))`), `roundExact_normal` rounds it at bit `t + 1`, and
`sqrt_rne` says that rounding gives `F`.
-/

namespace Builtins.Float

open Ieee754.Binary64

theorem sqrt_finite_eq {x : Bits} {m : Nat} {e : Int} (hd : decode x = .finite false m e)
    {N t F G : Nat} (ht : 1 ≤ t)
    (hn : m * 2 ^ (if e % 2 = 0 then sqrtExtra else sqrtExtra + 1) = N * 4 ^ t)
    (hN1 : 2 ^ 104 ≤ N) (hN2 : N < 2 ^ 106) (hG : G + 1 = 2 * F)
    (h1 : G * G < 4 * N) (h2 : 4 * N < (G + 2) * (G + 2))
    (hB : 1 ≤ (e - (if e % 2 = 0 then sqrtExtra else sqrtExtra + 1)) / 2 - 1 + ((53 + t : Nat) : Int) + 1023)
    (hO : ((e - (if e % 2 = 0 then sqrtExtra else sqrtExtra + 1)) / 2 - 1 + ((53 + t : Nat) : Int)
        + 1022).toNat * 2 ^ 52 + F < 2047 * 2 ^ 52) :
    sqrt x = BitVec.ofNat 64 (((e - (if e % 2 = 0 then sqrtExtra else sqrtExtra + 1)) / 2 - 1 +
        ((53 + t : Nat) : Int) + 1022).toNat * 2 ^ 52 + F) := by
  unfold sqrt
  rw [hd]
  simp only [Bool.false_eq_true, ↓reduceIte]
  generalize hk : (if e % 2 = 0 then sqrtExtra else sqrtExtra + 1) = k at *
  -- the root's binade
  have hb : 2 ^ (52 + t) * 2 ^ (52 + t) ≤ N * 4 ^ t ∧
      N * 4 ^ t < 2 ^ (52 + t + 1) * 2 ^ (52 + t + 1) := by
    have e4 : 4 ^ t = 2 ^ t * 2 ^ t := by rw [← Nat.pow_add, show t + t = 2 * t by omega, Nat.pow_mul]
    have ea : 2 ^ (52 + t) * 2 ^ (52 + t) = 2 ^ 104 * 4 ^ t := by
      rw [e4, Nat.pow_add, show (2 : Nat) ^ 104 = 2 ^ 52 * 2 ^ 52 by rw [← Nat.pow_add]]; grind
    have eb : 2 ^ (52 + t + 1) * 2 ^ (52 + t + 1) = 2 ^ 106 * 4 ^ t := by
      rw [e4, show 52 + t + 1 = 53 + t by omega, Nat.pow_add,
        show (2 : Nat) ^ 106 = 2 ^ 53 * 2 ^ 53 by rw [← Nat.pow_add]]; grind
    have h4 : 0 < 4 ^ t := Nat.pow_pos (by decide)
    rw [ea, eb]
    exact ⟨Nat.mul_le_mul_right _ hN1, Nat.mul_lt_mul_of_pos_right hN2 h4⟩
  rw [hn]
  obtain ⟨r1, r2⟩ := sqrt_binade hb.1 hb.2
  unfold roundNearestEven
  simp only [decide_eq_true_eq]
  generalize hX : 2 * Nat.sqrt (N * 4 ^ t) + (if Nat.sqrt (N * 4 ^ t) * Nat.sqrt (N * 4 ^ t) ≠ N * 4 ^ t
    then 1 else 0) = X
  have hF := sqrt_rne (N := N) (F := F) (G := G) (t := t) ht hG h1 h2
  rw [hX] at hF
  have hs : (if Nat.sqrt (N * 4 ^ t) * Nat.sqrt (N * 4 ^ t) ≠ N * 4 ^ t then 1 else 0) ≤ 1 := by
    split <;> omega
  have hX1 : 2 ^ (53 + t) ≤ X := by
    rw [show 53 + t = (52 + t) + 1 by omega, Nat.pow_succ]; omega
  have hX2 : X < 2 ^ (53 + t + 1) := by
    rw [show 53 + t + 1 = (52 + t + 1) + 1 by omega, Nat.pow_succ]; omega
  rw [roundExact_normal false (P := 53 + t) _ (by omega) hX1 hX2 hB,
    show 53 + t - 52 = t + 1 by omega, hF, ite_eq_right (by omega)]
  simp [signBit]

end Builtins.Float
