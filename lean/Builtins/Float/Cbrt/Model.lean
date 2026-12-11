import Ieee754.Binary64.Cbrt
import Builtins.Float.CbrtMath

/-!
# `cbrt`: the model's result on a finite operand

`cbrt64_finite_eq`: for a finite `a = (-1)^s · m · 2^e`, if the model's scaled significand
`m·2^k` is `N·8^t` (`t ≥ 1`) with `N ∈ [2^156, 2^159)` and `F` is the integer nearest `∛N`
(`(2F - 1)³ < 8N < (2F + 1)³`), then `Binary64.cbrt a` packs the sign and `F` under the
exponent field `(e - k)/3 - 1 + (53 + t) + 1022` (the binary64 twin of `cbrtf_finite_eq`,
`Builtins/Float/Cbrtf/Model.lean`, with `roundExact_normal`, `Builtins/Float/Round.lean`).
-/

namespace Builtins.Float

open Ieee754
open Ieee754.Binary64 (shiftRightRNE icbrt cbrtExtra)

theorem cbrt64_finite_eq {a : Binary64.Bits} {s : Bool} {m : Nat} {e : Int}
    (hd : Binary64.decode a = .finite s m e)
    {N t F G : Nat} (ht : 1 ≤ t)
    (hn : m * 2 ^ (cbrtExtra + ((e - cbrtExtra) % 3).toNat) = N * 8 ^ t)
    (hN1 : 2 ^ 156 ≤ N) (hN2 : N < 2 ^ 159) (hG : G + 1 = 2 * F)
    (h1 : G * G * G < 8 * N) (h2 : 8 * N < (G + 2) * (G + 2) * (G + 2))
    (hB : 1 ≤ (e - ((cbrtExtra + ((e - cbrtExtra) % 3).toNat : Nat) : Int)) / 3 - 1 +
      ((53 + t : Nat) : Int) + 1023)
    (hO : ((e - ((cbrtExtra + ((e - cbrtExtra) % 3).toNat : Nat) : Int)) / 3 - 1 +
      ((53 + t : Nat) : Int) + 1022).toNat * 2 ^ 52 + F < 2047 * 2 ^ 52) :
    Binary64.cbrt a = BitVec.ofNat 64 (Binary64.signBit s +
      (((e - ((cbrtExtra + ((e - cbrtExtra) % 3).toNat : Nat) : Int)) / 3 - 1 +
        ((53 + t : Nat) : Int) + 1022).toNat * 2 ^ 52 + F)) := by
  unfold Binary64.cbrt
  rw [hd]
  simp only
  generalize (cbrtExtra + ((e - cbrtExtra) % 3).toNat) = k at *
  rw [hn]
  -- `2^(52+t) ≤ r < 2^(53+t)`, from the cubes
  have e8 : 8 ^ t = 2 ^ t * 2 ^ t * 2 ^ t := by
    rw [← Nat.pow_add, ← Nat.pow_add, show t + t + t = 3 * t by omega, Nat.pow_mul]
  obtain ⟨r1, r2⟩ := cbrt_icbrt_spec (N * 8 ^ t)
  generalize hr : icbrt (N * 8 ^ t) = r at r1 r2
  have ca : 2 ^ (52 + t) * 2 ^ (52 + t) * 2 ^ (52 + t) ≤ N * 8 ^ t := by
    rw [e8, Nat.pow_add]
    have : 2 ^ 52 * 2 ^ 52 * 2 ^ 52 ≤ N := by
      rw [← Nat.pow_add, ← Nat.pow_add]; exact hN1
    have := Nat.mul_le_mul_right (2 ^ t * 2 ^ t * 2 ^ t) this
    grind
  have cb : N * 8 ^ t < 2 ^ (53 + t) * 2 ^ (53 + t) * 2 ^ (53 + t) := by
    rw [e8, Nat.pow_add]
    have : N < 2 ^ 53 * 2 ^ 53 * 2 ^ 53 := by
      rw [← Nat.pow_add, ← Nat.pow_add]; exact hN2
    have := Nat.mul_lt_mul_of_pos_right this (show 0 < 2 ^ t * 2 ^ t * 2 ^ t from
      Nat.mul_pos (Nat.mul_pos (Nat.two_pow_pos t) (Nat.two_pow_pos t)) (Nat.two_pow_pos t))
    grind
  have rlo : 2 ^ (52 + t) ≤ r :=
    Nat.le_of_lt_succ (cbrt_lt_of_cube_lt (Nat.lt_of_le_of_lt ca r2))
  have rhi : r < 2 ^ (53 + t) := cbrt_lt_of_cube_lt (Nat.lt_of_le_of_lt r1 cb)
  unfold Binary64.roundNearestEven
  simp only [decide_eq_true_eq]
  generalize hX : 2 * r + (if r * r * r ≠ N * 8 ^ t then 1 else 0) = X
  have hF := cbrt_rne (N := N) (F := F) (G := G) (t := t) ht hG h1 h2
  rw [hr, hX] at hF
  have hs : (if r * r * r ≠ N * 8 ^ t then 1 else 0) ≤ 1 := by split <;> omega
  have hX1 : 2 ^ (53 + t) ≤ X := by
    rw [show 53 + t = (52 + t) + 1 by omega, Nat.pow_succ]; omega
  have hX2 : X < 2 ^ (53 + t + 1) := by
    rw [show 53 + t + 1 = (53 + t) + 1 by omega, Nat.pow_succ]; omega
  rw [Ieee754.Binary64.roundExact_normal s (P := 53 + t) _ (by omega) hX1 hX2 hB,
    show 53 + t - 52 = t + 1 by omega, hF, ite_eq_right (by omega)]

end Builtins.Float
