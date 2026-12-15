import Ieee754.Binary32.Sqrt
import Builtins.Float.SqrtMath

/-!
# `sqrtf`: the model's result on a positive finite operand

The binary32 twins of `roundExact_normal` (`Builtins/Float/Round.lean`) and
`sqrt_finite_eq` (`Builtins/Float/Sqrt/Model.lean`):

* `sqrtf_roundExact_normal`: `Binary32.roundExact` of a significand with its leading bit
  at `P ≥ 23` into a normal binade is the exponent field `e + P + 126` times `2^23` plus the
  significand rounded off at bit `P - 23` (a carry to `2^24` rolls into the exponent field),
  or `±∞`.
* `sqrtf_finite_eq`: for a positive finite `a = m·2^e`, if the model's scaled significand
  `m·2^k` is `N·4^t` (`t ≥ 1`) with `N ∈ [2^46, 2^48)` and `F` is the integer nearest `√N`,
  then `Binary32.sqrt a` packs `F` under the exponent field `(e - k)/2 - 1 + (24 + t) + 126`.
-/

namespace Builtins.Float

open Ieee754
open Ieee754.Binary64 (shiftRightRNE sqrtExtra)

theorem sqrtf_roundExact_normal (s : Bool) {N P : Nat} (e : Int) (hP : 23 ≤ P) (h1 : 2 ^ P ≤ N)
    (h2 : N < 2 ^ (P + 1)) (hB : 1 ≤ e + P + 127) :
    Binary32.roundExact s N e =
      if 255 * 2 ^ 23 ≤ (e + P + 126).toNat * 2 ^ 23 + shiftRightRNE N (P - 23) then
        Binary32.infBits s
      else BitVec.ofNat 32 (Binary32.signBit s + ((e + P + 126).toNat * 2 ^ 23 +
        shiftRightRNE N (P - 23))) := by
  have hN : N ≠ 0 := by have := Nat.two_pow_pos P; omega
  have hlog := Ieee754.Binary64.log2_eq_of_bounds h1 h2
  have hq : Binary32.quantum ((Nat.log2 N : Int) + e) = P + e - 23 := by
    rw [hlog]; unfold Binary32.quantum; omega
  have hm : (if P + e - 23 ≤ e then N * 2 ^ (e - (P + e - 23)).toNat
      else shiftRightRNE N ((P + e - 23) - e).toNat) = shiftRightRNE N (P - 23) := by
    by_cases hP' : P = 23
    · subst hP'
      rw [ite_eq_left (show ((23 : Nat) : Int) + e - 23 ≤ e by omega),
        show (e - ((23 : Nat) + e - 23)).toNat = 0 by omega, Nat.sub_self,
        Ieee754.Binary64.shiftRightRNE_zero]
      simp
    · rw [ite_eq_right (by omega)]; congr 1; omega
  have hp : 2 ^ P = 2 ^ 23 * 2 ^ (P - 23) := by rw [← Nat.pow_add]; congr 1; omega
  have hp1 : 2 ^ (P + 1) = 2 ^ 24 * 2 ^ (P - 23) := by rw [← Nat.pow_add]; congr 1; omega
  have hd := Nat.two_pow_pos (P - 23)
  have lo' : 2 ^ 23 ≤ N / 2 ^ (P - 23) := (Nat.le_div_iff_mul_le hd).2 (hp ▸ h1)
  have hi' : N / 2 ^ (P - 23) < 2 ^ 24 := (Nat.div_lt_iff_lt_mul hd).2 (hp1 ▸ h2)
  have := Ieee754.Binary64.shiftRightRNE_ge N (P - 23)
  have := Ieee754.Binary64.shiftRightRNE_le N (P - 23)
  have lo : 2 ^ 23 ≤ shiftRightRNE N (P - 23) := by omega
  have hi : shiftRightRNE N (P - 23) ≤ 2 ^ 24 := by omega
  unfold Binary32.roundExact
  rw [ite_eq_right hN]
  simp only [hq, hm]
  generalize shiftRightRNE N (P - 23) = r at lo hi ⊢
  generalize hBn : (e + P + 126).toNat = Bn
  have hBn' : (Bn : Int) = e + P + 126 := by omega
  simp only [Nat.reducePow] at lo hi ⊢
  unfold Binary32.pack
  by_cases hc : r = 16777216
  · subst hc
    simp only [Nat.reducePow, ↓reduceIte, Nat.lt_irrefl]
    by_cases ho : (255 : Int) ≤ P + e - 23 + 1 + 150
    · have h' : 255 * 8388608 ≤ Bn * 8388608 + 16777216 := by omega
      simp only [ho, h', ↓reduceIte]
    · have h' : ¬ 255 * 8388608 ≤ Bn * 8388608 + 16777216 := by omega
      simp only [ho, h', ↓reduceIte]
      exact congrArg (BitVec.ofNat 32) (by omega)
  · have hl : ¬ r < 8388608 := by omega
    simp only [hc, hl, Nat.reducePow, ↓reduceIte]
    by_cases ho : (255 : Int) ≤ P + e - 23 + 150
    · have h' : 255 * 8388608 ≤ Bn * 8388608 + r := by omega
      simp only [ho, h', ↓reduceIte]
    · have h' : ¬ 255 * 8388608 ≤ Bn * 8388608 + r := by omega
      simp only [ho, h', ↓reduceIte]
      exact congrArg (BitVec.ofNat 32) (by omega)

theorem sqrtf_finite_eq {a : Binary32.Bits} {m : Nat} {e : Int}
    (hd : Binary32.decode a = .finite false m e)
    {N t F G : Nat} (ht : 1 ≤ t)
    (hn : m * 2 ^ (if e % 2 = 0 then sqrtExtra else sqrtExtra + 1) = N * 4 ^ t)
    (hN1 : 2 ^ 46 ≤ N) (hN2 : N < 2 ^ 48) (hG : G + 1 = 2 * F)
    (h1 : G * G < 4 * N) (h2 : 4 * N < (G + 2) * (G + 2))
    (hB : 1 ≤ (e - (if e % 2 = 0 then sqrtExtra else sqrtExtra + 1)) / 2 - 1 + ((24 + t : Nat) : Int) + 127)
    (hO : ((e - (if e % 2 = 0 then sqrtExtra else sqrtExtra + 1)) / 2 - 1 + ((24 + t : Nat) : Int)
        + 126).toNat * 2 ^ 23 + F < 255 * 2 ^ 23) :
    Binary32.sqrt a = BitVec.ofNat 32 (((e - (if e % 2 = 0 then sqrtExtra else sqrtExtra + 1)) / 2 - 1 +
        ((24 + t : Nat) : Int) + 126).toNat * 2 ^ 23 + F) := by
  unfold Binary32.sqrt
  rw [hd]
  simp only [Bool.false_eq_true, ↓reduceIte]
  generalize hk : (if e % 2 = 0 then sqrtExtra else sqrtExtra + 1) = k at *
  have hb : 2 ^ (23 + t) * 2 ^ (23 + t) ≤ N * 4 ^ t ∧
      N * 4 ^ t < 2 ^ (23 + t + 1) * 2 ^ (23 + t + 1) := by
    have e4 : 4 ^ t = 2 ^ t * 2 ^ t := by rw [← Nat.pow_add, show t + t = 2 * t by omega, Nat.pow_mul]
    have ea : 2 ^ (23 + t) * 2 ^ (23 + t) = 2 ^ 46 * 4 ^ t := by
      rw [e4, Nat.pow_add, show (2 : Nat) ^ 46 = 2 ^ 23 * 2 ^ 23 by rw [← Nat.pow_add]]; grind
    have eb : 2 ^ (23 + t + 1) * 2 ^ (23 + t + 1) = 2 ^ 48 * 4 ^ t := by
      rw [e4, show 23 + t + 1 = 24 + t by omega, Nat.pow_add,
        show (2 : Nat) ^ 48 = 2 ^ 24 * 2 ^ 24 by rw [← Nat.pow_add]]; grind
    have h4 : 0 < 4 ^ t := Nat.pow_pos (by decide)
    rw [ea, eb]
    exact ⟨Nat.mul_le_mul_right _ hN1, Nat.mul_lt_mul_of_pos_right hN2 h4⟩
  rw [hn]
  obtain ⟨r1, r2⟩ := sqrt_binade hb.1 hb.2
  unfold Binary32.roundNearestEven
  simp only [decide_eq_true_eq]
  generalize hX : 2 * Nat.sqrt (N * 4 ^ t) + (if Nat.sqrt (N * 4 ^ t) * Nat.sqrt (N * 4 ^ t) ≠ N * 4 ^ t
    then 1 else 0) = X
  have hF := sqrt_rne (N := N) (F := F) (G := G) (t := t) ht hG h1 h2
  rw [hX] at hF
  have hs : (if Nat.sqrt (N * 4 ^ t) * Nat.sqrt (N * 4 ^ t) ≠ N * 4 ^ t then 1 else 0) ≤ 1 := by
    split <;> omega
  have hX1 : 2 ^ (24 + t) ≤ X := by
    rw [show 24 + t = (23 + t) + 1 by omega, Nat.pow_succ]; omega
  have hX2 : X < 2 ^ (24 + t + 1) := by
    rw [show 24 + t + 1 = (23 + t + 1) + 1 by omega, Nat.pow_succ]; omega
  rw [sqrtf_roundExact_normal false (P := 24 + t) _ (by omega) hX1 hX2 hB,
    show 24 + t - 23 = t + 1 by omega, hF, ite_eq_right (by omega)]
  simp [Binary32.signBit]

end Builtins.Float
