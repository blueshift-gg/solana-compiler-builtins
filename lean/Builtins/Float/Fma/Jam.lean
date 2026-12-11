import Builtins.Float.Fma.Impl
import Builtins.Float.Fma.Round
import Builtins.Float.Fmaf.Jam
import Builtins.Float.Fmaf.Main

/-!
# `fma`, layer 2: the sticky shifts

The alignment shifts the operand whose last bit has the smaller exponent right, the bits
shifted out ORed into its last bit: `fmafJamN v k` (`Builtins/Float/Fmaf/Jam.lean`, `v / 2^k`
with its last bit set when `v mod 2^k ≠ 0`), here of a 128-bit `v = h·2^64 + l`:

* `fma_jamN_low`: by `k < 64`, the high word shifted and the low word with the high word's
  low bits above it and the sticky bit;
* `fma_jamN_high`: by `k + 64`, the high word's jam and the low word's sticky bit;
* `fma_jam_round`: an operand `b` (even) plus or minus the shifted `v` rounds as the exact
  `b·2^k ± v` does (the binary64 twin of `fmaf_jam_round`): either no bit was lost, or
  the result `S` is odd and the exact value lies strictly between `(S - 1)·2^k` and
  `(S + 1)·2^k`, which rounds as `S` (`fma_rx_sandwich`) as long as `|S| ≥ 2^54` or the
  exponent of `S`'s last bit is at most `-1076`.
-/

namespace Builtins.Float.Fma

open Ieee754
open Ieee754.Binary64 (signed roundExact_mul_pow)
open Builtins.Float.Fmaf (fmafJamN fmafJamN_exact fmafJamN_lossy fmaf_sandwich_int)

/-! ## 128-bit shifts -/

/-- Or-ing a bit below `2^64` into `h·2^64 + l` or-s it into `l`. -/
theorem fma_or_low (h l t : Nat) (hl : l < 2 ^ 64) (ht : t < 2 ^ 64) :
    (h * 2 ^ 64 + l) ||| t = h * 2 ^ 64 + (l ||| t) := by
  have hlt : l ||| t < 2 ^ 64 := Nat.or_lt_two_pow hl ht
  rw [← Nat.shiftLeft_eq, Nat.shiftLeft_add_eq_or_of_lt hl, Nat.shiftLeft_add_eq_or_of_lt hlt,
    Nat.or_assoc]

/-- The jam by `1 ≤ k < 64` of `h·2^64 + l`: the high word `h / 2^k`, and in the low word
`h`'s low `k` bits above `l / 2^k`, with the sticky bit of `l mod 2^k`. -/
theorem fma_jamN_low (h l k : Nat) (hl : l < 2 ^ 64) (hk1 : 1 ≤ k) (hk : k < 64) :
    fmafJamN (h * 2 ^ 64 + l) k = h / 2 ^ k * 2 ^ 64 +
      (h % 2 ^ k * 2 ^ (64 - k) + l / 2 ^ k ||| (if l % 2 ^ k = 0 then 0 else 1)) := by
  unfold fmafJamN
  have hp : 2 ^ 64 = 2 ^ k * 2 ^ (64 - k) := by rw [← Nat.pow_add]; congr 1; omega
  have hpk := Nat.two_pow_pos k
  have hpk' := Nat.two_pow_pos (64 - k)
  -- the quotient and remainder
  have hdm := Nat.div_add_mod h (2 ^ k)
  have hlq : l / 2 ^ k < 2 ^ (64 - k) := by
    rw [Nat.div_lt_iff_lt_mul hpk, Nat.mul_comm, ← hp]; exact hl
  have hmod : (h * 2 ^ 64 + l) % 2 ^ k = l % 2 ^ k := by
    rw [hp, Nat.mul_left_comm, Nat.add_comm, Nat.add_mul_mod_self_left]
  have hdiv : (h * 2 ^ 64 + l) / 2 ^ k = h / 2 ^ k * 2 ^ 64 + (h % 2 ^ k * 2 ^ (64 - k) + l / 2 ^ k) := by
    have e1 : h * 2 ^ 64 + l = (h * 2 ^ (64 - k) + l / 2 ^ k) * 2 ^ k + l % 2 ^ k := by
      rw [Nat.add_mul, Nat.mul_assoc, Nat.mul_comm (2 ^ (64 - k)), ← hp, Nat.add_assoc,
        Nat.mul_comm (l / 2 ^ k), Nat.div_add_mod]
    rw [e1, Nat.mul_comm _ (2 ^ k), Nat.mul_add_div hpk, Nat.div_eq_of_lt (Nat.mod_lt _ hpk),
      Nat.add_zero]
    conv => lhs; rw [← hdm]
    rw [Nat.add_mul, Nat.mul_comm (2 ^ k), Nat.mul_assoc, ← hp, Nat.add_assoc]
  have hsm : h % 2 ^ k * 2 ^ (64 - k) + l / 2 ^ k < 2 ^ 64 := by
    have : h % 2 ^ k < 2 ^ k := Nat.mod_lt _ hpk
    have : (h % 2 ^ k + 1) * 2 ^ (64 - k) ≤ 2 ^ k * 2 ^ (64 - k) := Nat.mul_le_mul_right _ this
    rw [Nat.add_mul, Nat.one_mul] at this
    omega
  rw [hmod, hdiv, fma_or_low _ _ _ hsm (by split <;> omega)]

/-- The jam by `k + 64` of `h·2^64 + l`: the jam of `h` by `k`, with `l`'s sticky bit. -/
theorem fma_jamN_high (h l k : Nat) (hl : l < 2 ^ 64) :
    fmafJamN (h * 2 ^ 64 + l) (k + 64) = fmafJamN h k ||| (if l = 0 then 0 else 1) := by
  unfold fmafJamN
  have hp : 2 ^ (k + 64) = 2 ^ 64 * 2 ^ k := by rw [← Nat.pow_add, Nat.add_comm]
  have hpk := Nat.two_pow_pos k
  have hdiv : (h * 2 ^ 64 + l) / 2 ^ (k + 64) = h / 2 ^ k := by
    rw [hp, ← Nat.div_div_eq_div_mul, Nat.mul_comm, Nat.mul_add_div (by decide),
      Nat.div_eq_of_lt hl, Nat.add_zero]
  have hmod : (h * 2 ^ 64 + l) % 2 ^ (k + 64) = h % 2 ^ k * 2 ^ 64 + l := by
    rw [hp, Nat.mod_mul, Nat.mul_comm h, Nat.mul_add_mod, Nat.mod_eq_of_lt hl,
      Nat.mul_add_div (by decide), Nat.div_eq_of_lt hl, Nat.add_zero, Nat.add_comm,
      Nat.mul_comm]
  have key : (if h % 2 ^ k * 2 ^ 64 + l = 0 then 0 else 1) =
      ((if h % 2 ^ k = 0 then 0 else 1) ||| (if l = 0 then 0 else 1) : Nat) := by
    have hm := Nat.mod_lt h hpk
    by_cases h1 : h % 2 ^ k = 0
    · rw [h1, Nat.zero_mul, Nat.zero_add]; simp
    · have : h % 2 ^ k * 2 ^ 64 + l ≠ 0 := by
        have : 2 ^ 64 ≤ h % 2 ^ k * 2 ^ 64 := Nat.le_mul_of_pos_left _ (by omega)
        omega
      rw [ite_eq_right this, ite_eq_right h1]
      by_cases h2 : l = 0
      · rw [ite_eq_left h2]; rfl
      · rw [ite_eq_right h2]; rfl
  rw [hdiv, hmod, Nat.or_assoc, key]

/-! ## Rounding the sum with a sticky shift -/

/-- The sum `S = ±b ± fmafJamN v k` (at the exponent `E`) against the exact `V = ±b·2^k ± v`
(at `E - k`): both zero or neither, with the same sign and the same rounding, when bits lost
leave `|S| ≥ 2^54` or `E ≤ -1076`. -/
theorem fma_jam_round (σb σv : Bool) (b v k : Nat) (E : Int) (hb : b % 2 = 0)
    (hsafe : v % 2 ^ k ≠ 0 → 2 ^ 54 + fmafJamN v k ≤ b ∨ E ≤ -1076) :
    (signed σb b + signed σv (fmafJamN v k) = 0 ↔ signed σb (b * 2 ^ k) + signed σv v = 0) ∧
    (signed σb b + signed σv (fmafJamN v k) ≠ 0 →
      Binary64.roundExact (decide (signed σb b + signed σv (fmafJamN v k) < 0))
          (signed σb b + signed σv (fmafJamN v k)).natAbs E =
        Binary64.roundExact (decide (signed σb (b * 2 ^ k) + signed σv v < 0))
          (signed σb (b * 2 ^ k) + signed σv v).natAbs (E - k)) := by
  have hp := Nat.two_pow_pos k
  have hsg : ∀ (σ : Bool) (n m : Nat), signed σ (n * m) = signed σ n * (m : Int) := by
    intro σ n m; cases σ <;> simp [signed, Int.neg_mul]
  by_cases hl : v % 2 ^ k = 0
  · -- exact: `V = S·2^k`
    have hj := fmafJamN_exact hl
    generalize fmafJamN v k = J at hj ⊢
    subst hj
    have hV : signed σb (b * 2 ^ k) + signed σv (J * 2 ^ k) =
        (signed σb b + signed σv J) * ((2 ^ k : Nat) : Int) := by
      rw [hsg, hsg, Int.add_mul]
    rw [hV]
    generalize signed σb b + signed σv J = S
    have ht : (0 : Int) < ((2 ^ k : Nat) : Int) := by omega
    refine ⟨⟨fun h => by rw [h, Int.zero_mul], fun h => ?_⟩, fun hS => ?_⟩
    · rcases Int.mul_eq_zero.mp h with h | h
      · exact h
      · omega
    · have hsign : decide (S * ((2 ^ k : Nat) : Int) < 0) = decide (S < 0) := by
        simp only [decide_eq_decide]
        constructor
        · intro h
          by_cases hn : S < 0
          · exact hn
          · exact absurd h (Int.not_lt.mpr (Int.mul_nonneg (by omega) (by omega)))
        · intro h; exact Int.mul_neg_of_neg_of_pos h ht
      rw [hsign, Int.natAbs_mul, Int.natAbs_natCast, roundExact_mul_pow]
  · -- bits lost: `S` odd, `V` within `2^k` of `S·2^k`
    obtain ⟨hodd, hlo, hhi, -, -⟩ := fmafJamN_lossy hl
    generalize hJ : fmafJamN v k = J at hodd hlo hhi hsafe ⊢
    have hS0 : signed σb b + signed σv J ≠ 0 := by
      cases σb <;> cases σv <;> simp only [signed, Bool.false_eq_true, ↓reduceIte] <;> omega
    have hJ1 : 1 ≤ J := by omega
    have hlo' : J * 2 ^ k - 2 ^ k < v := by rw [Nat.sub_mul, Nat.one_mul] at hlo; exact hlo
    have hhi' : v < J * 2 ^ k + 2 ^ k := by rw [Nat.add_mul, Nat.one_mul] at hhi; exact hhi
    have hle : 2 ^ k ≤ J * 2 ^ k := Nat.le_mul_of_pos_left _ hJ1
    have hc1 : (signed σb (b * 2 ^ k) + signed σv v) - (signed σb b + signed σv J) * ((2 ^ k : Nat) : Int)
        < ((2 ^ k : Nat) : Int) := by
      rw [Int.add_mul, ← hsg, ← hsg]
      generalize J * 2 ^ k = P at hlo' hhi' hle ⊢
      generalize b * 2 ^ k = Q
      cases σb <;> cases σv <;> simp only [signed, Bool.false_eq_true, ↓reduceIte] <;> omega
    have hc2 : (signed σb b + signed σv J) * ((2 ^ k : Nat) : Int) - (signed σb (b * 2 ^ k) + signed σv v)
        < ((2 ^ k : Nat) : Int) := by
      rw [Int.add_mul, ← hsg, ← hsg]
      generalize J * 2 ^ k = P at hlo' hhi' hle ⊢
      generalize b * 2 ^ k = Q
      cases σb <;> cases σv <;> simp only [signed, Bool.false_eq_true, ↓reduceIte] <;> omega
    obtain ⟨hsign, hV0, hX1, hX2⟩ := fmaf_sandwich_int _ _ _ hp hS0 hc1 hc2
    refine ⟨⟨fun h => absurd h hS0, fun h => absurd h hV0⟩, fun _ => ?_⟩
    rw [hsign]
    have hSodd : (signed σb b + signed σv J).natAbs % 2 = 1 := by
      cases σb <;> cases σv <;> simp only [signed, Bool.false_eq_true, ↓reduceIte] <;> omega
    symm
    apply fma_rx_sandwich _ E hSodd hX1 hX2
    rcases hsafe hl with h | h
    · left
      cases σb <;> cases σv <;> simp only [signed, Bool.false_eq_true, ↓reduceIte] <;> omega
    · right; exact h

end Builtins.Float.Fma
