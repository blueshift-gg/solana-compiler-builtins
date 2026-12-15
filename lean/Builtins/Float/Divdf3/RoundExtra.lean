import Builtins.Float.Round

/-!
# `__divdf3`, layer 2: extra rounding lemmas (proved)

Generic facts about `Ieee754.Binary64.roundExact` and `shiftRightRNE` that the division
proof needs on top of `Builtins/Float/Round.lean` (kept in their own module so that the
shared library stays untouched). Nothing here mentions bytecode.

* `shiftRightRNE_congr`: two significands with the same bits from the round bit up
  and the same "any bit below it" round alike.
* `roundExact_congr_low`: `roundExact` cannot tell `a·2^p + l₁` from `a·2^p + l₂`
  (`l₁, l₂ < 2^p`, both zero or both nonzero) once `a ≥ 2^53`: the result's ulp is
  above `2^p`, so only the high part and a sticky bit matter.
* `roundExact_sticky_refine`: the model's quotient with more bits plus a sticky bit
  rounds like a coarser quotient plus a sticky bit, as long as the coarse quotient is
  at least `2^53`. This is how `Binary64.div` (110 extra bits) meets the builtin's
  `Q = ⌊N·2^54/D⌋` with the sticky `N·2^54 mod D ≠ 0`.
* `shiftRightRNE_two_mul_add`: rounding `2Q + st` (a quotient with its sticky bit) by
  `K + 1` bits is the builtin's round-half-to-even on `Q`'s `K` dropped bits, with
  `st` breaking a tie.
-/

namespace Builtins.Float.Divdf3

open Ieee754.Binary64

/-- Rounding by `K` bits only sees the bits from `K - 1` up and whether any bit below
`K - 1` is set. -/
theorem shiftRightRNE_congr {m₁ m₂ K : Nat} (hK : 0 < K)
    (hq : m₁ / 2 ^ (K - 1) = m₂ / 2 ^ (K - 1))
    (hs : m₁ % 2 ^ (K - 1) = 0 ↔ m₂ % 2 ^ (K - 1) = 0) :
    shiftRightRNE m₁ K = shiftRightRNE m₂ K := by
  rw [shiftRightRNE_eq_round_sticky m₁ hK, shiftRightRNE_eq_round_sticky m₂ hK]
  have hk : 2 ^ K = 2 ^ (K - 1) * 2 := by rw [← Nat.pow_succ]; congr 1; omega
  rw [hk, ← Nat.div_div_eq_div_mul, ← Nat.div_div_eq_div_mul, hq]
  by_cases h : m₂ % 2 ^ (K - 1) = 0
  · simp only [h, hs.2 h]
  · have h' : ¬ m₁ % 2 ^ (K - 1) = 0 := fun h1 => h (hs.1 h1)
    simp only [ne_eq, h, h', not_false_eq_true, true_or, and_true]

/-- `(a·2^p + l) / 2^(p+c) = a / 2^c` for `l < 2^p`. -/
theorem div_pow_mul_add {a l p : Nat} (c : Nat) (hl : l < 2 ^ p) :
    (a * 2 ^ p + l) / 2 ^ (p + c) = a / 2 ^ c := by
  have hp := Nat.two_pow_pos p
  rw [Nat.pow_add, ← Nat.div_div_eq_div_mul, Nat.mul_comm a, Nat.mul_add_div hp,
    Nat.div_eq_of_lt hl, Nat.add_zero]

/-- `(a·2^p + l) mod 2^(p+c)` is zero iff `a mod 2^c` and `l` are, for `l < 2^p`. -/
theorem mod_pow_mul_add_eq_zero {a l p : Nat} (c : Nat) (hl : l < 2 ^ p) :
    (a * 2 ^ p + l) % 2 ^ (p + c) = 0 ↔ a % 2 ^ c = 0 ∧ l = 0 := by
  have hp := Nat.two_pow_pos p
  rw [Nat.pow_add, Nat.mod_mul, Nat.mul_comm a, Nat.mul_add_mod, Nat.mul_add_div hp,
    Nat.div_eq_of_lt hl, Nat.add_zero, Nat.mod_eq_of_lt hl]
  constructor
  · intro h
    have h1 : l = 0 := by omega
    have h2 : 2 ^ p * (a % 2 ^ c) = 0 := by omega
    exact ⟨(Nat.mul_eq_zero.1 h2).resolve_left (by omega), h1⟩
  · rintro ⟨h1, h2⟩
    rw [h1, h2, Nat.mul_zero]

/-- `roundExact` only sees the high part `a` and whether the low part is zero, once
`a ≥ 2^53`. -/
theorem roundExact_congr_low (s : Bool) {a p l₁ l₂ : Nat} (e : Int) (ha : 2 ^ 53 ≤ a)
    (h₁ : l₁ < 2 ^ p) (h₂ : l₂ < 2 ^ p) (hz : l₁ = 0 ↔ l₂ = 0) :
    roundExact s (a * 2 ^ p + l₁) e = roundExact s (a * 2 ^ p + l₂) e := by
  have ha0 : a ≠ 0 := by have := Nat.two_pow_pos 53; omega
  obtain ⟨hL1, hL2⟩ := log2_bounds ha0
  have hL53 : 53 ≤ Nat.log2 a := (Nat.le_log2 ha0).2 ha
  generalize Nat.log2 a = L at hL1 hL2 hL53
  -- both lie in the binade `[2^(L+p), 2^(L+p+1))`
  have hlog : ∀ l, l < 2 ^ p → Nat.log2 (a * 2 ^ p + l) = L + p := by
    intro l hl
    apply log2_eq_of_bounds
    · rw [Nat.pow_add]
      exact Nat.le_trans (Nat.mul_le_mul_right _ hL1) (Nat.le_add_right _ _)
    · have : (a + 1) * 2 ^ p ≤ 2 ^ (L + 1) * 2 ^ p := Nat.mul_le_mul_right _ hL2
      rw [Nat.add_mul, Nat.one_mul] at this
      rw [show L + p + 1 = (L + 1) + p by omega, Nat.pow_add]
      omega
  have hp := Nat.two_pow_pos p
  have hne : ∀ l, a * 2 ^ p + l ≠ 0 := by
    intro l; have : 0 < a * 2 ^ p := Nat.mul_pos (by omega) hp; omega
  rw [roundExact_eq_roundMant, roundExact_eq_roundMant, ite_eq_right (hne _),
    ite_eq_right (hne _), hlog _ h₁, hlog _ h₂]
  generalize hq : quantum (((L + p : Nat) : Int) + e) = q
  have hqe : (p : Int) + 1 + e ≤ q := by
    rw [← hq]; unfold quantum; omega
  have hm : ∀ l, l < 2 ^ p → l = 0 ∨ l ≠ 0 →
      roundMant (a * 2 ^ p + l) e q = shiftRightRNE (a * 2 ^ p + l) (q - e).toNat := by
    intro l _ _; unfold roundMant; rw [ite_eq_right (by omega)]
  have heq : roundMant (a * 2 ^ p + l₁) e q = roundMant (a * 2 ^ p + l₂) e q := by
    rw [hm _ h₁ (Classical.em _), hm _ h₂ (Classical.em _)]
    have hK : (q - e).toNat - 1 = p + ((q - e).toNat - 1 - p) := by omega
    apply shiftRightRNE_congr (by omega)
    · rw [hK, div_pow_mul_add _ h₁, div_pow_mul_add _ h₂]
    · rw [hK, mod_pow_mul_add_eq_zero _ h₁, mod_pow_mul_add_eq_zero _ h₂, hz]
  rw [heq]

/-- A quotient with `j` more bits and its sticky bit rounds like the coarser quotient and
its sticky bit, once the coarse quotient is at least `2^53`. -/
theorem roundExact_sticky_refine (s : Bool) (A B k j : Nat) (e : Int) (hB : 0 < B)
    (hq : 2 ^ 53 ≤ A * 2 ^ k / B) :
    roundExact s (2 * (A * 2 ^ (k + j) / B) + (if A * 2 ^ (k + j) % B = 0 then 0 else 1))
        (e - j) =
      roundExact s (2 * (A * 2 ^ k / B) + (if A * 2 ^ k % B = 0 then 0 else 1)) e := by
  rw [← roundExact_mul_pow s _ e j]
  have hdm := Nat.div_add_mod (A * 2 ^ k) B
  generalize A * 2 ^ k / B = q at hq hdm ⊢
  generalize hr : A * 2 ^ k % B = r at hdm ⊢
  have hrB : r < B := hr ▸ Nat.mod_lt _ hB
  have hsplit : A * 2 ^ (k + j) = B * (q * 2 ^ j) + r * 2 ^ j := by
    rw [Nat.pow_add, ← Nat.mul_assoc, ← hdm]; simp only [Nat.add_mul, Nat.mul_assoc]
  have hdiv : A * 2 ^ (k + j) / B = q * 2 ^ j + r * 2 ^ j / B := by
    rw [hsplit, Nat.mul_add_div hB]
  have hmod : A * 2 ^ (k + j) % B = r * 2 ^ j % B := by
    rw [hsplit, Nat.mul_add_mod]
  rw [hdiv, hmod]
  have hp := Nat.two_pow_pos j
  have ht : r * 2 ^ j / B < 2 ^ j := by
    apply (Nat.div_lt_iff_lt_mul hB).2
    rw [Nat.mul_comm (2 ^ j)]; exact Nat.mul_lt_mul_of_pos_right hrB hp
  have hpj : 2 ^ (j + 1) = 2 * 2 ^ j := by rw [Nat.pow_succ, Nat.mul_comm]
  have e1 : 2 * (q * 2 ^ j + r * 2 ^ j / B) + (if r * 2 ^ j % B = 0 then 0 else 1) =
      q * 2 ^ (j + 1) + (2 * (r * 2 ^ j / B) + (if r * 2 ^ j % B = 0 then 0 else 1)) := by
    rw [hpj]; simp only [Nat.mul_add, Nat.add_assoc]; congr 1
    rw [Nat.mul_comm 2, Nat.mul_assoc, Nat.mul_comm (2 ^ j)]
  have e2 : (2 * q + (if r = 0 then 0 else 1)) * 2 ^ j =
      q * 2 ^ (j + 1) + (if r = 0 then 0 else 1) * 2 ^ j := by
    rw [hpj, Nat.add_mul, Nat.mul_comm 2 q, Nat.mul_assoc]
  rw [e1, e2]
  apply roundExact_congr_low s _ hq
  · split <;> omega
  · split <;> omega
  · -- the low part is zero iff the remainder is
    have hdm2 := Nat.div_add_mod (r * 2 ^ j) B
    by_cases h0 : r = 0
    · subst h0; simp
    · have hrj : r * 2 ^ j ≠ 0 := Nat.mul_ne_zero h0 (by omega)
      simp only [h0, ↓reduceIte, Nat.one_mul]
      constructor
      · intro h; exfalso
        have h1 : r * 2 ^ j / B = 0 := by split at h <;> omega
        have h2 : r * 2 ^ j % B = 0 := by split at h <;> omega
        rw [h1, h2, Nat.mul_zero] at hdm2; exact hrj hdm2.symm
      · intro h; omega

/-- Rounding `2Q + st` (`st ≤ 1`) by `K + 1 ≥ 2` bits: the truncation `Q / 2^K` plus
the builtin's increment `discarded > halfway ∨ (discarded = halfway ∧ (st ∨ odd))`. -/
theorem shiftRightRNE_two_mul_add (Q st : Nat) {K : Nat} (hK : 0 < K) (hst : st ≤ 1) :
    shiftRightRNE (2 * Q + st) (K + 1) = Q / 2 ^ K +
      if 2 ^ (K - 1) < Q % 2 ^ K ∨
          (Q % 2 ^ K = 2 ^ (K - 1) ∧ (st = 1 ∨ Q / 2 ^ K % 2 = 1)) then 1 else 0 := by
  rw [shiftRightRNE_eq_add _ (by omega : 0 < K + 1), Nat.add_sub_cancel]
  have hk : 2 ^ (K + 1) = 2 * 2 ^ K := by rw [Nat.pow_succ, Nat.mul_comm]
  have hq : (2 * Q + st) / 2 ^ (K + 1) = Q / 2 ^ K := by
    rw [hk, ← Nat.div_div_eq_div_mul]; congr 1; omega
  have hr : (2 * Q + st) % 2 ^ (K + 1) = 2 * (Q % 2 ^ K) + st := by
    rw [hk, Nat.mod_mul, show (2 * Q + st) % 2 = st by omega,
      show (2 * Q + st) / 2 = Q by omega]; omega
  have hh : 2 ^ K = 2 * 2 ^ (K - 1) := by
    rw [Nat.mul_comm, ← Nat.pow_succ]; congr 1; omega
  have := Nat.mod_lt Q (Nat.two_pow_pos K)
  rw [hq, hr]
  generalize Q / 2 ^ K % 2 = o
  generalize Q % 2 ^ K = x at this ⊢
  rw [hh] at this ⊢
  generalize 2 ^ (K - 1) = h at this ⊢
  congr 1
  split <;> split <;> omega

end Builtins.Float.Divdf3
