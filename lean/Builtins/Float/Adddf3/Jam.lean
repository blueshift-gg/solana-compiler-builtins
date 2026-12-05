import Builtins.Float.Divdf3.RoundExtra

/-!
# `__adddf3`, layer 2: shifting right with a sticky bit (proved)

`jam x k = (x >> k) | [x mod 2^k ≠ 0]` is the right shift with a sticky bit that
`__adddf3` applies three times: aligning `b`'s significand, the carry out of a sum, and
the shift into the subnormal range. Nothing here mentions bytecode.

* `jam_eq`: `jam x k = 2·⌊x / 2^(k+1)⌋ + [x mod 2^(k+1) ≠ 0]`: the bits of `x` from
  `k + 1` up, and a sticky bit for all the bits below (the `|` only sets bit 0, which
  already summarises bit `k`).
* `jam_jam`: two of them are one (`jam (jam x j) k = jam x (j + k)`).
* `jam_add`, `jam_sub`: adding or subtracting the jammed `jam B k` to an even `A` is
  jamming the exact `A·2^k ± B`. So the aligned sum and difference of the builtin are
  the jammed exact sum and difference.
* `roundExact_jam`: rounding sees only `jam V j` of the exact `V` (at an exponent `j`
  above) once `jam V j ≥ 2^54` (`roundExact_congr_low` of `Divdf3/RoundExtra.lean`).
* `shiftRightRNE_jam`: rounding `jam x j` by `K ≥ 2` bits is rounding `x` by `j + K`
  bits (the subnormal shift).
-/

namespace Builtins.Float.Adddf3

open Ieee754.Binary64

/-- The sticky bit of `L`: `1` iff `L ≠ 0`. -/
def stk (L : Nat) : Nat := if L = 0 then 0 else 1

/-- `x` shifted right by `k` with a sticky bit: `(x >> k) | [x mod 2^k ≠ 0]`. -/
def jam (x k : Nat) : Nat := x / 2 ^ k ||| stk (x % 2 ^ k)

theorem stk_le (L : Nat) : stk L ≤ 1 := by unfold stk; split <;> omega

/-- Or-ing a bit into bit 0 of `2q + b`. -/
theorem two_mul_add_or {q b c : Nat} (hb : b ≤ 1) (hc : c ≤ 1) :
    (2 * q + b) ||| c = 2 * q + (b ||| c) := by
  have h1 := Nat.two_pow_add_eq_or_of_lt (i := 1) (show b < 2 ^ 1 by omega) q
  rw [Nat.pow_one] at h1
  have hbc : b ||| c < 2 ^ 1 := by
    rcases (show b = 0 ∨ b = 1 by omega) with rfl | rfl <;>
      rcases (show c = 0 ∨ c = 1 by omega) with rfl | rfl <;> decide
  rw [h1, Nat.or_assoc, ← Nat.pow_one 2, ← Nat.two_pow_add_eq_or_of_lt hbc q]

/-- `x mod (a·b)` is zero iff `x mod a` and `⌊x / a⌋ mod b` are. -/
theorem mod_mul_eq_zero (x : Nat) {a : Nat} (ha : 0 < a) (b : Nat) :
    x % (a * b) = 0 ↔ x % a = 0 ∧ x / a % b = 0 := by
  rw [Nat.mod_mul]
  constructor
  · intro h
    have h1 : x % a = 0 := by omega
    refine ⟨h1, ?_⟩
    rw [h1, Nat.zero_add] at h
    exact (Nat.mul_eq_zero.1 h).resolve_left (by omega)
  · rintro ⟨h1, h2⟩; rw [h1, h2]; simp

theorem stk_eq_zero {L : Nat} : stk L = 0 ↔ L = 0 := by unfold stk; split <;> simp_all

theorem stk_congr {L M : Nat} (h : L = 0 ↔ M = 0) : stk L = stk M := by
  unfold stk
  by_cases hL : L = 0
  · rw [ite_eq_left hL, ite_eq_left (h.1 hL)]
  · rw [ite_eq_right hL, ite_eq_right (mt h.2 hL)]

/-- `jam x k`: the bits of `x` from `k + 1` up and the sticky bit of the rest. -/
theorem jam_eq (x k : Nat) : jam x k = 2 * (x / 2 ^ (k + 1)) + stk (x % 2 ^ (k + 1)) := by
  unfold jam
  have hd : x / 2 ^ k = 2 * (x / 2 ^ (k + 1)) + x / 2 ^ k % 2 := by
    rw [Nat.pow_succ, ← Nat.div_div_eq_div_mul]; omega
  rw [hd, two_mul_add_or (by omega) (stk_le _)]
  congr 1
  have e : x % 2 ^ (k + 1) = 0 ↔ x % 2 ^ k = 0 ∧ x / 2 ^ k % 2 = 0 := by
    rw [Nat.pow_succ]; exact mod_mul_eq_zero x (Nat.two_pow_pos k) 2
  unfold stk
  by_cases h1 : x % 2 ^ k = 0 <;> rcases Nat.mod_two_eq_zero_or_one (x / 2 ^ k) with h2 | h2 <;>
    simp [h1, h2, e]

theorem jam_zero (x : Nat) : jam x 0 = x := by simp [jam, stk, Nat.mod_one]

/-- Two right shifts with sticky bits are one. -/
theorem jam_jam (x j k : Nat) : jam (jam x j) k = jam x (j + k) := by
  rw [jam_eq (jam x j), jam_eq x j, jam_eq x (j + k)]
  have hc := stk_le (x % 2 ^ (j + 1))
  have hP : 2 ^ (j + k + 1) = 2 ^ (j + 1) * 2 ^ k := by rw [← Nat.pow_add]; congr 1; omega
  have hQ : 2 ^ (k + 1) = 2 * 2 ^ k := by rw [Nat.pow_succ, Nat.mul_comm]
  have h2 : (2 * (x / 2 ^ (j + 1)) + stk (x % 2 ^ (j + 1))) % 2 = 0 ↔
      stk (x % 2 ^ (j + 1)) = 0 := by omega
  congr 1
  · congr 1
    rw [hP, hQ, ← Nat.div_div_eq_div_mul, ← Nat.div_div_eq_div_mul]
    congr 1; omega
  · apply stk_congr
    rw [hP, hQ, mod_mul_eq_zero _ (by decide), mod_mul_eq_zero _ (Nat.two_pow_pos _),
      show (2 * (x / 2 ^ (j + 1)) + stk (x % 2 ^ (j + 1))) / 2 = x / 2 ^ (j + 1) by omega,
      h2, stk_eq_zero]

/-- Adding the jammed `B` to an even `A` is jamming the exact sum `A·2^k + B`. -/
theorem jam_add {A : Nat} (B k : Nat) (hA : A % 2 = 0) :
    jam (A * 2 ^ k + B) k = A + jam B k := by
  rw [jam_eq, jam_eq]
  have hP : A * 2 ^ k = A / 2 * 2 ^ (k + 1) := by
    rw [Nat.pow_succ, ← Nat.mul_assoc, Nat.mul_comm (A / 2) (2 ^ k), Nat.mul_assoc,
      Nat.mul_comm (2 ^ k)]
    congr 1; omega
  have hp := Nat.two_pow_pos (k + 1)
  rw [hP, Nat.add_comm (A / 2 * 2 ^ (k + 1)), Nat.add_mul_div_right _ _ hp,
    Nat.add_mul_mod_self_right]
  omega

/-- Subtracting the jammed `B` from an even `A` is jamming the exact difference
`A·2^k - B` (the sticky bit borrows from the bits above it). -/
theorem jam_sub {A : Nat} (B k : Nat) (hA : A % 2 = 0) (hB : B ≤ A * 2 ^ k) :
    jam (A * 2 ^ k - B) k = A - jam B k := by
  rw [jam_eq, jam_eq]
  have hP : A * 2 ^ k = A / 2 * 2 ^ (k + 1) := by
    rw [Nat.pow_succ, ← Nat.mul_assoc, Nat.mul_comm (A / 2) (2 ^ k), Nat.mul_assoc,
      Nat.mul_comm (2 ^ k)]
    congr 1; omega
  have hp := Nat.two_pow_pos (k + 1)
  have hdm := Nat.div_add_mod B (2 ^ (k + 1))
  have hr := Nat.mod_lt B hp
  rw [hP] at hB ⊢
  generalize 2 ^ (k + 1) = P at hp hdm hr hB ⊢
  generalize B / P = h at hdm ⊢
  generalize B % P = r at hdm hr ⊢
  subst hdm
  have hA2 : A = 2 * (A / 2) := by omega
  generalize A / 2 = A' at hA2 hB ⊢
  subst hA2
  by_cases hr0 : r = 0
  · subst hr0
    have hh : h ≤ A' :=
      Nat.le_of_mul_le_mul_right (by rw [Nat.mul_comm h P]; omega) hp
    obtain ⟨d, rfl⟩ : ∃ d, A' = h + d := ⟨A' - h, by omega⟩
    have e : (h + d) * P - (P * h + 0) = d * P := by
      rw [Nat.add_mul, Nat.mul_comm P h]; omega
    rw [e, Nat.mul_div_cancel _ hp, Nat.mul_mod_left]
    simp [stk]; omega
  · have hh : h < A' :=
      Nat.lt_of_mul_lt_mul_right (a := P) (by rw [Nat.mul_comm h P]; omega)
    obtain ⟨d, rfl⟩ : ∃ d, A' = h + 1 + d := ⟨A' - h - 1, by omega⟩
    have e : (h + 1 + d) * P - (P * h + r) = d * P + (P - r) := by
      rw [Nat.add_mul, Nat.add_mul, Nat.one_mul, Nat.mul_comm P h]; omega
    rw [e, Nat.add_comm (d * P), Nat.add_mul_div_right _ _ hp, Nat.add_mul_mod_self_right,
      Nat.div_eq_of_lt (show P - r < P by omega), Nat.mod_eq_of_lt (show P - r < P by omega)]
    simp only [stk, show ¬ P - r = 0 by omega, hr0, ↓reduceIte]; omega

/-- `jam x j · 2^j`: the high part of `x` with a sticky low part. -/
theorem jam_mul_pow (x j : Nat) :
    jam x j * 2 ^ j = x / 2 ^ (j + 1) * 2 ^ (j + 1) + stk (x % 2 ^ (j + 1)) * 2 ^ j := by
  rw [jam_eq, Nat.add_mul, Nat.pow_succ]
  congr 1
  rw [Nat.mul_comm 2, Nat.mul_assoc, Nat.mul_comm 2]

theorem stk_mul_lt (L j : Nat) : stk L * 2 ^ j < 2 ^ (j + 1) := by
  have := stk_le L
  have := Nat.two_pow_pos j
  rw [Nat.pow_succ]
  rcases (show stk L = 0 ∨ stk L = 1 by omega) with h | h <;> rw [h] <;> omega

theorem stk_mul_eq_zero (L j : Nat) : stk L * 2 ^ j = 0 ↔ L = 0 := by
  have := Nat.two_pow_pos j
  rw [Nat.mul_eq_zero, stk_eq_zero]
  constructor
  · rintro (h | h); exact h; omega
  · exact Or.inl

/-- Rounding sees only `jam V j` of the exact `V` (at an exponent `j` above), once that
is at least `2^54`. -/
theorem roundExact_jam (s : Bool) (V j : Nat) (E : Int) (h : 2 ^ 54 ≤ jam V j) :
    roundExact s V (E - j) = roundExact s (jam V j) E := by
  rw [← roundExact_mul_pow s (jam V j) E j, jam_mul_pow]
  have hdm := Nat.div_add_mod V (2 ^ (j + 1))
  rw [Nat.mul_comm] at hdm
  conv => lhs; rw [← hdm]
  have hH : 2 ^ 53 ≤ V / 2 ^ (j + 1) := by
    rw [jam_eq] at h; have := stk_le (V % 2 ^ (j + 1)); omega
  apply Divdf3.roundExact_congr_low s _ hH (Nat.mod_lt _ (Nat.two_pow_pos _)) (stk_mul_lt _ _)
  exact (stk_mul_eq_zero _ _).symm

/-- Rounding `jam x j` by `K ≥ 2` bits is rounding `x` by `j + K` bits. -/
theorem shiftRightRNE_jam (x j : Nat) {K : Nat} (hK : 2 ≤ K) :
    shiftRightRNE (jam x j) K = shiftRightRNE x (j + K) := by
  rw [← shiftRightRNE_mul_pow (jam x j) (k := K) (by omega) j, jam_mul_pow,
    Nat.add_comm j K]
  have hdm := Nat.div_add_mod x (2 ^ (j + 1))
  rw [Nat.mul_comm] at hdm
  conv => rhs; rw [← hdm]
  have hK' : K + j - 1 = (j + 1) + (K - 2) := by omega
  have h1 := Nat.mod_lt x (Nat.two_pow_pos (j + 1))
  have h2 := stk_mul_lt (x % 2 ^ (j + 1)) j
  apply Divdf3.shiftRightRNE_congr (by omega)
  · rw [hK', Divdf3.div_pow_mul_add _ h1, Divdf3.div_pow_mul_add _ h2]
  · rw [hK', Divdf3.mod_pow_mul_add_eq_zero _ h1, Divdf3.mod_pow_mul_add_eq_zero _ h2,
      stk_mul_eq_zero]

/-- Jamming by at least the width leaves only the sticky bit. -/
theorem jam_of_lt {x k : Nat} (hx : x < 2 ^ k) (h0 : x ≠ 0) : jam x k = 1 := by
  unfold jam stk
  rw [Nat.div_eq_of_lt hx, Nat.mod_eq_of_lt hx, ite_eq_right h0]; rfl

/-- No sticky bit when the dropped bits are zero. -/
theorem jam_of_dvd {x k : Nat} (h : x % 2 ^ k = 0) : jam x k = x / 2 ^ k := by
  unfold jam stk; rw [ite_eq_left h, Nat.or_zero]

/-- `jam x j = 0` only for `x = 0`. -/
theorem eq_zero_of_jam {x j : Nat} (h : jam x j = 0) : x = 0 := by
  rw [jam_eq] at h
  have hdm := Nat.div_add_mod x (2 ^ (j + 1))
  have h1 : x / 2 ^ (j + 1) = 0 := by omega
  have h2 : stk (x % 2 ^ (j + 1)) = 0 := by omega
  rw [stk_eq_zero] at h2
  rw [h1, h2, Nat.mul_zero] at hdm; omega

end Builtins.Float.Adddf3
