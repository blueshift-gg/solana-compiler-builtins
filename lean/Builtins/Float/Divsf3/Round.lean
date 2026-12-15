import Ieee754.Binary32
import Builtins.Float.Round
import Builtins.Float.Divdf3.RoundExtra

/-!
# `__divsf3`, layer 2: binary32 rounding lemmas (proved)

Facts about `Ieee754.Binary32.roundExact` that the f32 division needs, the binary32
twins of `Builtins/Float/Round.lean` and `Builtins/Float/Divdf3/RoundExtra.lean` (whose
format-free `Nat` lemmas are reused). Nothing here mentions bytecode.

* `roundExact32_mul_pow`: scaling the exact significand by `2^j` and the exponent by
  `-j` does not change the result.
* `roundExact32_small`: a value below `2^(p + e)` with `p + e + 1 ≤ -149` (below half
  the smallest subnormal) rounds to `±0`.
* `roundExact32_congr_low`: `roundExact` cannot tell `a·2^p + l₁` from `a·2^p + l₂`
  (`l₁, l₂ < 2^p`, both zero or both nonzero) once its ulp is above `2^(p + e)`:
  `a ≥ 2^24`, or `p + e + 1 ≤ -149`.
* `roundExact32_sticky_refine`: a quotient with `j` more bits plus its sticky bit rounds
  like the coarser quotient plus its sticky bit, under the same condition.
* `roundRat32_of_quot`: so the binary32 rounding `roundRat` of `A / B · 2^E` is the
  rounding of any quotient `⌊A·2^k / B⌋` with at least 25 bits, with its sticky bit.
-/

namespace Builtins.Float.Divsf3

open Ieee754.Binary64 (shiftRightRNE roundMant log2_eq_of_bounds log2_bounds log2_mul_pow
  roundMant_mul_pow shiftRightRNE_eq_add)
open Builtins.Float.Divdf3 (shiftRightRNE_congr div_pow_mul_add mod_pow_mul_add_eq_zero)

/-- `Binary32.roundExact`, through `roundMant`. -/
theorem roundExact32_eq_roundMant (s : Bool) (m : Nat) (e : Int) :
    Ieee754.Binary32.roundExact s m e =
      if m = 0 then Ieee754.Binary32.zeroBits s
      else if roundMant m e (Ieee754.Binary32.quantum ((Nat.log2 m : Int) + e)) = 2 ^ 24 then
        Ieee754.Binary32.pack s (2 ^ 23) (Ieee754.Binary32.quantum ((Nat.log2 m : Int) + e) + 1)
      else Ieee754.Binary32.pack s (roundMant m e (Ieee754.Binary32.quantum ((Nat.log2 m : Int) + e)))
        (Ieee754.Binary32.quantum ((Nat.log2 m : Int) + e)) := rfl

/-- Scaling the exact significand by `2^j` and the exponent by `-j` does not change the
rounded value. -/
theorem roundExact32_mul_pow (s : Bool) (m : Nat) (e : Int) (j : Nat) :
    Ieee754.Binary32.roundExact s (m * 2 ^ j) (e - j) = Ieee754.Binary32.roundExact s m e := by
  by_cases hm : m = 0
  · subst hm; simp [Ieee754.Binary32.roundExact]
  have hm' : m * 2 ^ j ≠ 0 := Nat.mul_ne_zero hm (by have := Nat.two_pow_pos j; omega)
  rw [roundExact32_eq_roundMant, roundExact32_eq_roundMant, ite_eq_right hm', ite_eq_right hm,
    log2_mul_pow hm]
  have hq : (((Nat.log2 m + j : Nat) : Int) + (e - j)) = (Nat.log2 m : Int) + e := by
    push_cast; omega
  rw [hq, roundMant_mul_pow]

theorem shiftRightRNE_small' {m K : Nat} (hK : 0 < K) (h : m < 2 ^ (K - 1)) :
    shiftRightRNE m K = 0 := by
  have hP : 2 ^ K = 2 * 2 ^ (K - 1) := by rw [← Nat.pow_succ']; congr 1; omega
  rw [shiftRightRNE_eq_add m hK, Nat.div_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega),
    ite_eq_right (by omega)]

/-- A value `m · 2^e` with `m < 2^p` and `p + e + 1 ≤ -149` is below half the smallest
subnormal: it rounds to `±0`. -/
theorem roundExact32_small (s : Bool) {m p : Nat} {e : Int} (hm : m < 2 ^ p)
    (hpe : (p : Int) + e + 1 ≤ -149) :
    Ieee754.Binary32.roundExact s m e = Ieee754.Binary32.zeroBits s := by
  by_cases h0 : m = 0
  · subst h0; rfl
  have hL : Nat.log2 m < p := (Nat.log2_lt h0).2 hm
  rw [roundExact32_eq_roundMant, ite_eq_right h0]
  have hq : Ieee754.Binary32.quantum ((Nat.log2 m : Int) + e) = -149 := by
    unfold Ieee754.Binary32.quantum; omega
  have hr : roundMant m e (-149) = 0 := by
    unfold roundMant
    rw [ite_eq_right (by omega)]
    apply shiftRightRNE_small' (by omega)
    exact Nat.lt_of_lt_of_le hm (Nat.pow_le_pow_right (by decide) (by omega))
  rw [hq, hr, ite_eq_right (by decide)]
  unfold Ieee754.Binary32.pack Ieee754.Binary32.zeroBits
  rw [ite_eq_left (by decide)]
  rfl

/-- `roundExact` only sees the high part `a` and whether the low part is zero, once the
result's ulp is above `2^(p + e)`: `a ≥ 2^24`, or `p + e + 1 ≤ -149` (with `a ≠ 0`). -/
theorem roundExact32_congr_low (s : Bool) {a p l₁ l₂ : Nat} (e : Int) (ha0 : a ≠ 0)
    (ha : 2 ^ 24 ≤ a ∨ (p : Int) + e + 1 ≤ -149)
    (h₁ : l₁ < 2 ^ p) (h₂ : l₂ < 2 ^ p) (hz : l₁ = 0 ↔ l₂ = 0) :
    Ieee754.Binary32.roundExact s (a * 2 ^ p + l₁) e =
      Ieee754.Binary32.roundExact s (a * 2 ^ p + l₂) e := by
  obtain ⟨hL1, hL2⟩ := log2_bounds ha0
  have hLa : 24 ≤ Nat.log2 a ∨ (p : Int) + e + 1 ≤ -149 := by
    rcases ha with h | h
    · exact Or.inl ((Nat.le_log2 ha0).2 h)
    · exact Or.inr h
  generalize Nat.log2 a = L at hL1 hL2 hLa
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
  rw [roundExact32_eq_roundMant, roundExact32_eq_roundMant, ite_eq_right (hne _),
    ite_eq_right (hne _), hlog _ h₁, hlog _ h₂]
  generalize hq : Ieee754.Binary32.quantum (((L + p : Nat) : Int) + e) = q
  have hqe : (p : Int) + 1 + e ≤ q := by
    rw [← hq]; unfold Ieee754.Binary32.quantum; omega
  have hm : ∀ l, roundMant (a * 2 ^ p + l) e q = shiftRightRNE (a * 2 ^ p + l) (q - e).toNat := by
    intro l; unfold roundMant; rw [ite_eq_right (by omega)]
  have heq : roundMant (a * 2 ^ p + l₁) e q = roundMant (a * 2 ^ p + l₂) e q := by
    rw [hm, hm]
    have hK : (q - e).toNat - 1 = p + ((q - e).toNat - 1 - p) := by omega
    apply shiftRightRNE_congr (by omega)
    · rw [hK, div_pow_mul_add _ h₁, div_pow_mul_add _ h₂]
    · rw [hK, mod_pow_mul_add_eq_zero _ h₁, mod_pow_mul_add_eq_zero _ h₂, hz]
  rw [heq]

/-- The quotient `⌊A·2^k / B⌋` and its sticky bit, as `roundNearestEven` feeds them to
`roundExact`. -/
def qst (A B k : Nat) : Nat := 2 * (A * 2 ^ k / B) + (if A * 2 ^ k % B = 0 then 0 else 1)

/-- A quotient with `j` more bits and its sticky bit rounds like the coarser quotient and
its sticky bit, once the coarse quotient has 25 bits or the sticky bit lies below half
the smallest subnormal. -/
theorem roundExact32_sticky_refine (s : Bool) (A B k j : Nat) (E : Int) (hB : 0 < B) (hq : 2 ^ 24 ≤ A * 2 ^ k / B ∨ E - k ≤ -150) :
    Ieee754.Binary32.roundExact s (qst A B (k + j)) (E - (k + j) - 1) =
      Ieee754.Binary32.roundExact s (qst A B k) (E - k - 1) := by
  unfold qst
  rw [show E - ((k : Int) + (j : Int)) - 1 = (E - k - 1) - (j : Int) by omega,
    ← roundExact32_mul_pow s _ (E - k - 1) j]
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
  -- the low parts: zero iff the remainder is
  have hlow1 : 2 * (r * 2 ^ j / B) + (if r * 2 ^ j % B = 0 then 0 else 1) < 2 ^ (j + 1) := by
    split <;> omega
  have hlow2 : (if r = 0 then 0 else 1) * 2 ^ j < 2 ^ (j + 1) := by
    split <;> omega
  have hz : (2 * (r * 2 ^ j / B) + (if r * 2 ^ j % B = 0 then 0 else 1) = 0) ↔
      ((if r = 0 then 0 else 1) * 2 ^ j = 0) := by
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
  by_cases hq0 : q = 0
  · -- a zero coarse quotient: both sides are below half the smallest subnormal
    have hE : E - k ≤ -150 := by
      rcases hq with h | h
      · rw [hq0] at h; exact absurd h (by decide)
      · exact h
    subst hq0
    simp only [Nat.zero_mul, Nat.zero_add]
    rw [roundExact32_small s hlow1 (by push_cast; omega),
      roundExact32_small s hlow2 (by push_cast; omega)]
  · exact roundExact32_congr_low s _ hq0
      (by rcases hq with h | h
          · exact Or.inl h
          · exact Or.inr (by push_cast; omega)) hlow1 hlow2 hz

/-- `roundRat` is the rounding of the quotient-plus-sticky at any precision `k` whose
quotient has 25 bits (or whose sticky bit lies below half the smallest subnormal). -/
theorem roundRat32_of_quot (s : Bool) (A B k : Nat) (E : Int) (hB : 0 < B)
    (hq : 2 ^ 24 ≤ A * 2 ^ k / B ∨ E - k ≤ -150) :
    Ieee754.Binary32.roundExact s (qst A B k) (E - k - 1) =
      Ieee754.Binary32.roundRat s A B E := by
  have hst : ∀ x : Nat, (if decide (x ≠ 0) = true then 1 else 0) = (if x = 0 then 0 else 1) := by
    intro x; by_cases h : x = 0 <;> simp [h]
  have hR : Ieee754.Binary32.roundRat s A B E =
      Ieee754.Binary32.roundExact s (qst A B (E + 150).toNat) (E - ((E + 150).toNat : Nat) - 1) := by
    unfold Ieee754.Binary32.roundRat Ieee754.Binary32.roundNearestEven qst
    simp only [hst]
  rw [hR]
  have hkm : E - (((E + 150).toNat : Nat) : Int) ≤ -150 := by omega
  generalize (E + 150).toNat = km at *
  have h1 := roundExact32_sticky_refine s A B k km E hB hq
  have h2 := roundExact32_sticky_refine s A B km k E hB (Or.inr hkm)
  rw [Nat.add_comm km k] at h2
  rw [← h1, show E - ((k : Int) + (km : Int)) - 1 = E - ((km : Int) + (k : Int)) - 1 by omega, h2]

end Builtins.Float.Divsf3
