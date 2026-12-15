import Ieee754.Binary64

/-!
# Rounding lemmas for the binary64 model (proved)

Facts about `Ieee754.Binary64.roundExact` and `shiftRightRNE`, stated over `Nat` so that
every float builtin proof can reuse them. Nothing here mentions bytecode.

* `Nat.log2`: `log2_eq_of_bounds` (the binade of `n` pins its `log2`), `log2_bounds`,
  `log2_mul_pow`.
* `shiftRightRNE` (`m / 2^k`, nearest, ties to even):
  - `shiftRightRNE_zero`, `shiftRightRNE_mul_pow_self` (exact when the dropped bits are
    zero), `shiftRightRNE_mul_pow` (extra trailing zeros do not change the result);
  - `shiftRightRNE_ge`, `shiftRightRNE_le`: the result is the truncation or one more;
  - `shiftRightRNE_eq_add`: the truncation plus the increment
    `[half ≤ rem ∧ (rem ≠ half ∨ odd)]`, where `rem = m % 2^k` and `half = 2^(k-1)`;
  - `shiftRightRNE_eq_round_sticky`: the same increment as `round ∧ (sticky ∨ lsb)`
    with `round` the bit `k-1` of `m` and `sticky` the bits below it.
* `roundExact`:
  - `roundMant` names the rounded significand `roundExact` computes, and
    `roundExact_eq_roundMant` unfolds `roundExact` through it;
  - `roundExact_mul_pow`: scaling the exact significand by `2^j` and the exponent by
    `-j` gives the same result (so a builtin may normalize its significand first);
  - `roundExact_normal`: for a significand `N` with leading bit `P ≥ 52`
    (`2^P ≤ N < 2^(P+1)`) and a normal result exponent (`1 ≤ e + P + 1023`), the
    result is the packing `signBit s + ((B - 1)·2^52 + r)` with
    `B - 1 = e + P + 1022` and `r = shiftRightRNE N (P - 52) ∈ [2^52, 2^53]`, or `±∞`
    when that reaches the exponent field `2047`. Adding the rounded significand with
    its implicit bit to `(B - 1)·2^52` is exactly what the builtins do: a rounding carry
    (`r = 2^53`) rolls into the exponent field.
-/

namespace Ieee754.Binary64

/-! ## `Nat.log2` -/

/-- The binade of `n` pins its `Nat.log2`. -/
theorem log2_eq_of_bounds {n L : Nat} (h1 : 2 ^ L ≤ n) (h2 : n < 2 ^ (L + 1)) :
    Nat.log2 n = L := by
  have hn : n ≠ 0 := by have := Nat.two_pow_pos L; omega
  have a := (Nat.le_log2 hn).2 h1
  have b := (Nat.log2_lt hn).2 h2
  omega

/-- A nonzero `n` lies in the binade of its `Nat.log2`. -/
theorem log2_bounds {n : Nat} (hn : n ≠ 0) :
    2 ^ Nat.log2 n ≤ n ∧ n < 2 ^ (Nat.log2 n + 1) :=
  ⟨(Nat.le_log2 hn).1 (Nat.le_refl _), (Nat.log2_lt hn).1 (Nat.lt_succ_self _)⟩

theorem log2_mul_pow {m : Nat} (hm : m ≠ 0) (j : Nat) :
    Nat.log2 (m * 2 ^ j) = Nat.log2 m + j := by
  obtain ⟨h1, h2⟩ := log2_bounds hm
  apply log2_eq_of_bounds
  · rw [Nat.pow_add]; exact Nat.mul_le_mul_right _ h1
  · rw [show Nat.log2 m + j + 1 = (Nat.log2 m + 1) + j by omega, Nat.pow_add]
    exact Nat.mul_lt_mul_of_pos_right h2 (Nat.two_pow_pos j)

/-! ## `shiftRightRNE` -/

theorem shiftRightRNE_zero (m : Nat) : shiftRightRNE m 0 = m := by simp [shiftRightRNE]

/-- No rounding when the dropped bits are zero. -/
theorem shiftRightRNE_mul_pow_self (a k : Nat) : shiftRightRNE (a * 2 ^ k) k = a := by
  unfold shiftRightRNE
  split
  · subst_vars; simp
  · have hp := Nat.two_pow_pos k
    have hh := Nat.two_pow_pos (k - 1)
    simp only [Nat.mul_div_cancel _ hp, Nat.mul_mod_left]
    rw [ite_eq_right (by omega)]

/-- Trailing zeros below the dropped bits do not change the rounding. -/
theorem shiftRightRNE_mul_pow (m : Nat) {k : Nat} (hk : 0 < k) (j : Nat) :
    shiftRightRNE (m * 2 ^ j) (k + j) = shiftRightRNE m k := by
  have hj := Nat.two_pow_pos j
  unfold shiftRightRNE
  rw [ite_eq_right (show ¬ (k + j = 0) by omega), ite_eq_right (show ¬ (k = 0) by omega)]
  have e1 : m * 2 ^ j / 2 ^ (k + j) = m / 2 ^ k := by
    rw [Nat.pow_add]; exact Nat.mul_div_mul_right _ _ hj
  have e2 : m * 2 ^ j % 2 ^ (k + j) = m % 2 ^ k * 2 ^ j := by
    rw [Nat.pow_add]; exact Nat.mul_mod_mul_right _ _ _
  have e3 : 2 ^ (k + j - 1) = 2 ^ (k - 1) * 2 ^ j := by
    rw [← Nat.pow_add]; congr 1; omega
  have c1 : 2 ^ (k - 1) * 2 ^ j < m % 2 ^ k * 2 ^ j ↔ 2 ^ (k - 1) < m % 2 ^ k :=
    Nat.mul_lt_mul_right hj
  have c2 : m % 2 ^ k * 2 ^ j = 2 ^ (k - 1) * 2 ^ j ↔ m % 2 ^ k = 2 ^ (k - 1) :=
    ⟨Nat.eq_of_mul_eq_mul_right hj, fun h => by rw [h]⟩
  simp only [e1, e2, e3, c1, c2]

/-- The rounded quotient is at least the truncated one. -/
theorem shiftRightRNE_ge (m k : Nat) : m / 2 ^ k ≤ shiftRightRNE m k := by
  unfold shiftRightRNE
  split
  · subst_vars; simp
  · dsimp only; split <;> omega

/-- The rounded quotient is at most the truncated one plus one. -/
theorem shiftRightRNE_le (m k : Nat) : shiftRightRNE m k ≤ m / 2 ^ k + 1 := by
  unfold shiftRightRNE
  split
  · subst_vars; simp
  · dsimp only; split <;> omega

/-- Round to nearest even as an increment of the truncated quotient: round up iff the
remainder is at least half and not a tie with an even quotient. -/
theorem shiftRightRNE_eq_add (m : Nat) {k : Nat} (hk : 0 < k) :
    shiftRightRNE m k = m / 2 ^ k +
      if 2 ^ (k - 1) ≤ m % 2 ^ k ∧ (m % 2 ^ k ≠ 2 ^ (k - 1) ∨ m / 2 ^ k % 2 = 1)
      then 1 else 0 := by
  unfold shiftRightRNE
  rw [ite_eq_right (show ¬ (k = 0) by omega)]
  dsimp only
  split <;> split <;> omega

/-- `shiftRightRNE_eq_add` with the round bit (bit `k - 1` of `m`) and the sticky bit
(any of the bits below it): round up iff `round ∧ (sticky ∨ lsb)`. -/
theorem shiftRightRNE_eq_round_sticky (m : Nat) {k : Nat} (hk : 0 < k) :
    shiftRightRNE m k = m / 2 ^ k +
      if m / 2 ^ (k - 1) % 2 = 1 ∧ (m % 2 ^ (k - 1) ≠ 0 ∨ m / 2 ^ k % 2 = 1)
      then 1 else 0 := by
  rw [shiftRightRNE_eq_add m hk]
  have hpk : 2 ^ k = 2 ^ (k - 1) * 2 := by
    rw [← Nat.pow_succ]; congr 1; omega
  have hr : m % 2 ^ k = m % 2 ^ (k - 1) + 2 ^ (k - 1) * (m / 2 ^ (k - 1) % 2) := by
    rw [hpk]; exact Nat.mod_mul
  have hs : m % 2 ^ (k - 1) < 2 ^ (k - 1) := Nat.mod_lt _ (Nat.two_pow_pos _)
  rw [hr]
  have hb2 : m / 2 ^ (k - 1) % 2 < 2 := Nat.mod_lt _ (by decide)
  generalize m / 2 ^ (k - 1) % 2 = b at hb2 ⊢
  generalize m % 2 ^ (k - 1) = c at hs ⊢
  generalize 2 ^ (k - 1) = h at hs ⊢
  have : b = 0 ∨ b = 1 := by omega
  rcases this with rfl | rfl <;> simp only [Nat.mul_zero, Nat.mul_one, Nat.add_zero]
  · rw [ite_eq_right (show ¬ (h ≤ c ∧ (c ≠ h ∨ m / 2 ^ k % 2 = 1)) by omega),
      ite_eq_right (show ¬ (0 = 1 ∧ (c ≠ 0 ∨ m / 2 ^ k % 2 = 1)) by omega)]
  · have e : (h ≤ c + h ∧ (c + h ≠ h ∨ m / 2 ^ k % 2 = 1)) ↔
        (c ≠ 0 ∨ m / 2 ^ k % 2 = 1) := by omega
    simp only [e, true_and]

/-! ## `roundExact` -/

/-- The rounded significand `roundExact s m e` computes for the quantum exponent `q`:
`m · 2^(e - q)`, exactly when `q ≤ e`, else rounded to nearest even. -/
def roundMant (m : Nat) (e q : Int) : Nat :=
  if q ≤ e then m * 2 ^ (e - q).toNat else shiftRightRNE m (q - e).toNat

/-- `roundExact`, through `roundMant`. -/
theorem roundExact_eq_roundMant (s : Bool) (m : Nat) (e : Int) :
    roundExact s m e =
      if m = 0 then zeroBits s
      else if roundMant m e (quantum ((Nat.log2 m : Int) + e)) = 2 ^ 53 then
        pack s (2 ^ 52) (quantum ((Nat.log2 m : Int) + e) + 1)
      else pack s (roundMant m e (quantum ((Nat.log2 m : Int) + e)))
        (quantum ((Nat.log2 m : Int) + e)) := rfl

theorem roundMant_mul_pow (m : Nat) (e q : Int) (j : Nat) :
    roundMant (m * 2 ^ j) (e - j) q = roundMant m e q := by
  unfold roundMant
  by_cases h1 : q ≤ e - j
  · rw [ite_eq_left h1, ite_eq_left (by omega), Nat.mul_assoc, ← Nat.pow_add]
    congr 2; omega
  · rw [ite_eq_right h1]
    by_cases h2 : q ≤ e
    · rw [ite_eq_left h2]
      have ha : m * 2 ^ j = m * 2 ^ (e - q).toNat * 2 ^ (q - (e - j)).toNat := by
        rw [Nat.mul_assoc, ← Nat.pow_add]; congr 2; omega
      rw [ha]
      exact shiftRightRNE_mul_pow_self _ _
    · rw [ite_eq_right h2, show (q - (e - j)).toNat = (q - e).toNat + j by omega]
      exact shiftRightRNE_mul_pow m (by omega) j

/-- Scaling the exact significand by `2^j` and the exponent by `-j` does not change the
rounded value. -/
theorem roundExact_mul_pow (s : Bool) (m : Nat) (e : Int) (j : Nat) :
    roundExact s (m * 2 ^ j) (e - j) = roundExact s m e := by
  by_cases hm : m = 0
  · subst hm; simp [roundExact]
  have hm' : m * 2 ^ j ≠ 0 := Nat.mul_ne_zero hm (by have := Nat.two_pow_pos j; omega)
  rw [roundExact_eq_roundMant, roundExact_eq_roundMant, ite_eq_right hm', ite_eq_right hm,
    log2_mul_pow hm]
  have hq : (((Nat.log2 m + j : Nat) : Int) + (e - j)) = (Nat.log2 m : Int) + e := by
    push_cast; omega
  rw [hq, roundMant_mul_pow]

/-- The rounded significand of a normalized `N` (leading bit `P ≥ 52`) lies in
`[2^52, 2^53]`. -/
theorem shiftRightRNE_normal_bounds {N P : Nat} (hP : 52 ≤ P) (h1 : 2 ^ P ≤ N)
    (h2 : N < 2 ^ (P + 1)) :
    2 ^ 52 ≤ shiftRightRNE N (P - 52) ∧ shiftRightRNE N (P - 52) ≤ 2 ^ 53 := by
  have hp : 2 ^ P = 2 ^ 52 * 2 ^ (P - 52) := by rw [← Nat.pow_add]; congr 1; omega
  have hp1 : 2 ^ (P + 1) = 2 ^ 53 * 2 ^ (P - 52) := by rw [← Nat.pow_add]; congr 1; omega
  have hd := Nat.two_pow_pos (P - 52)
  have lo : 2 ^ 52 ≤ N / 2 ^ (P - 52) := (Nat.le_div_iff_mul_le hd).2 (hp ▸ h1)
  have hi : N / 2 ^ (P - 52) < 2 ^ 53 := (Nat.div_lt_iff_lt_mul hd).2 (hp1 ▸ h2)
  have := shiftRightRNE_ge N (P - 52)
  have := shiftRightRNE_le N (P - 52)
  omega

/-- Rounding a normalized significand into a normal binade. `N` has its leading bit at
`P ≥ 52`, and the result exponent `e + P` is at least `-1022` (`1 ≤ e + P + 1023`, the
biased exponent `B`). Then the result is `(B - 1)·2^52 + r` with
`r = shiftRightRNE N (P - 52) ∈ [2^52, 2^53]` (so a rounding carry `r = 2^53` rolls into
the exponent field), under the sign bit; or `±∞` when that sum reaches the
exponent field `2047`. -/
theorem roundExact_normal (s : Bool) {N P : Nat} (e : Int) (hP : 52 ≤ P) (h1 : 2 ^ P ≤ N)
    (h2 : N < 2 ^ (P + 1)) (hB : 1 ≤ e + P + 1023) :
    roundExact s N e =
      if 2047 * 2 ^ 52 ≤ (e + P + 1022).toNat * 2 ^ 52 + shiftRightRNE N (P - 52) then
        infBits s
      else BitVec.ofNat 64 (signBit s + ((e + P + 1022).toNat * 2 ^ 52 +
        shiftRightRNE N (P - 52))) := by
  have hN : N ≠ 0 := by have := Nat.two_pow_pos P; omega
  have hlog := log2_eq_of_bounds h1 h2
  have hq : quantum ((Nat.log2 N : Int) + e) = P + e - 52 := by
    rw [hlog]; unfold quantum; omega
  have hm : roundMant N e (P + e - 52) = shiftRightRNE N (P - 52) := by
    unfold roundMant
    by_cases hP' : P = 52
    · subst hP'
      rw [ite_eq_left (show ((52 : Nat) : Int) + e - 52 ≤ e by omega),
        show (e - ((52 : Nat) + e - 52)).toNat = 0 by omega, Nat.sub_self, shiftRightRNE_zero]
      simp
    · rw [ite_eq_right (by omega)]; congr 1; omega
  obtain ⟨lo, hi⟩ := shiftRightRNE_normal_bounds hP h1 h2
  rw [roundExact_eq_roundMant, ite_eq_right hN, hq, hm]
  generalize shiftRightRNE N (P - 52) = r at lo hi ⊢
  generalize hBn : (e + P + 1022).toNat = Bn
  have hBn' : (Bn : Int) = e + P + 1022 := by omega
  simp only [Nat.reducePow] at lo hi ⊢
  unfold pack
  by_cases hc : r = 9007199254740992
  · subst hc
    simp only [Nat.reducePow, ↓reduceIte, Nat.lt_irrefl]
    by_cases ho : (2047 : Int) ≤ P + e - 52 + 1 + 1075
    · have h' : 2047 * 4503599627370496 ≤ Bn * 4503599627370496 + 9007199254740992 := by omega
      simp only [ho, h', ↓reduceIte]
    · have h' : ¬ 2047 * 4503599627370496 ≤ Bn * 4503599627370496 + 9007199254740992 := by
        omega
      simp only [ho, h', ↓reduceIte]
      exact congrArg (BitVec.ofNat 64) (by omega)
  · have hl : ¬ r < 4503599627370496 := by omega
    simp only [hc, hl, Nat.reducePow, ↓reduceIte]
    by_cases ho : (2047 : Int) ≤ P + e - 52 + 1075
    · have h' : 2047 * 4503599627370496 ≤ Bn * 4503599627370496 + r := by omega
      simp only [ho, h', ↓reduceIte]
    · have h' : ¬ 2047 * 4503599627370496 ≤ Bn * 4503599627370496 + r := by omega
      simp only [ho, h', ↓reduceIte]
      exact congrArg (BitVec.ofNat 64) (by omega)

end Ieee754.Binary64
