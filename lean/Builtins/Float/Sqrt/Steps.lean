/-!
# `sqrt`, `sqrtf`: the Newton steps never divide by zero

The bytecode of both builtins runs the seed `y0 = h / (3·2^26) + 3·2^24` and three Newton
steps `y ↦ (y + h / y) >>> 1` on any 64-bit `h`; these bounds (no wrap-around, divisors
at least `3·2^22`) hold for every `h`, so the layer-1 proofs need no fact about `h` to rule
out a `udiv` by zero.
-/

namespace Builtins.Float

/-- A step `y + h / y` from `c ≤ y` (`c > 0`) does not wrap and stays at least `c`. -/
theorem sqrt_step_bounds (h y : BitVec 64) (c C : Nat) (hc : 0 < c) (hy : c ≤ y.toNat)
    (hY : y.toNat ≤ C) (hb : C + 2 ^ 64 / c < 2 ^ 64) :
    (y + h / y).toNat = y.toNat + h.toNat / y.toNat ∧ c ≤ (y + h / y).toNat ∧
      (y + h / y).toNat ≤ C + 2 ^ 64 / c := by
  have h1 : h.toNat / y.toNat ≤ h.toNat / c := Nat.div_le_div_left hy hc
  have h2 : h.toNat / c ≤ 2 ^ 64 / c := Nat.div_le_div_right (Nat.le_of_lt h.isLt)
  have e : (y + h / y).toNat = y.toNat + h.toNat / y.toNat := by
    rw [BitVec.toNat_add, BitVec.toNat_udiv, Nat.mod_eq_of_lt (by omega)]
  refine ⟨e, ?_, ?_⟩ <;> rw [e]
  · exact Nat.le_trans hy (Nat.le_add_right _ _)
  · exact Nat.add_le_add hY (Nat.le_trans h1 h2)

/-- The seed `h / (3·2^26) + 3·2^24`. -/
theorem sqrt_seed_bounds (h : BitVec 64) :
    50331648 ≤ (h / 201326592#64 + 50331648#64).toNat ∧
      (h / 201326592#64 + 50331648#64).toNat ≤ 91676300629 := by
  have h2 : h.toNat / 201326592 ≤ 2 ^ 64 / 201326592 := Nat.div_le_div_right (Nat.le_of_lt h.isLt)
  rw [BitVec.toNat_add, BitVec.toNat_udiv]
  simp only [BitVec.toNat_ofNat, Nat.reducePow, Nat.reduceMod]
  rw [Nat.mod_eq_of_lt (by omega)]
  omega

theorem sqrt_half_bounds (x : BitVec 64) (c C : Nat) (h1 : c ≤ x.toNat) (h2 : x.toNat ≤ C) :
    c / 2 ≤ (x >>> 1).toNat ∧ (x >>> 1).toNat ≤ C / 2 := by
  rw [BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow]
  exact ⟨Nat.div_le_div_right h1, Nat.div_le_div_right h2⟩

/-- The first Newton step's value. -/
theorem sqrt_y1_bounds (h : BitVec 64) :
    let y0 := h / 201326592#64 + 50331648#64
    25165824 ≤ ((y0 + h / y0) >>> 1).toNat ∧ ((y0 + h / y0) >>> 1).toNat ≤ 229170000000 := by
  intro y0
  have ⟨a, b⟩ := sqrt_seed_bounds h
  have ⟨_, c, d⟩ := sqrt_step_bounds h y0 50331648 91676300629 (by decide) a b (by decide)
  have := sqrt_half_bounds _ _ _ c d
  constructor <;> omega

theorem sqrt_y2_bounds (h : BitVec 64) :
    let y0 := h / 201326592#64 + 50331648#64
    let y1 := (y0 + h / y0) >>> 1
    12582912 ≤ ((y1 + h / y1) >>> 1).toNat ∧ ((y1 + h / y1) >>> 1).toNat ≤ 1000000000000 := by
  intro y0 y1
  have ⟨a, b⟩ := sqrt_y1_bounds h
  have ⟨_, c, d⟩ := sqrt_step_bounds h y1 25165824 229170000000 (by decide) a b (by decide)
  have := sqrt_half_bounds _ _ _ c d
  constructor <;> omega

/-- `t = y2 + h / y2`, before the last halving. -/
theorem sqrt_t_bounds (h : BitVec 64) :
    let y0 := h / 201326592#64 + 50331648#64
    let y1 := (y0 + h / y0) >>> 1
    let y2 := (y1 + h / y1) >>> 1
    12582912 ≤ (y2 + h / y2).toNat ∧ (y2 + h / y2).toNat ≤ 3000000000000 := by
  intro y0 y1 y2
  have ⟨a, b⟩ := sqrt_y2_bounds h
  have ⟨_, c, d⟩ := sqrt_step_bounds h y2 12582912 1000000000000 (by decide) a b (by decide)
  constructor <;> omega

theorem sqrt_and_even (t : BitVec 64) :
    (t &&& 0xfffffffffffffffe#64).toNat = t.toNat / 2 * 2 := by
  have : t &&& 0xfffffffffffffffe#64 = (t >>> 1) <<< 1 := by
    ext i hi
    simp only [BitVec.getElem_and, BitVec.getElem_shiftLeft, BitVec.getElem_ushiftRight]
    by_cases h0 : i = 0
    · subst h0; simp
    · have key : ∀ j : Fin 64, j.val ≠ 0 → Nat.testBit 0xfffffffffffffffe j.val = true := by
        decide
      have : (0xfffffffffffffffe#64)[i] = true := by
        rw [BitVec.getElem_eq_testBit_toNat]
        exact key ⟨i, hi⟩ h0
      simp only [this]
      simp [show 1 + (i - 1) = i by omega, hi]
      intro _; exact h0
  rw [this, BitVec.toNat_shiftLeft, BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow,
    Nat.shiftLeft_eq]
  have := t.isLt
  rw [Nat.mod_eq_of_lt (by omega)]

theorem sqrt_y0_ne (h : BitVec 64) : ¬ (h / 201326592#64 + 50331648#64 = 0#64) := by
  intro e; have := (sqrt_seed_bounds h).1; rw [e] at this; simp at this

theorem sqrt_y1_ne (h : BitVec 64) :
    ¬ ((h / 201326592#64 + 50331648#64 + h / (h / 201326592#64 + 50331648#64)) >>> 1 = 0#64) := by
  intro e; have := (sqrt_y1_bounds h).1; rw [e] at this; simp at this

theorem sqrt_y2_ne (h : BitVec 64) :
    ¬ (((h / 201326592#64 + 50331648#64 + h / (h / 201326592#64 + 50331648#64)) >>> 1 +
        h / ((h / 201326592#64 + 50331648#64 + h / (h / 201326592#64 + 50331648#64)) >>> 1)) >>> 1
        = 0#64) := by
  intro e; have := (sqrt_y2_bounds h).1; rw [e] at this; simp at this

theorem sqrt_den_ne (h : BitVec 64) :
    ¬ (((h / 201326592#64 + 50331648#64 + h / (h / 201326592#64 + 50331648#64)) >>> 1 +
          h / ((h / 201326592#64 + 50331648#64 + h / (h / 201326592#64 + 50331648#64)) >>> 1)) >>> 1 +
        h / (((h / 201326592#64 + 50331648#64 + h / (h / 201326592#64 + 50331648#64)) >>> 1 +
          h / ((h / 201326592#64 + 50331648#64 + h / (h / 201326592#64 + 50331648#64)) >>> 1)) >>> 1)
        &&& 0xfffffffffffffffe#64 = 0#64) := by
  intro e
  have hb := (sqrt_t_bounds h).1
  have h2 := sqrt_and_even (((h / 201326592#64 + 50331648#64 + h / (h / 201326592#64 + 50331648#64)) >>> 1 +
          h / ((h / 201326592#64 + 50331648#64 + h / (h / 201326592#64 + 50331648#64)) >>> 1)) >>> 1 +
        h / (((h / 201326592#64 + 50331648#64 + h / (h / 201326592#64 + 50331648#64)) >>> 1 +
          h / ((h / 201326592#64 + 50331648#64 + h / (h / 201326592#64 + 50331648#64)) >>> 1)) >>> 1))
  generalize ((h / 201326592#64 + 50331648#64 + h / (h / 201326592#64 + 50331648#64)) >>> 1 +
          h / ((h / 201326592#64 + 50331648#64 + h / (h / 201326592#64 + 50331648#64)) >>> 1)) >>> 1 +
        h / (((h / 201326592#64 + 50331648#64 + h / (h / 201326592#64 + 50331648#64)) >>> 1 +
          h / ((h / 201326592#64 + 50331648#64 + h / (h / 201326592#64 + 50331648#64)) >>> 1)) >>> 1) = t at *
  rw [e] at h2
  simp only [BitVec.toNat_ofNat, Nat.zero_mod] at h2
  omega

end Builtins.Float
