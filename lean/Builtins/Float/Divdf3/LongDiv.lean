import Builtins.Float.Divdf3.Impl

/-!
# `__divdf3`, layer 2: the long division (proved)

`longDiv_eq`: for a denominator `D ∈ [2^52, 2^53)` and a numerator `N ∈ [D, 2D)`, the
transcription's `quotient N D` and `remainder N D` (`Builtins/Float/Divdf3/Impl.lean`)
are `⌊N·2^54 / D⌋` and `N·2^54 mod D`. This formalizes the argument in the comment of
`src/float/divdf3.rs`, in `Nat`:

* `d = ⌊D / 2^21⌋ + 1` and `U = d·2^21`, so `D < U ≤ D + 2^21`.
* Step 1: `q1 = ⌊N·2^8 / d⌋`, so `q1·U ≤ N·2^29 < (q1 + 1)·U`, hence `q1 < 2^30` and
  `r1 = N·2^29 - q1·D ∈ [0, q1·(U - D) + U) ⊂ [0, 2^54)`: the wrapping subtraction is
  exact (`sub_ofNat_eq`).
* Step 2: `q2 = ⌊r1·2^4 / d⌋ < 2^27`, so `q2·U ≤ r1·2^25 < (q2 + 1)·U` and
  `remainder0 = r1·2^25 - q2·D ∈ [0, q2·(U - D) + U) ⊂ [0, 2D)`, again exact.
* `N·2^54 = (q1·2^25 + q2)·D + remainder0` with `remainder0 < 2D`, so one conditional
  subtraction of `D` gives the quotient and remainder (`Nat.div_mod_unique`).

The products `q1·d`, `q1·D`, `q2·d`, `q2·D` are named and related by explicit
`Nat.mul_*` facts, so that every remaining step is linear (`omega`).
-/

namespace Builtins.Float.Divdf3

/-- A wrapping subtraction is exact when the true difference is a small `Nat`. -/
theorem sub_ofNat_eq {x y : BitVec 64} {z : Nat} (h : x.toNat = (y.toNat + z) % 2 ^ 64)
    (hz : z < 2 ^ 64) : (x - y).toNat = z := by
  have := y.isLt
  rw [BitVec.toNat_sub, h]
  omega

/-- `⌊x / d⌋·d ≤ x < ⌊x / d⌋·d + d`. -/
theorem div_bounds (x : Nat) {d : Nat} (hd : 0 < d) : x / d * d ≤ x ∧ x < x / d * d + d := by
  have h1 := Nat.div_add_mod x d
  have h2 := Nat.mod_lt x hd
  rw [Nat.mul_comm] at h1
  omega

/-- Quotient and remainder from `x = q·d + r`, `r < d`. -/
theorem divmod_of_eq {x d q r : Nat} (h : x = q * d + r) (hr : r < d) :
    x / d = q ∧ x % d = r := by
  subst h
  constructor
  · rw [Nat.mul_comm, Nat.mul_add_div (by omega), Nat.div_eq_of_lt hr, Nat.add_zero]
  · rw [Nat.mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt hr]

/-- The long division of `__divdf3`: `quotient N D = ⌊N·2^54 / D⌋` and
`remainder N D = N·2^54 mod D` for `D ∈ [2^52, 2^53)` and `N ∈ [D, 2D)`. -/
theorem longDiv_eq (N D : BitVec 64) (hD1 : 2 ^ 52 ≤ D.toNat) (hD2 : D.toNat < 2 ^ 53)
    (hN1 : D.toNat ≤ N.toNat) (hN2 : N.toNat < 2 * D.toNat) :
    (quotient N D).toNat = N.toNat * 2 ^ 54 / D.toNat ∧
      (remainder N D).toNat = N.toNat * 2 ^ 54 % D.toNat := by
  generalize hn : N.toNat = n at hN1 hN2
  generalize hd0 : D.toNat = d0 at hD1 hD2 hN1 hN2
  simp only [Nat.reducePow] at hD1 hD2
  -- the rounded-up divisor
  have hdv : (divisor32 D).toNat = d0 / 2 ^ 21 + 1 := by
    unfold divisor32
    rw [BitVec.toNat_add, BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow, hd0]
    simp only [BitVec.toNat_ofNat, Nat.reducePow]; omega
  generalize hd : d0 / 2 ^ 21 + 1 = d at hdv
  have hdd := Nat.div_add_mod d0 (2 ^ 21)
  have hdm : d0 % 2 ^ 21 < 2 ^ 21 := Nat.mod_lt _ (by decide)
  simp only [Nat.reducePow] at hdd hdm hd
  have hdpos : 2147483648 < d := by omega
  have hdpos' : 0 < d := by omega
  -- step 1
  have hN8 : (N <<< 8).toNat = n * 256 := by
    rw [BitVec.toNat_shiftLeft, Nat.shiftLeft_eq, hn]; simp only [Nat.reducePow]; omega
  have hq1 : (q1 N D).toNat = n * 256 / d := by
    unfold q1; rw [BitVec.toNat_udiv, hN8, hdv]
  obtain ⟨a, ha⟩ : ∃ a, n * 256 / d = a := ⟨_, rfl⟩
  rw [ha] at hq1
  obtain ⟨ha1, ha2⟩ := div_bounds (n * 256) hdpos'
  rw [ha] at ha1 ha2
  have ha30 : a < 2 ^ 30 := by
    apply Nat.lt_of_mul_lt_mul_right (a := d)
    simp only [Nat.reducePow]; omega
  simp only [Nat.reducePow] at ha30
  -- `a·D + a·(U - D) = a·d·2^21`, `a·(U - D) ≤ a·2^21`
  have hX : a * d0 + a * (d * 2097152 - d0) = a * d * 2097152 := by
    rw [← Nat.mul_add, Nat.mul_assoc, show d0 + (d * 2097152 - d0) = d * 2097152 by omega]
  have hXd : a * (d * 2097152 - d0) ≤ a * 2097152 :=
    Nat.mul_le_mul_left _ (by omega)
  -- r1 = N·2^29 - a·D ∈ [0, 2^54)
  obtain ⟨x1, hx1⟩ : ∃ x, n * 536870912 - a * d0 = x := ⟨_, rfl⟩
  have hx1' : x1 + a * d0 = n * 536870912 := by omega
  have hx1b : x1 < 2 ^ 54 := by simp only [Nat.reducePow]; omega
  simp only [Nat.reducePow] at hx1b
  have hr1 : (r1 N D).toNat = x1 := by
    unfold r1
    apply sub_ofNat_eq
    · rw [BitVec.toNat_shiftLeft, Nat.shiftLeft_eq, hn, BitVec.toNat_mul, hq1, hd0]
      simp only [Nat.reducePow]; omega
    · omega
  -- step 2
  have hr4 : (r1 N D <<< 4).toNat = x1 * 16 := by
    rw [BitVec.toNat_shiftLeft, Nat.shiftLeft_eq, hr1]; simp only [Nat.reducePow]; omega
  have hq2 : (q2 N D).toNat = x1 * 16 / d := by
    unfold q2; rw [BitVec.toNat_udiv, hr4, hdv]
  obtain ⟨b, hb⟩ : ∃ b, x1 * 16 / d = b := ⟨_, rfl⟩
  rw [hb] at hq2
  obtain ⟨hb1, hb2⟩ := div_bounds (x1 * 16) hdpos'
  rw [hb] at hb1 hb2
  have hb27 : b < 2 ^ 27 := by
    apply Nat.lt_of_mul_lt_mul_right (a := d)
    simp only [Nat.reducePow]; omega
  simp only [Nat.reducePow] at hb27
  have hY : b * d0 + b * (d * 2097152 - d0) = b * d * 2097152 := by
    rw [← Nat.mul_add, Nat.mul_assoc, show d0 + (d * 2097152 - d0) = d * 2097152 by omega]
  have hYd : b * (d * 2097152 - d0) ≤ b * 2097152 :=
    Nat.mul_le_mul_left _ (by omega)
  -- remainder0 = r1·2^25 - b·D ∈ [0, 2D)
  obtain ⟨y, hy⟩ : ∃ y, x1 * 33554432 - b * d0 = y := ⟨_, rfl⟩
  have hy' : y + b * d0 = x1 * 33554432 := by omega
  have hyb : y < 2 * d0 := by omega
  have hrem0 : (remainder0 N D).toNat = y := by
    unfold remainder0
    apply sub_ofNat_eq
    · rw [BitVec.toNat_shiftLeft, Nat.shiftLeft_eq, hr1, BitVec.toNat_mul, hq2, hd0]
      simp only [Nat.reducePow]; omega
    · omega
  -- `N·2^54 = (a·2^25 + b)·D + y`
  have hexp : ∀ c : Nat, (a * 33554432 + b + c) * d0 = a * d0 * 33554432 + b * d0 + c * d0 := by
    intro c; simp only [Nat.add_mul, Nat.mul_right_comm a 33554432 d0]
  have hid : n * 18014398509481984 = a * d0 * 33554432 + b * d0 + y := by omega
  have hq1s : (q1 N D <<< 25).toNat = a * 33554432 := by
    rw [BitVec.toNat_shiftLeft, Nat.shiftLeft_eq, hq1]; simp only [Nat.reducePow]; omega
  have hle : D ≤ remainder0 N D ↔ d0 ≤ y := by rw [BitVec.le_def, hd0, hrem0]
  simp only [Nat.reducePow]
  unfold quotient remainder remainderCarry
  by_cases hc : d0 ≤ y
  · simp only [hle.2 hc, ↓reduceIte]
    rw [BitVec.toNat_add, BitVec.toNat_add, hq2, hq1s, BitVec.toNat_sub, hrem0, hd0]
    simp only [BitVec.toNat_ofNat, Nat.reducePow, Nat.reduceMod]
    have := divmod_of_eq (x := n * 18014398509481984) (d := d0)
      (q := a * 33554432 + b + 1) (r := y - d0) (by have := hexp 1; omega) (by omega)
    omega
  · simp only [mt hle.1 hc, ↓reduceIte]
    rw [BitVec.toNat_add, BitVec.toNat_add, hq2, hq1s, BitVec.toNat_sub, hrem0]
    simp only [BitVec.toNat_ofNat, Nat.reducePow, Nat.reduceMod]
    have := divmod_of_eq (x := n * 18014398509481984) (d := d0)
      (q := a * 33554432 + b + 0) (r := y) (by have := hexp 0; omega) (by omega)
    omega

end Builtins.Float.Divdf3
