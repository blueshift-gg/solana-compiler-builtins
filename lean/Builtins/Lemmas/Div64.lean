/-!
# Division lemmas for u128 division on 64-bit words

Hand-proved `Nat` facts behind the bytecode of `__udivti3` and `__umodti3`
(`src/int/udivmod128.rs`). Every proof is kernel-checked (`propext`,
`Classical.choice`, `Quot.sound` only): no `bv_decide`, no `native_decide`.
`omega` decides the linear parts; each product of two variables is an atom for it,
so the proofs below name the products they need and state the few nonlinear facts
about them explicitly (or let `grind`'s ring normalization find them).

## Contents

* Quotient characterization: `div_eq_of_bounds`, `mod_eq_of_bounds`,
  `div_add_mul_div` (a division by digits).
* Knuth's algorithm D, one 32-bit digit of a 2-digit divisor
  `v = vn1·2^32 + vn0` with `2^31 ≤ vn1` (`divlu_norm`'s correction loops):
  * `knuth_hat_ge`: the estimate `ut / vn1` is never below the digit;
  * `knuth_hat_le`: it is at most 2 above (so at most 2 corrections), and at most
    `2^32 + 1`;
  * `knuth_test_gt`, `knuth_big_gt`: the loop test (`q ≥ 2^32` or
    `q·vn0 > rhat·2^32 + un`) implies the estimate is still too high;
  * `knuth_test_le`, `knuth_break_le`: leaving the loop (test false, or `rhat ≥ 2^32`)
    means the estimate is no longer too high.
* `q33_est`: the 33-bit path's estimate `nt / (dt + 1)` from the top 64 bits
  `nt = N / W`, `dt = D / W` (`2^31 ≤ dt`) is below the quotient by at most 4, so at
  most 4 corrections; `q33_est_max` the `dt = 2^64 - 1` case (estimate 0).
* `qu64_est`: the 64-bit path's estimate `(q1 >> (63 - s)) - 1` (Hacker's Delight
  9-5) is the quotient or one below.
* Normalization: `div_mul_pow_cancel`, the 128-bit shift `top64` facts.
-/

namespace Builtins.Div64

/-! ## Quotients -/

/-- The quotient from its defining bounds. -/
theorem div_eq_of_bounds {q N D : Nat} (h1 : q * D ≤ N) (h2 : N < q * D + D) : N / D = q :=
  Nat.div_eq_of_lt_le h1 (by rw [Nat.succ_mul]; exact h2)

theorem mod_eq_of_bounds {q N D : Nat} (h1 : q * D ≤ N) (h2 : N < q * D + D) :
    N % D = N - q * D := by
  have := Nat.div_add_mod N D
  rw [div_eq_of_bounds h1 h2, Nat.mul_comm] at this
  omega

/-- Long division by one digit: the quotient of `a·B + b` is `a / v` digits of `B`
plus the quotient of the next partial remainder. -/
theorem div_add_mul_div (a b v B : Nat) (hv : 0 < v) :
    (a * B + b) / v = a / v * B + (a % v * B + b) / v := by
  have e : a * B + b = a % v * B + b + a / v * B * v := by
    have := Nat.div_add_mod a v
    have e2 : a * B = (v * (a / v) + a % v) * B := by rw [this]
    rw [e2, Nat.add_mul, Nat.mul_comm v, Nat.mul_assoc, Nat.mul_comm v B, ← Nat.mul_assoc]
    omega
  rw [e, Nat.add_mul_div_right _ _ hv, Nat.add_comm]

theorem mod_add_mul_mod (a b v B : Nat) :
    (a * B + b) % v = (a % v * B + b) % v := by
  conv => lhs; rw [← Nat.div_add_mod a v]
  rw [Nat.add_mul, Nat.mul_assoc, Nat.add_assoc, Nat.mul_add_mod]

/-- The quotient is unchanged when both operands are scaled. -/
theorem div_mul_pow_cancel (x y P : Nat) (hP : 0 < P) : x * P / (y * P) = x / y :=
  Nat.mul_div_mul_right x y hP

/-! ## Knuth's algorithm D: one digit -/

section Knuth

variable {ut un vn1 vn0 q rhat : Nat}

/-- The digit estimate `ut / vn1` is never below the true digit. -/
theorem knuth_hat_ge (hvn1 : 0 < vn1) (hun : un < 2 ^ 32) :
    (ut * 2 ^ 32 + un) / (vn1 * 2 ^ 32 + vn0) ≤ ut / vn1 := by
  generalize hqt : (ut * 2 ^ 32 + un) / (vn1 * 2 ^ 32 + vn0) = qt
  have h1 : qt * (vn1 * 2 ^ 32 + vn0) ≤ ut * 2 ^ 32 + un := by
    rw [← hqt]; exact Nat.div_mul_le_self _ _
  have h2 : qt * (vn1 * 2 ^ 32 + vn0) = qt * vn1 * 2 ^ 32 + qt * vn0 := by
    rw [Nat.mul_add, Nat.mul_assoc]
  rw [Nat.le_div_iff_mul_le hvn1]
  omega

/-- The estimate exceeds the digit by at most 2 (the divisor is normalized). -/
theorem knuth_hat_le (hvn1 : 2 ^ 31 ≤ vn1) (hvn0 : vn0 < 2 ^ 32)
    (hut : ut < vn1 * 2 ^ 32 + vn0) :
    ut / vn1 ≤ (ut * 2 ^ 32 + un) / (vn1 * 2 ^ 32 + vn0) + 2 := by
  have hv : 0 < vn1 := by omega
  generalize hq : ut / vn1 = qh
  generalize hqt : (ut * 2 ^ 32 + un) / (vn1 * 2 ^ 32 + vn0) = qt
  have hqv : qh * vn1 ≤ ut := by rw [← hq]; exact Nat.div_mul_le_self _ _
  by_cases h2 : qh ≤ 2
  · omega
  · -- `qh ≤ 2^32 + 1`, so `(qh - 2)·vn0 < 2^64`.
    have hqb : qh < 2 ^ 32 + 2 := by
      rw [← hq, Nat.div_lt_iff_lt_mul hv]
      have : vn1 * 2 ^ 32 + vn0 ≤ (2 ^ 32 + 2) * vn1 := by
        rw [Nat.add_mul]; omega
      omega
    have hb : (qh - 2) * vn0 ≤ (2 ^ 32 - 1) * (2 ^ 32 - 1) :=
      Nat.mul_le_mul (by omega) (by omega)
    have hs : (qh - 2) * vn1 + 2 * vn1 = qh * vn1 := by
      rw [← Nat.add_mul]; congr 1; omega
    have hle : (qh - 2) * (vn1 * 2 ^ 32 + vn0) ≤ ut * 2 ^ 32 + un := by
      rw [Nat.mul_add, ← Nat.mul_assoc]
      omega
    have := (Nat.le_div_iff_mul_le (by omega : 0 < vn1 * 2 ^ 32 + vn0)).mpr hle
    rw [hqt] at this
    omega

/-- The estimate is at most `2^32 + 1`. -/
theorem knuth_hat_lt (hvn1 : 2 ^ 31 ≤ vn1) (hvn0 : vn0 < 2 ^ 32)
    (hut : ut < vn1 * 2 ^ 32 + vn0) : ut / vn1 < 2 ^ 32 + 2 := by
  have hv : 0 < vn1 := by omega
  rw [Nat.div_lt_iff_lt_mul hv]
  have : vn1 * 2 ^ 32 + vn0 ≤ (2 ^ 32 + 2) * vn1 := by rw [Nat.add_mul]; omega
  omega

/-- The digit is below `2^32` (the partial remainder is below the divisor). -/
theorem knuth_digit_lt (hut : ut < vn1 * 2 ^ 32 + vn0) (hun : un < 2 ^ 32) :
    (ut * 2 ^ 32 + un) / (vn1 * 2 ^ 32 + vn0) < 2 ^ 32 := by
  rw [Nat.div_lt_iff_lt_mul (by omega)]
  have : (ut + 1) * 2 ^ 32 ≤ (vn1 * 2 ^ 32 + vn0) * 2 ^ 32 := Nat.mul_le_mul_right _ hut
  rw [Nat.add_mul] at this
  omega

/-- The loop test `q·vn0 > rhat·2^32 + un` (with `rhat = ut - q·vn1`): `q` is too
high. -/
theorem knuth_test_gt (h : rhat + q * vn1 = ut) (ht : rhat * 2 ^ 32 + un < q * vn0) :
    (ut * 2 ^ 32 + un) / (vn1 * 2 ^ 32 + vn0) < q := by
  have hv : 0 < vn1 * 2 ^ 32 + vn0 := by
    rcases Nat.eq_zero_or_pos vn0 with h0 | h0
    · subst h0; rw [Nat.mul_zero] at ht; omega
    · omega
  rw [Nat.div_lt_iff_lt_mul hv]
  have e : q * (vn1 * 2 ^ 32 + vn0) = q * vn1 * 2 ^ 32 + q * vn0 := by
    rw [Nat.mul_add, Nat.mul_assoc]
  rw [e]
  grind

/-- An estimate of at least `2^32` is too high. -/
theorem knuth_big_gt (hut : ut < vn1 * 2 ^ 32 + vn0) (hun : un < 2 ^ 32) (hq : 2 ^ 32 ≤ q) :
    (ut * 2 ^ 32 + un) / (vn1 * 2 ^ 32 + vn0) < q :=
  Nat.lt_of_lt_of_le (knuth_digit_lt hut hun) hq

/-- The loop test false: `q` is not too high. -/
theorem knuth_test_le (hv1 : 0 < vn1) (h : rhat + q * vn1 = ut)
    (ht : q * vn0 ≤ rhat * 2 ^ 32 + un) :
    q ≤ (ut * 2 ^ 32 + un) / (vn1 * 2 ^ 32 + vn0) := by
  rw [Nat.le_div_iff_mul_le (by omega)]
  have e : q * (vn1 * 2 ^ 32 + vn0) = q * vn1 * 2 ^ 32 + q * vn0 := by
    rw [Nat.mul_add, Nat.mul_assoc]
  omega

/-- The loop's `break` (`rhat ≥ 2^32`): `q` is not too high. -/
theorem knuth_break_le (hv1 : 0 < vn1) (h : rhat + q * vn1 = ut) (hr : 2 ^ 32 ≤ rhat) (hq : q ≤ 2 ^ 32 + 1)
    (hvn0 : vn0 < 2 ^ 32) : q ≤ (ut * 2 ^ 32 + un) / (vn1 * 2 ^ 32 + vn0) := by
  apply knuth_test_le hv1 h
  have : q * vn0 ≤ (2 ^ 32 + 1) * (2 ^ 32 - 1) := Nat.mul_le_mul hq (by omega)
  have : 2 ^ 32 * 2 ^ 32 ≤ rhat * 2 ^ 32 := Nat.mul_le_mul_right _ hr
  omega

end Knuth

/-! ## The 33-bit estimate -/

/-- The 33-bit path of `udivmod128`: with `nt = N / W` and `dt = D / W` the top 64
bits of the operands (shifted so that `nt`'s top bit is set) and `2^31 ≤ dt`, the
estimate `q = nt / (dt + 1)` satisfies `q·D ≤ N < (q + 5)·D`: the quotient is `q`
plus at most 4 corrections. -/
theorem q33_est {N D W nt dt : Nat} (hW : 0 < W) (hnt : nt = N / W) (hdt : dt = D / W)
    (h31 : 2 ^ 31 ≤ dt) (h64 : nt < 2 ^ 64) :
    nt / (dt + 1) * D ≤ N ∧ N < (nt / (dt + 1) + 5) * D := by
  generalize hq : nt / (dt + 1) = q
  have hq1 : q * (dt + 1) ≤ nt := by rw [← hq]; exact Nat.div_mul_le_self _ _
  have hq2 : nt < (q + 1) * (dt + 1) := by
    rw [← hq]; have := Nat.lt_mul_div_succ nt (Nat.succ_pos dt)
    rw [Nat.mul_comm] at this; exact this
  have hN1 : nt * W ≤ N := by rw [hnt]; exact Nat.div_mul_le_self _ _
  have hN2 : N < (nt + 1) * W := by
    rw [hnt]; have := Nat.lt_mul_div_succ N hW; rw [Nat.mul_comm] at this; exact this
  have hD1 : dt * W ≤ D := by rw [hdt]; exact Nat.div_mul_le_self _ _
  have hD2 : D < (dt + 1) * W := by
    rw [hdt]; have := Nat.lt_mul_div_succ D hW; rw [Nat.mul_comm] at this; exact this
  -- `q < 2^33`: `q·(dt + 1) ≤ nt < 2^64` with `dt + 1 > 2^31`.
  have hqb : q < 2 ^ 33 := by
    refine Nat.lt_of_not_le fun hc => ?_
    have : 2 ^ 33 * (2 ^ 31 + 1) ≤ q * (dt + 1) := Nat.mul_le_mul (by omega) (by omega)
    omega
  constructor
  · -- `q·D < q·(dt + 1)·W ≤ nt·W ≤ N` (or `q = 0`).
    have : q * D ≤ q * ((dt + 1) * W) := Nat.mul_le_mul_left _ (Nat.le_of_lt hD2)
    have : q * (dt + 1) * W ≤ nt * W := Nat.mul_le_mul_right _ hq1
    rw [Nat.mul_assoc] at this
    omega
  · -- `N < (nt + 1)·W ≤ (q + 1)(dt + 1)·W ≤ (q + 5)·dt·W ≤ (q + 5)·D`.
    have e1 : (nt + 1) * W ≤ (q + 1) * (dt + 1) * W := Nat.mul_le_mul_right _ hq2
    have e2 : (q + 1) * (dt + 1) ≤ (q + 5) * dt := by
      have : (q + 1) * (dt + 1) = q * dt + q + dt + 1 := by
        simp only [Nat.add_mul, Nat.mul_add, Nat.mul_one, Nat.one_mul]; omega
      have : (q + 5) * dt = q * dt + 5 * dt := by rw [Nat.add_mul]
      omega
    have e3 : (q + 1) * (dt + 1) * W ≤ (q + 5) * dt * W := Nat.mul_le_mul_right _ e2
    have e4 : (q + 5) * (dt * W) ≤ (q + 5) * D := Nat.mul_le_mul_left _ hD1
    rw [← Nat.mul_assoc] at e4
    omega

/-- The 33-bit path with `dt = 2^64 - 1` (estimate 0): `N < 5·D`. -/
theorem q33_est_max {N D W nt dt : Nat} (hW : 0 < W) (hnt : nt = N / W) (hdt : dt = D / W)
    (hmax : dt = 2 ^ 64 - 1) (h64 : nt < 2 ^ 64) : N < 5 * D := by
  have hN2 : N < (nt + 1) * W := by
    rw [hnt]; have := Nat.lt_mul_div_succ N hW; rw [Nat.mul_comm] at this; exact this
  have hD1 : dt * W ≤ D := by rw [hdt]; exact Nat.div_mul_le_self _ _
  have : (nt + 1) * W ≤ 2 ^ 64 * W := Nat.mul_le_mul_right _ (by omega)
  have : 2 ^ 64 * W ≤ 5 * (dt * W) := by
    rw [← Nat.mul_assoc]; exact Nat.mul_le_mul_right _ (by omega)
  omega


/-- `q33_est` in the form of the bytecode: the estimate `nt / ((dt + 1) mod 2^64)` (no
wrap: `dt < 2^64 - 1`) is at most the quotient. -/
theorem q33_le {N D W nt dt : Nat} (hW : 0 < W) (hnt : nt = N / W) (hdt : dt = D / W)
    (h31 : 2 ^ 31 ≤ dt) (h64 : nt < 2 ^ 64) (hdt64 : dt + 1 < 2 ^ 64) :
    nt / ((dt + 1) % 2 ^ 64) * D ≤ N := by
  rw [Nat.mod_eq_of_lt hdt64]; exact (q33_est hW hnt hdt h31 h64).1

/-- ... and at most 4 below it. -/
theorem q33_ge {N D W nt dt : Nat} (hW : 0 < W) (hnt : nt = N / W) (hdt : dt = D / W)
    (h31 : 2 ^ 31 ≤ dt) (h64 : nt < 2 ^ 64) (hdt64 : dt + 1 < 2 ^ 64) (hD : 0 < D) :
    N / D ≤ nt / ((dt + 1) % 2 ^ 64) + 4 := by
  rw [Nat.mod_eq_of_lt hdt64]
  have := (q33_est hW hnt hdt h31 h64).2
  have : N / D < nt / (dt + 1) + 5 := (Nat.div_lt_iff_lt_mul hD).mpr this
  omega

/-- With `dt = 2^64 - 1` the estimate is 0 and the quotient at most 4. -/
theorem q33_max_le {N D W nt dt : Nat} (hW : 0 < W) (hnt : nt = N / W) (hdt : dt = D / W)
    (hmax : dt = 2 ^ 64 - 1) (h64 : nt < 2 ^ 64) (hD : 0 < D) : N / D ≤ 4 := by
  have := q33_est_max hW hnt hdt hmax h64
  have : N / D < 5 := (Nat.div_lt_iff_lt_mul hD).mpr (by omega)
  omega

/-! ## The 64-bit estimate (Hacker's Delight 9-5) -/

/-- The 64-bit path of `udivmod128`. With `P = 2·H = 2^(64-s)` (`H = 2^(63-s) ≥ 1`), the
divisor's top 64 bits `V1 = D / P` (normalized: `2^63 ≤ V1`), `Q1 = (N / 2) / V1` (one
`divlu_norm` of the halved dividend) and `q0 = Q1 / H` (`q1 >> (63 - s)`):
`(q0 - 1)·D ≤ N < (q0 + 1)·D`, so `q0 - 1` (saturated) is the quotient or one below
it (Hacker's Delight 9-5). -/
theorem qu64_est {N D H V1 q0 : Nat} (hN : N < 2 ^ 128) (hH : 0 < H)
    (hV1 : V1 = D / (2 * H)) (hV63 : 2 ^ 63 ≤ V1) (hq0 : q0 = N / 2 / V1 / H) :
    (q0 - 1) * D ≤ N ∧ N < (q0 + 1) * D := by
  have hV : 0 < V1 := by omega
  have hP0 : 0 < 2 * H := by omega
  generalize hQ : N / 2 / V1 = Q1 at hq0
  have hD1 : V1 * (2 * H) ≤ D := by rw [hV1]; exact Nat.div_mul_le_self _ _
  have hD2 : D < (V1 + 1) * (2 * H) := by
    rw [hV1]; have := Nat.lt_mul_div_succ D hP0; rw [Nat.mul_comm] at this; exact this
  have hQ1 : Q1 * V1 ≤ N / 2 := by rw [← hQ]; exact Nat.div_mul_le_self _ _
  have hQ2 : N / 2 < (Q1 + 1) * V1 := by
    rw [← hQ]; have := Nat.lt_mul_div_succ (N / 2) hV; rw [Nat.mul_comm] at this; exact this
  have hq1 : q0 * H ≤ Q1 := by rw [hq0]; exact Nat.div_mul_le_self _ _
  have hq2 : Q1 < (q0 + 1) * H := by
    rw [hq0]; have := Nat.lt_mul_div_succ Q1 hH; rw [Nat.mul_comm] at this; exact this
  -- Name the products (`omega` atoms).
  generalize hA : q0 * V1 * (2 * H) = A
  have hlow : A ≤ N := by
    have a : q0 * H * V1 ≤ Q1 * V1 := Nat.mul_le_mul_right _ hq1
    have b : A = q0 * H * V1 * 2 := by rw [← hA]; grind
    omega
  constructor
  · -- `(q0 - 1)·D ≤ (q0 - 1)·V1·P + (q0 - 1)·(P - 1) ≤ q0·V1·P`.
    rcases Nat.eq_zero_or_pos q0 with h0 | hpos
    · simp [h0]
    have e1 : (q0 - 1) * D ≤ (q0 - 1) * (V1 * (2 * H) + (2 * H - 1)) :=
      Nat.mul_le_mul_left _ (by
        have : (V1 + 1) * (2 * H) = V1 * (2 * H) + 2 * H := by rw [Nat.add_mul, Nat.one_mul]
        omega)
    have e2 : (q0 - 1) * (V1 * (2 * H) + (2 * H - 1)) =
        (q0 - 1) * V1 * (2 * H) + (q0 - 1) * (2 * H - 1) := by
      rw [Nat.mul_add, Nat.mul_assoc]
    have e3 : (q0 - 1) * V1 * (2 * H) + V1 * (2 * H) = A := by
      rw [← hA, ← Nat.add_mul, ← Nat.succ_mul]; congr 2; omega
    -- `q0·2H < 2^65` from `q0·V1·2H ≤ N < 2^128`, `V1 ≥ 2^63`.
    have hqP : q0 * (2 * H) < 2 ^ 65 := by
      refine Nat.lt_of_not_le fun hc => ?_
      have : 2 ^ 65 * 2 ^ 63 ≤ q0 * (2 * H) * V1 := Nat.mul_le_mul hc hV63
      have : q0 * (2 * H) * V1 = A := by rw [← hA]; grind
      omega
    have e4 : (q0 - 1) * (2 * H - 1) ≤ V1 * (2 * H) := by
      rcases Nat.lt_or_ge H 2 with hH2 | hH2
      · have h1 : H = 1 := by omega
        subst h1
        have : 2 ^ 63 * 2 ≤ V1 * 2 := Nat.mul_le_mul_right _ hV63
        omega
      · have : (q0 - 1) * (2 * H - 1) ≤ q0 * (2 * H) := Nat.mul_le_mul (by omega) (by omega)
        have : 2 ^ 63 * 4 ≤ V1 * (2 * H) := Nat.mul_le_mul hV63 (by omega)
        omega
    omega
  · -- `N < 2·(Q1 + 1)·V1 ≤ (q0 + 1)·2H·V1 ≤ (q0 + 1)·D`.
    have a : N < (Q1 + 1) * V1 * 2 := by omega
    have b : (Q1 + 1) * V1 ≤ (q0 + 1) * H * V1 := Nat.mul_le_mul_right _ (by omega)
    have c : (q0 + 1) * H * V1 * 2 = (q0 + 1) * (V1 * (2 * H)) := by grind
    have d : (q0 + 1) * (V1 * (2 * H)) ≤ (q0 + 1) * D := Nat.mul_le_mul_left _ hD1
    omega

end Builtins.Div64
