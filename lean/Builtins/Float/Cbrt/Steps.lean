import Builtins.Float.Cbrt.Impl
import Builtins.Float.Cbrt.Math

/-!
# `cbrt`: the bytecode's first two stages in numbers

On `2^52 ≤ w < 2^55`, with `v = w >> 13` in `[2^39, 2^42)`:

* `cbrt64_newton`: the seed and three Newton steps (`cbrtNewton`) are `cbrtY3 v`
  (`Builtins/Float/CbrtMath.lean`), every iterate in `[2^13, 2^16)`: no product or sum wraps
  around, the divisions by 3 (multiplications by `0xaaaaaaab`, shifted down by 33) are exact
  on operands below `2^32` (`cbrt64_div3`), and no divisor is zero (`cbrt64_divs_ne`);
* `cbrt64_A`: the step at full width (`cbrtZ`) is `⌊∛(w·2^20)⌋` or one more (`cbrt_final`),
  and `cbrtA1` takes the excess off by the sign of `w·2^20 - z³`, exact mod `2^64`: `A` is
  `⌊∛(w·2^20)⌋`, in `[2^24, 2^25)`, and `R = w·2^20 - A³` is the remainder;
* `cbrt64_P`: `P = (R / A + 3A² - 4) >> 17` (no wrap-around), nonzero.
-/

namespace Builtins.Float

open Ieee754.Binary64 (icbrt)

-- `omega` needs a deep recursion on the large coefficients here.
set_option maxRecDepth 1000000

/-- The multiplication by `0xaaaaaaab`, shifted down by 33, divides by 3 below `2^32`. -/
theorem cbrt64_div3 (y : BitVec 64) (h : y.toNat < 4294967296) :
    (cbrtDiv3 y).toNat = y.toNat / 3 := by
  unfold cbrtDiv3
  rw [BitVec.toNat_ushiftRight, BitVec.toNat_mul, Nat.shiftRight_eq_div_pow]
  simp only [BitVec.toNat_ofNat, Nat.reducePow, Nat.reduceMod]
  rw [Nat.mod_eq_of_lt (by omega)]
  omega

/-- A step `(2y + v / y²) / 3` from `y` with `y.toNat = Y`, `2^13 ≤ Y < 2^16`, `v < 2^42`. -/
theorem cbrt64_step_toNat (v y : BitVec 64) {Y : Nat} (hY : y.toNat = Y) (h0 : 8192 ≤ Y)
    (h1 : Y < 65536) (hv : v.toNat < 4398046511104) :
    (cbrtStep64 v y).toNat = cbrtStep v.toNat Y := by
  have hyy : (y * y).toNat = Y * Y := by
    rw [BitVec.toNat_mul, hY]; exact Nat.mod_eq_of_lt (by
      have := Nat.mul_lt_mul_of_lt_of_lt h1 h1; omega)
  have hYY : 67108864 ≤ Y * Y := Nat.mul_le_mul h0 h0
  have hq : (v / (y * y)).toNat = v.toNat / (Y * Y) := by
    rw [BitVec.toNat_udiv, hyy]
  have hq' : v.toNat / (Y * Y) < 65536 := by
    apply Nat.div_lt_of_lt_mul
    have := Nat.mul_le_mul_left 65536 hYY
    omega
  have hs : (y <<< 1).toNat = 2 * Y := by
    rw [BitVec.toNat_shiftLeft, hY, Nat.shiftLeft_eq]; simp only [Nat.pow_one]
    omega
  have hsum : ((y <<< 1) + v / (y * y)).toNat = 2 * Y + v.toNat / (Y * Y) := by
    rw [BitVec.toNat_add, hs, hq]; exact Nat.mod_eq_of_lt (by omega)
  unfold cbrtStep64 cbrtStep
  rw [cbrt64_div3 _ (by rw [hsum]; omega), hsum]

theorem cbrt64_v (w : BitVec 64) : (w >>> 13).toNat = w.toNat / 8192 := by
  rw [BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow]

/-- `⌊∛v⌋` on `[2^39, 2^42)` is in `[2^13, 2^14)`. -/
theorem cbrt64_x_range {v : Nat} (h1 : 549755813888 ≤ v) (h2 : v < 4398046511104) :
    8192 ≤ icbrt v ∧ icbrt v < 16384 := by
  obtain ⟨x1, x2⟩ := cbrt_icbrt_spec v
  generalize icbrt v = x at x1 x2
  constructor
  · apply Nat.le_of_not_lt; intro hlt
    have := cbrt_cube_le (show x + 1 ≤ 8192 by omega); omega
  · apply Nat.lt_of_not_le; intro hle
    have := cbrt_cube_le hle; omega

/-- The seed, the three Newton steps and their bounds, on `2^52 ≤ w < 2^55`. -/
theorem cbrt64_newton (w : BitVec 64) (h1 : 4503599627370496 ≤ w.toNat)
    (h2 : w.toNat < 36028797018963968) :
    let v := w >>> 13
    let y0 := w / 0x36000000000#64 + 0x2000#64
    8192 ≤ y0.toNat ∧ y0.toNat < 65536 ∧
      8192 ≤ (cbrtStep64 v y0).toNat ∧ (cbrtStep64 v y0).toNat < 65536 ∧
      8192 ≤ (cbrtStep64 v (cbrtStep64 v y0)).toNat ∧
      (cbrtStep64 v (cbrtStep64 v y0)).toNat < 65536 ∧
      (cbrtNewton w).toNat = cbrtY3 (w.toNat / 8192) := by
  intro v y0
  have hv := cbrt64_v w
  have hv1 : 549755813888 ≤ v.toNat := by simp only [v]; rw [hv]; omega
  have hv2 : v.toNat < 4398046511104 := by simp only [v]; rw [hv]; omega
  obtain ⟨x1, x2⟩ := cbrt_icbrt_spec v.toNat
  have ⟨hlo, hhi⟩ := cbrt64_x_range hv1 hv2
  generalize icbrt v.toNat = x at x1 x2 hlo hhi
  -- the seed
  have e0 : y0.toNat = cbrtSeed v.toNat := by
    simp only [y0]
    rw [BitVec.toNat_add, BitVec.toNat_udiv]
    simp only [BitVec.toNat_ofNat, Nat.reducePow, Nat.reduceMod]
    unfold cbrtSeed
    rw [hv, Nat.div_div_eq_div_mul]
    exact Nat.mod_eq_of_lt (by omega)
  have g0 := cbrtSeed_ge x1
  have d0 := cbrtSeed_excess x2 hlo hhi
  have e1 := cbrt64_step_toNat v y0 e0 (by omega) (by omega) hv2
  have g1 := cbrtStep_ge (w := v.toNat) (y := cbrtSeed v.toNat) (by omega) x1
  have s1 := cbrtStep_excess x2 g0
  have d1 := cbrt_contract (by omega) d0 s1
  have e2 := cbrt64_step_toNat v _ e1 (by omega) (by omega) hv2
  have g2 := cbrtStep_ge (w := v.toNat) (y := cbrtStep v.toNat (cbrtSeed v.toNat)) (by omega) x1
  have s2 := cbrtStep_excess x2 g1
  have d2 := cbrt_contract (by omega) d1 s2
  simp only [Nat.reduceMul, Nat.reduceAdd, Nat.reduceDiv] at d1 d2
  have e3 := cbrt64_step_toNat v _ e2 (by omega) (by omega) hv2
  refine ⟨by omega, by omega, by omega, by omega, by omega, by omega, ?_⟩
  unfold cbrtNewton cbrtY3
  rw [← hv]; exact e3

theorem cbrt64_sq_ne {y : BitVec 64} (h1 : 8192 ≤ y.toNat) (h2 : y.toNat < 65536) :
    ¬ (y * y = 0#64) := by
  intro h
  have := congrArg BitVec.toNat h
  rw [BitVec.toNat_mul, Nat.mod_eq_of_lt (by
    have := Nat.mul_lt_mul_of_lt_of_lt h2 h2; omega)] at this
  simp only [BitVec.toNat_ofNat, Nat.zero_mod] at this
  have := Nat.mul_pos (show 0 < y.toNat by omega) (show 0 < y.toNat by omega)
  omega

/-- `⌊∛v⌋ ≤ cbrtY3 v ≤ ⌊∛v⌋ + 1` on `[2^39, 2^42)`. -/
theorem cbrt64_y3 {v : Nat} (h1 : 549755813888 ≤ v) (h2 : v < 4398046511104) :
    icbrt v ≤ cbrtY3 v ∧ cbrtY3 v ≤ icbrt v + 1 := by
  obtain ⟨x1, x2⟩ := cbrt_icbrt_spec v
  have ⟨hlo, hhi⟩ := cbrt64_x_range h1 h2
  exact cbrtY3_bounds x1 x2 hlo hhi

/-- The four Newton divisors are never zero on `[2^52, 2^55)`. -/
theorem cbrt64_divs_ne (w : BitVec 64) (h1 : 4503599627370496 ≤ w.toNat)
    (h2 : w.toNat < 36028797018963968) :
    let v := w >>> 13
    let y0 := w / 0x36000000000#64 + 0x2000#64
    ¬ (y0 * y0 = 0#64) ∧ ¬ (cbrtStep64 v y0 * cbrtStep64 v y0 = 0#64) ∧
      ¬ (cbrtStep64 v (cbrtStep64 v y0) * cbrtStep64 v (cbrtStep64 v y0) = 0#64) ∧
      ¬ (cbrtNewton w * cbrtNewton w = 0#64) := by
  intro v y0
  obtain ⟨a, b, c, d, e, f, g⟩ := cbrt64_newton w h1 h2
  have ⟨x1, x2⟩ := cbrt64_y3 (v := w.toNat / 8192) (by omega) (by omega)
  have ⟨hlo, hhi⟩ := cbrt64_x_range (v := w.toNat / 8192) (by omega) (by omega)
  exact ⟨cbrt64_sq_ne a b, cbrt64_sq_ne c d, cbrt64_sq_ne e f, cbrt64_sq_ne (by omega) (by omega)⟩

/-- The last step from `y·2^11` for `∛(w·2^20)`: `W / (y·2^11)² = (w / 4) / y²`. -/
theorem cbrt64_final_step (w y : Nat) :
    cbrtStep (w * 1048576) (y * 2048) = (y * 4096 + w / 4 / (y * y)) / 3 := by
  unfold cbrtStep
  have e1 : y * 2048 * (y * 2048) = 4 * (y * y) * 1048576 := by
    rw [Nat.mul_mul_mul_comm]
    generalize y * y = yy
    omega
  have : w * 1048576 / (y * 2048 * (y * 2048)) = w / 4 / (y * y) := by
    rw [e1, Nat.mul_div_mul_right _ _ (by decide), Nat.div_div_eq_div_mul]
  rw [this]; congr 2; omega

theorem cbrt64_cube_scale (a c : Nat) : a * c * (a * c) * (a * c) = c * c * c * (a * a * a) := by
  grind

theorem cbrt64_rem_bound {N X : Nat} (h2 : N < (X + 1) * (X + 1) * (X + 1)) :
    N - X * X * X < 3 * (X * X) + 3 * X + 1 := by
  have : (X + 1) * (X + 1) * (X + 1) = X * X * X + (3 * (X * X) + 3 * X + 1) := by grind
  omega

theorem cbrt64_sub_mod {N C : Nat} (h1 : C ≤ N) (h2 : N - C < 18446744073709551616) :
    (2 ^ 64 - C % 2 ^ 64 + N % 2 ^ 64) % 2 ^ 64 = N - C := by
  obtain ⟨D, rfl⟩ : ∃ D, N = C + D := ⟨N - C, by omega⟩
  simp only [Nat.reducePow] at *
  omega

/-- The correction on the residues mod `2^64` (`cbrtf_corr`, with the mask first). -/
theorem cbrt64_corr {W C X Z : Nat} (hZ : Z = X ∨ Z = X + 1) (hZ64 : Z < 18446744073709551616)
    (h1 : Z = X → C ≤ W ∧ W - C < 9223372036854775808)
    (h2 : Z = X + 1 → W < C ∧ C - W ≤ 9223372036854775808) :
    ((if 9223372036854775808 ≤ (18446744073709551616 - C % 18446744073709551616 +
        W % 18446744073709551616) % 18446744073709551616 then 18446744073709551615 else 0) + Z) %
      18446744073709551616 = X := by
  rcases hZ with e | e
  · obtain ⟨a, b⟩ := h1 e
    rw [ite_eq_right_iff.2 (fun h => absurd h (by omega))]; omega
  · obtain ⟨a, b⟩ := h2 e
    rw [ite_eq_left_iff.2 (fun h => absurd (by omega) h)]; omega

/-- `x.sshiftRight 63`: all ones if bit 63 is set, else zero. -/
theorem cbrt64_sshiftRight63 (d : BitVec 64) :
    (d.sshiftRight 63).toNat = if 2 ^ 63 ≤ d.toNat then 2 ^ 64 - 1 else 0 := by
  rw [BitVec.toNat_sshiftRight, BitVec.msb_eq_decide]
  have := d.isLt
  by_cases h : 2 ^ 63 ≤ d.toNat
  · simp only [h, decide_true, ↓reduceIte, Nat.shiftRight_eq_div_pow]; omega
  · simp only [h, decide_false, Bool.false_eq_true, ↓reduceIte, Nat.shiftRight_eq_div_pow]; omega

/-- Stage 2: `A = cbrtA1 (w << 20) (cbrtZ w)` is `⌊∛(w·2^20)⌋`, in `[2^24, 2^25)`, and the
bytecode's remainder is `w·2^20 - A³`. -/
theorem cbrt64_A (w : BitVec 64) (h1 : 4503599627370496 ≤ w.toNat)
    (h2 : w.toNat < 36028797018963968) :
    (cbrtA1 (w <<< 20) (cbrtZ w)).toNat = icbrt (w.toNat * 1048576) ∧
      16777216 ≤ icbrt (w.toNat * 1048576) ∧ icbrt (w.toNat * 1048576) < 33554432 ∧
      ((w <<< 20) - cbrtA1 (w <<< 20) (cbrtZ w) * cbrtA1 (w <<< 20) (cbrtZ w) *
        cbrtA1 (w <<< 20) (cbrtZ w)).toNat =
        w.toNat * 1048576 - icbrt (w.toNat * 1048576) * icbrt (w.toNat * 1048576) *
          icbrt (w.toNat * 1048576) := by
  have hY := (cbrt64_newton w h1 h2).2.2.2.2.2.2
  generalize hW1 : w.toNat = W1 at *
  -- `x = ⌊∛v⌋`, `v = w / 2^13`, and Newton's `y`
  obtain ⟨x1, x2⟩ := cbrt_icbrt_spec (W1 / 8192)
  have ⟨clo, chi⟩ := cbrt64_x_range (v := W1 / 8192) (by omega) (by omega)
  have hy := cbrt64_y3 (v := W1 / 8192) (by omega) (by omega)
  generalize hx : icbrt (W1 / 8192) = c at x1 x2 clo chi hy
  -- `X = ⌊∛(w·2^20)⌋`, within `2^11` of `y·2^11`
  obtain ⟨X1, X2⟩ := cbrt_icbrt_spec (W1 * 1048576)
  generalize hXd : icbrt (W1 * 1048576) = X at X1 X2
  have hv8 : W1 / 8192 * 8192 ≤ W1 := Nat.div_mul_le_self W1 8192
  have hv8' : W1 < W1 / 8192 * 8192 + 8192 := by omega
  have hXlo : 2048 * c ≤ X := by
    apply Nat.le_of_lt_succ; apply cbrt_lt_of_cube_lt
    rw [cbrt64_cube_scale 2048 c]
    have : c * c * c * 8589934592 ≤ W1 * 1048576 := by
      clear X1 X2 hXd hx chi clo hy hY
      generalize W1 / 8192 = v at *
      generalize c * c * c = C3 at *
      omega
    exact Nat.lt_of_le_of_lt this X2
  have hXhi : X < 2048 * (c + 1) := by
    apply cbrt_lt_of_cube_lt
    rw [cbrt64_cube_scale 2048 (c + 1)]
    have : W1 * 1048576 < (c + 1) * (c + 1) * (c + 1) * 8589934592 := by
      clear X1 X2 hXd hx chi clo hy hY x1
      generalize W1 / 8192 = v at *
      generalize (c + 1) * (c + 1) * (c + 1) = C3 at *
      omega
    exact Nat.lt_of_le_of_lt X1 this
  generalize hyd : cbrtY3 (W1 / 8192) = y at hy hY
  have hfin := cbrt_final (Y := y * 2048) X1 X2 (by omega) (by omega) (by omega)
  rw [cbrt64_final_step] at hfin
  -- the step in `BitVec`
  unfold cbrtZ
  generalize cbrtNewton w = Y at hY
  have hyy : (Y * Y).toNat = y * y := by
    rw [BitVec.toNat_mul, hY]; exact Nat.mod_eq_of_lt (by
      have := Nat.mul_lt_mul_of_lt_of_lt (show y < 65536 by omega) (show y < 65536 by omega); omega)
  have hyy0 : 67108864 ≤ y * y := Nat.mul_le_mul (show 8192 ≤ y by omega) (show 8192 ≤ y by omega)
  have hw2 : (w >>> 2).toNat = W1 / 4 := by
    rw [BitVec.toNat_ushiftRight, hW1, Nat.shiftRight_eq_div_pow]
  have hy12 : (Y <<< 12).toNat = y * 4096 := by
    rw [BitVec.toNat_shiftLeft, hY, Nat.shiftLeft_eq]; simp only [Nat.reducePow]; omega
  have hdiv : W1 / 4 / (y * y) < 268435456 := by
    apply Nat.div_lt_of_lt_mul
    have := Nat.mul_le_mul_left 268435456 hyy0
    omega
  have hsum : ((Y <<< 12) + (w >>> 2) / (Y * Y)).toNat = y * 4096 + W1 / 4 / (y * y) := by
    rw [BitVec.toNat_add, hy12, BitVec.toNat_udiv, hw2, hyy]
    exact Nat.mod_eq_of_lt (by omega)
  have hz : (cbrtDiv3 ((Y <<< 12) + (w >>> 2) / (Y * Y))).toNat =
      (y * 4096 + W1 / 4 / (y * y)) / 3 := by
    rw [cbrt64_div3 _ (by rw [hsum]; omega), hsum]
  generalize cbrtDiv3 ((Y <<< 12) + (w >>> 2) / (Y * Y)) = z at hz ⊢
  generalize (y * 4096 + W1 / 4 / (y * y)) / 3 = Z at hz hfin
  -- the correction
  have hX25 : X < 33554432 := by omega
  have hX24 : 16777216 ≤ X := by omega
  have hZ3 : (z * z * z).toNat = Z * Z * Z % 2 ^ 64 := by
    rw [BitVec.toNat_mul, BitVec.toNat_mul, hz, Nat.mul_mod, Nat.mod_mod]
    simp only [Nat.reducePow]
    rw [← Nat.mul_mod]
  have hn : (w <<< 20).toNat = W1 * 1048576 % 2 ^ 64 := by
    rw [BitVec.toNat_shiftLeft, hW1, Nat.shiftLeft_eq]
  have hsq : (X + 1) * (X + 1) * (X + 1) = X * X * X + (3 * (X * X) + 3 * X + 1) := by grind
  have hXX : X * X < 33554432 * 33554432 := Nat.mul_lt_mul_of_lt_of_lt hX25 hX25
  have hA : (cbrtA1 (w <<< 20) z).toNat = X := by
    unfold cbrtA1
    rw [BitVec.toNat_add, cbrt64_sshiftRight63, BitVec.toNat_sub, hZ3, hn, hz]
    simp only [Nat.reducePow]
    exact cbrt64_corr (C := Z * Z * Z) (by omega) (by omega)
      (fun e => by subst e; omega) (fun e => by subst e; rw [hsq]; omega)
  refine ⟨hA, hX24, hX25, ?_⟩
  generalize cbrtA1 (w <<< 20) z = A at hA
  have hX3 : X * X * X < 33554432 * 33554432 * 33554432 := Nat.mul_lt_mul_of_lt_of_lt hXX hX25
  have hR := cbrt64_rem_bound X2
  rw [BitVec.toNat_sub, hn, BitVec.toNat_mul, BitVec.toNat_mul, hA, Nat.mod_mul_mod]
  exact cbrt64_sub_mod X1 (by omega)

end Builtins.Float
