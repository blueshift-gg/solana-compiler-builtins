import Builtins.Float.Round

/-!
# Integer square roots for `sqrt` and `sqrtf` (proved)

The arithmetic both builtins share, over `Nat`, with no reference to bytecode:

* `Nat.sqrt` (Lean core's integer square root) is pinned by its two bounds
  (`sqrt_eq_of_bounds`).
* The integer Newton step `sqrtStep h y = ⌊(y + ⌊h / y⌋) / 2⌋` never goes below
  `x = ⌊√h⌋` (`sqrtStep_ge`, AM-GM), and from `y ≥ x` it maps the excess `d = y - x` to
  `d'` with `2x·d' ≤ d² + 2x` (`sqrtStep_excess`).
* `sqrtY3 h`: the seed `sqrtSeed h = ⌊h / (3·2^26)⌋ + 3·2^24` (the tangent of `√h` at
  `3·2^25`: at least `x`, `sqrtSeed_ge`, and at most `5592406` above it on
  `2^52 ≤ h < 2^54`, `sqrtSeed_excess`) and three steps. The excess goes
  `5592406 → 233017 → 405 → 1` (`sqrt_contract`), so `sqrtY3 h` is `⌊√h⌋` or `⌊√h⌋ + 1`
  (`sqrtY3_bounds`).
* `sqrt_rne`: rounding the model's integer root with its sticky bit, `2·⌊√(N·4^t)⌋ + s`,
  to `t + 1` fewer bits (nearest, ties to even) gives the integer `F` nearest `√N`,
  identified by `(2F - 1)² < 4N < (2F + 1)²`; the tie the sticky bit rules out would make
  `4N` an odd square.
-/

namespace Builtins.Float

open Ieee754.Binary64 (shiftRightRNE)

/-! ## `Nat.sqrt` -/

theorem sqrt_eq_of_bounds {n x : Nat} (h1 : x * x ≤ n) (h2 : n < (x + 1) * (x + 1)) :
    Nat.sqrt n = x := by
  have a := Nat.sqrt_le n
  have b := Nat.lt_succ_sqrt n
  have c : Nat.sqrt n < x + 1 := Nat.mul_self_lt_mul_self_iff.1 (Nat.lt_of_le_of_lt a h2)
  have d : x < Nat.sqrt n + 1 := Nat.mul_self_lt_mul_self_iff.1 (Nat.lt_of_le_of_lt h1 b)
  omega

/-- `⌊√n⌋` in a binade: `2^(2j) ≤ n < 2^(2j+2)` gives `2^j ≤ ⌊√n⌋ < 2^(j+1)`. -/
theorem sqrt_binade {n j : Nat} (h1 : 2 ^ j * 2 ^ j ≤ n) (h2 : n < 2 ^ (j + 1) * 2 ^ (j + 1)) :
    2 ^ j ≤ Nat.sqrt n ∧ Nat.sqrt n < 2 ^ (j + 1) := by
  have a := Nat.sqrt_le n
  have b := Nat.lt_succ_sqrt n
  constructor
  · apply Nat.le_of_not_lt; intro hlt
    have := Nat.mul_self_le_mul_self (show Nat.sqrt n + 1 ≤ 2 ^ j by omega)
    simp only [Nat.succ_eq_add_one] at b
    omega
  · apply Nat.lt_of_not_le; intro hle
    have := Nat.mul_self_le_mul_self hle
    omega

/-! ## The Newton step -/

/-- One integer Newton step for `√h` from `y`. -/
def sqrtStep (h y : Nat) : Nat := (y + h / y) / 2

/-- The seed `⌊h / (3·2^26)⌋ + 3·2^24`. -/
def sqrtSeed (h : Nat) : Nat := h / 201326592 + 50331648

/-- Two steps from the seed. -/
def sqrtY2 (h : Nat) : Nat := sqrtStep h (sqrtStep h (sqrtSeed h))

/-- Three steps from the seed: `⌊√h⌋` or one more on `[2^52, 2^54)`. -/
def sqrtY3 (h : Nat) : Nat := sqrtStep h (sqrtY2 h)

/-- AM-GM: `(2x - y)·y ≤ x²`. -/
theorem sqrt_amgm (x y : Nat) : (2 * x - y) * y ≤ x * x := by
  by_cases hy : y ≤ 2 * x
  · have := Int.sq_nonneg ((x : Int) - y)
    have e : ((2 * x - y : Nat) : Int) = 2 * (x : Int) - y := by omega
    have : (((2 * x - y) * y : Nat) : Int) ≤ ((x * x : Nat) : Int) := by
      push_cast [e]; grind
    exact_mod_cast this
  · rw [show 2 * x - y = 0 by omega]; simp

/-- A Newton step never undershoots `⌊√h⌋`. -/
theorem sqrtStep_ge {h y x : Nat} (hy : 0 < y) (hx : x * x ≤ h) : x ≤ sqrtStep h y := by
  unfold sqrtStep
  have a := sqrt_amgm x y
  have b : 2 * x - y ≤ h / y := (Nat.le_div_iff_mul_le hy).2 (Nat.le_trans a hx)
  omega

/-- From `y ≥ ⌊√h⌋`, the excess `d = y - x` becomes `d'` with `2x·d' ≤ d² + 2x`. -/
theorem sqrtStep_excess {h y x : Nat} (hx2 : h < (x + 1) * (x + 1)) (hy : x ≤ y) :
    2 * x * (sqrtStep h y - x) ≤ (y - x) * (y - x) + 2 * x := by
  unfold sqrtStep
  generalize hq : h / y = q
  have h1 : q * y ≤ h := hq ▸ Nat.div_mul_le_self h y
  generalize hy' : (y + q) / 2 = y'
  have h2 : 2 * y' ≤ y + q := by omega
  have h3 : 2 * y' * y ≤ y * y + q * y := by
    have := Nat.mul_le_mul_right y h2; rw [Nat.add_mul] at this; exact this
  by_cases hc : x ≤ y'
  · -- `2y(y' - x) ≤ y² + h - 2xy ≤ (y - x)² + 2x`, and `x ≤ y`
    have h4 : 2 * y * (y' - x) ≤ (y - x) * (y - x) + 2 * x := by
      have : ((2 * y * (y' - x) : Nat) : Int) ≤ (((y - x) * (y - x) + 2 * x : Nat) : Int) := by
        push_cast [hc, hy]; grind
      exact_mod_cast this
    have h5 : 2 * x * (y' - x) ≤ 2 * y * (y' - x) :=
      Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ hy)
    omega
  · rw [show y' - x = 0 by omega]; simp

/-- AM-GM at `2c`: `4c·(x - c) ≤ x²`. -/
theorem sqrt_tangent (x c : Nat) : 4 * c * (x - c) ≤ x * x := by
  by_cases hc : c ≤ x
  · have := Int.sq_nonneg ((x : Int) - 2 * c)
    have : ((4 * c * (x - c) : Nat) : Int) ≤ ((x * x : Nat) : Int) := by
      push_cast [hc]; grind
    exact_mod_cast this
  · rw [show x - c = 0 by omega]; simp

/-- The seed is at least `⌊√h⌋` (AM-GM at `3·2^25`). -/
theorem sqrtSeed_ge {h x : Nat} (hx : x * x ≤ h) : x ≤ sqrtSeed h := by
  unfold sqrtSeed
  have a := sqrt_tangent x 50331648
  have b : x - 50331648 ≤ h / 201326592 :=
    (Nat.le_div_iff_mul_le (by decide)).2 (by rw [Nat.mul_comm]; omega)
  omega

/-- The tangent's excess: `4c·(c + q - x) ≤ (x - 2c)² + 2x` when `4c·q ≤ h < (x + 1)²`. -/
theorem sqrt_tangent_excess (x c q h : Nat) (hq : 4 * c * q ≤ h) (hx2 : h < (x + 1) * (x + 1)) :
    4 * c * (c + q - x) ≤ (x - 2 * c) * (x - 2 * c) + (2 * c - x) * (2 * c - x) + 2 * x := by
  by_cases hc : x ≤ c + q
  · by_cases h2 : 2 * c ≤ x
    · have : ((4 * c * (c + q - x) : Nat) : Int) ≤
          (((x - 2 * c) * (x - 2 * c) + (2 * c - x) * (2 * c - x) + 2 * x : Nat) : Int) := by
        have : (h : Int) < ((x : Int) + 1) * ((x : Int) + 1) := by exact_mod_cast hx2
        have : ((4 * c * q : Nat) : Int) ≤ (h : Int) := by exact_mod_cast hq
        push_cast [hc, h2, show 2 * c - x = 0 by omega] at *; grind
      exact_mod_cast this
    · have : ((4 * c * (c + q - x) : Nat) : Int) ≤
          (((x - 2 * c) * (x - 2 * c) + (2 * c - x) * (2 * c - x) + 2 * x : Nat) : Int) := by
        have : (h : Int) < ((x : Int) + 1) * ((x : Int) + 1) := by exact_mod_cast hx2
        have : ((4 * c * q : Nat) : Int) ≤ (h : Int) := by exact_mod_cast hq
        push_cast [hc, show x ≤ 2 * c by omega, show x - 2 * c = 0 by omega] at *; grind
      exact_mod_cast this
  · rw [show c + q - x = 0 by omega]; simp

/-- On `2^52 ≤ h < 2^54` (`2^26 ≤ x < 2^27`) the seed is at most `5592406` above
`⌊√h⌋`. -/
theorem sqrtSeed_excess {h x : Nat} (hx2 : h < (x + 1) * (x + 1)) (hlo : 67108864 ≤ x)
    (hhi : x < 134217728) : sqrtSeed h - x ≤ 5592406 := by
  unfold sqrtSeed
  generalize hq : h / 201326592 = q
  have h1 : 4 * 50331648 * q ≤ h := by
    have := hq ▸ Nat.div_mul_le_self h 201326592; rw [Nat.mul_comm]; exact this
  have a := sqrt_tangent_excess x 50331648 q h h1 hx2
  -- `|x - 2c| ≤ 2^25`
  have b : (x - 2 * 50331648) * (x - 2 * 50331648) ≤ 33554432 * 33554432 :=
    Nat.mul_self_le_mul_self (by omega)
  have c : (2 * 50331648 - x) * (2 * 50331648 - x) ≤ 33554432 * 33554432 :=
    Nat.mul_self_le_mul_self (by omega)
  have d : (x - 2 * 50331648) * (x - 2 * 50331648) = 0 ∨
      (2 * 50331648 - x) * (2 * 50331648 - x) = 0 := by
    by_cases hx : x ≤ 2 * 50331648
    · left; rw [show x - 2 * 50331648 = 0 by omega]
    · right; rw [show 2 * 50331648 - x = 0 by omega]
  rw [show q + 50331648 - x = 50331648 + q - x by omega]
  omega

/-- One step of the excess bound: from `2x·d' ≤ d² + 2x`, `d ≤ D`, `x ≥ 2^26`. -/
theorem sqrt_contract {x d d' D : Nat} (hx : 67108864 ≤ x) (hd : d ≤ D)
    (h : 2 * x * d' ≤ d * d + 2 * x) : d' ≤ D * D / 134217728 + 1 := by
  by_cases h0 : d' = 0
  · omega
  · have a : 2 * x * (d' - 1) ≤ d * d := by
      rw [Nat.mul_sub, Nat.mul_one]; omega
    have b : 134217728 * (d' - 1) ≤ 2 * x * (d' - 1) := Nat.mul_le_mul_right _ (by omega)
    have c : d * d ≤ D * D := Nat.mul_self_le_mul_self hd
    have : d' - 1 ≤ D * D / 134217728 :=
      (Nat.le_div_iff_mul_le (by decide)).2 (by rw [Nat.mul_comm]; omega)
    omega

theorem sqrtSeed_pos (h : Nat) : 0 < sqrtSeed h := by unfold sqrtSeed; omega

/-- Three Newton steps from the seed leave `⌊√h⌋` or one more. -/
theorem sqrtY3_bounds {h x : Nat} (hx : x * x ≤ h) (hx2 : h < (x + 1) * (x + 1))
    (hlo : 67108864 ≤ x) (hhi : x < 134217728) : x ≤ sqrtY3 h ∧ sqrtY3 h ≤ x + 1 := by
  have p0 := sqrtSeed_pos h
  have g0 := sqrtSeed_ge hx
  have e0 := sqrtSeed_excess hx2 hlo hhi
  have g1 := sqrtStep_ge (h := h) p0 hx
  have s1 := sqrtStep_excess hx2 g0
  have e1 := sqrt_contract hlo e0 s1
  have g2 := sqrtStep_ge (h := h) (show 0 < sqrtStep h (sqrtSeed h) by omega) hx
  have s2 := sqrtStep_excess hx2 g1
  have e2 := sqrt_contract hlo e1 s2
  have g3 := sqrtStep_ge (h := h) (show 0 < sqrtY2 h by unfold sqrtY2; omega) hx
  have s3 := sqrtStep_excess (y := sqrtY2 h) hx2 g2
  have e3 := sqrt_contract hlo e2 s3
  simp only [Nat.reduceMul, Nat.reduceDiv, Nat.reduceAdd] at e3
  unfold sqrtY3
  constructor <;> omega

/-! ## Rounding the model's root -/

/-- A number within less than half a unit of `F·2^k` rounds (`k` bits off, nearest, ties
to even) to `F`: `F·2^k - 2^(k-1) < x < F·2^k + 2^(k-1)`. -/
theorem shiftRightRNE_near {x F k : Nat} (hk : 0 < k) (h1 : F * 2 ^ k < x + 2 ^ (k - 1))
    (h2 : x < F * 2 ^ k + 2 ^ (k - 1)) : shiftRightRNE x k = F := by
  rw [Ieee754.Binary64.shiftRightRNE_eq_add x hk]
  have hp : 2 ^ k = 2 * 2 ^ (k - 1) := by rw [← Nat.pow_succ']; congr 1; omega
  have hA := Nat.two_pow_pos (k - 1)
  have hP := Nat.two_pow_pos k
  by_cases hx : F * 2 ^ k ≤ x
  · -- `x = F·2^k + δ`, `δ < 2^(k-1)`: the quotient is `F`, the remainder below half
    have hq : x / 2 ^ k = F :=
      Nat.div_eq_of_lt_le hx (by rw [Nat.succ_mul]; omega)
    have hr : x % 2 ^ k = x - F * 2 ^ k := by
      rw [Nat.mod_eq_sub_mul_div, hq, Nat.mul_comm]
    rw [hq, hr, ite_eq_right (by omega)]; rfl
  · -- `x = (F - 1)·2^k + (2^k - δ')`, more than half: the increment
    have hF : 1 ≤ F := by
      apply Nat.pos_of_ne_zero; intro h0; subst h0; omega
    have hs : (F - 1) * 2 ^ k + 2 ^ k = F * 2 ^ k := by
      rw [← Nat.succ_mul, Nat.succ_eq_add_one, Nat.sub_add_cancel hF]
    have hq : x / 2 ^ k = F - 1 :=
      Nat.div_eq_of_lt_le (by omega) (by rw [Nat.succ_mul]; omega)
    have hr : x % 2 ^ k = x - (F - 1) * 2 ^ k := by
      rw [Nat.mod_eq_sub_mul_div, hq, Nat.mul_comm]
    rw [hq, hr, ite_eq_left (by omega)]
    omega

/-- The model's rounding of a square root: with `r = ⌊√(N·4^t)⌋` (`t ≥ 1`) and its sticky
bit, `2r + s` rounded to `t + 1` fewer bits (nearest, ties to even) is the integer `F`
nearest `√N`, which `(2F - 1)² < 4N < (2F + 1)²` pins (`G = 2F - 1`). -/
theorem sqrt_rne {N F G t : Nat} (ht : 1 ≤ t) (hG : G + 1 = 2 * F)
    (h1 : G * G < 4 * N) (h2 : 4 * N < (G + 2) * (G + 2)) :
    shiftRightRNE (2 * Nat.sqrt (N * 4 ^ t) +
        if Nat.sqrt (N * 4 ^ t) * Nat.sqrt (N * 4 ^ t) ≠ N * 4 ^ t then 1 else 0) (t + 1) = F := by
  have hA : 4 ^ t = 2 * 2 ^ (t - 1) * (2 * 2 ^ (t - 1)) := by
    rw [show 2 * 2 ^ (t - 1) = 2 ^ t by rw [← Nat.pow_succ']; congr 1; omega, ← Nat.pow_add,
      show t + t = 2 * t by omega, Nat.pow_mul]
  have hK : 2 ^ (t + 1) = 4 * 2 ^ (t - 1) := by
    rw [show t + 1 = (t - 1) + 2 by omega, Nat.pow_add]; simp [Nat.mul_comm]
  have hH : 2 ^ (t + 1 - 1) = 2 * 2 ^ (t - 1) := by
    rw [show t + 1 - 1 = (t - 1) + 1 by omega, Nat.pow_succ, Nat.mul_comm]
  generalize hr : Nat.sqrt (N * 4 ^ t) = r
  have r1 := Nat.sqrt_le (N * 4 ^ t)
  have r2 := Nat.lt_succ_sqrt (N * 4 ^ t)
  rw [hr] at r1 r2
  simp only [Nat.succ_eq_add_one] at r2
  rw [hA] at r1 r2 ⊢
  have hA0 := Nat.two_pow_pos (t - 1)
  generalize 2 ^ (t - 1) = A at *
  have eN : N * (2 * A * (2 * A)) = 4 * N * (A * A) := by grind
  rw [eN] at r1 r2 ⊢
  have hAA := Nat.mul_pos hA0 hA0
  -- `G·A ≤ r < (G + 2)·A`, from the squares
  have lo : G * A ≤ r := by
    apply Nat.le_of_not_lt; intro hlt
    have a : (r + 1) * (r + 1) ≤ (G * A) * (G * A) := Nat.mul_self_le_mul_self hlt
    have b : (G * A) * (G * A) < 4 * N * (A * A) := by
      rw [show (G * A) * (G * A) = G * G * (A * A) by grind]
      exact Nat.mul_lt_mul_of_pos_right h1 hAA
    omega
  have hi : r < (G + 2) * A := by
    apply Nat.lt_of_not_le; intro hle
    have a : ((G + 2) * A) * ((G + 2) * A) ≤ r * r := Nat.mul_self_le_mul_self hle
    have b : 4 * N * (A * A) < ((G + 2) * A) * ((G + 2) * A) := by
      rw [show ((G + 2) * A) * ((G + 2) * A) = (G + 2) * (G + 2) * (A * A) by grind]
      exact Nat.mul_lt_mul_of_pos_right h2 hAA
    omega
  -- no tie: `2r + s = G·2A` would make `4N` the odd square `G²`
  have notie : ¬ (2 * r + (if r * r ≠ 4 * N * (A * A) then 1 else 0) = 2 * (G * A)) := by
    intro e
    by_cases hs : r * r ≠ 4 * N * (A * A)
    · rw [ite_eq_left hs] at e; omega
    · rw [ite_eq_right hs] at e
      have hr' : r = G * A := by omega
      have hs' : r * r = 4 * N * (A * A) := Decidable.of_not_not hs
      rw [hr', show (G * A) * (G * A) = G * G * (A * A) by grind] at hs'
      have := Nat.eq_of_mul_eq_mul_right hAA hs'
      omega
  have hGA : (G + 2) * A = G * A + 2 * A := by grind
  have hFA : F * (4 * A) = 2 * (G * A) + 2 * A := by
    have : F * (4 * A) = (2 * F) * (2 * A) := by grind
    rw [this, ← hG]; grind
  apply shiftRightRNE_near (by omega)
  · rw [hK, hH, hFA]
    have := Nat.le_add_right (2 * r) (if r * r ≠ 4 * N * (A * A) then 1 else 0)
    omega
  · rw [hK, hH, hFA]
    have : (if r * r ≠ 4 * N * (A * A) then 1 else 0) ≤ 1 := by split <;> omega
    omega

/-! ## The Karatsuba step of `sqrt` -/

/-- The 53-bit root of `N = H·2^52` from `y`, `⌊√H⌋` or one more (`2^26 ≤ ⌊√H⌋`), by
one Karatsuba step (Zimmermann's `SqrtRem`, `B = 2^26`), with the offset
`R = H + 2y - y²` (positive even for `y = ⌊√H⌋ + 1`): `q1 = ⌊R·B / 2y⌋` and
`u = R·B mod 2y` give `s = y·B + q1 - B` and `r = u·B - (q1 - B)²` with
`N = s² + r`, `0 < r + s` and `r ≤ 3s + 2`. -/
theorem sqrt_karatsuba {H x y R q1 u : Nat} (hx1 : x * x ≤ H) (hx2 : H < (x + 1) * (x + 1))
    (hlo : 67108864 ≤ x) (hy : x ≤ y) (hy2 : y ≤ x + 1) (hRd : R = H + 2 * y - y * y)
    (hq1d : q1 = R * 67108864 / (2 * y)) (hud : u = R * 67108864 % (2 * y)) :
    (H : Int) * 4503599627370496 =
        ((y : Int) * 67108864 + ((q1 : Int) - 67108864)) *
          ((y : Int) * 67108864 + ((q1 : Int) - 67108864)) +
        ((u : Int) * 67108864 - ((q1 : Int) - 67108864) * ((q1 : Int) - 67108864)) ∧
      0 < ((u : Int) * 67108864 - ((q1 : Int) - 67108864) * ((q1 : Int) - 67108864)) +
        ((y : Int) * 67108864 + ((q1 : Int) - 67108864)) ∧
      ((u : Int) * 67108864 - ((q1 : Int) - 67108864) * ((q1 : Int) - 67108864)) ≤
        3 * ((y : Int) * 67108864 + ((q1 : Int) - 67108864)) + 2 := by
  -- `R` without the truncation, and `1 ≤ R ≤ 4x`
  have hsq : (x + 1) * (x + 1) = x * x + 2 * x + 1 := by grind
  have hyy' : (y = x ∧ y * y = x * x) ∨ (y = x + 1 ∧ y * y = x * x + 2 * x + 1) := by
    rcases (show y = x ∨ y = x + 1 by omega) with e | e
    · left; exact ⟨e, by rw [e]⟩
    · right; exact ⟨e, by rw [e, hsq]⟩
  have hyy : y * y ≤ H + 2 * y := by omega
  have hR : (R : Int) = H + 2 * y - (y : Int) * y := by
    have : ((y * y : Nat) : Int) ≤ ((H + 2 * y : Nat) : Int) := by exact_mod_cast hyy
    rw [hRd]; push_cast [hyy]; omega
  have hR1 : 1 ≤ R ∧ R ≤ 4 * x := by omega
  -- the division
  have hy0 : 0 < 2 * y := by omega
  have hdiv : R * 67108864 = 2 * y * q1 + u := by rw [hq1d, hud]; exact (Nat.div_add_mod _ _).symm
  have hu : u < 2 * y := by rw [hud]; exact Nat.mod_lt _ hy0
  have hq1 : q1 ≤ 2 * 67108864 := by
    rw [hq1d]
    apply Nat.div_le_of_le_mul
    omega
  -- the identity
  have hdivI : (R : Int) * 67108864 = 2 * (y : Int) * q1 + u := by
    have := congrArg (fun n : Nat => (n : Int)) hdiv
    simp only [Int.natCast_add, Int.natCast_mul] at this
    exact this
  generalize hqd : (q1 : Int) - 67108864 = q at *
  have hqq : (q1 : Int) = q + 67108864 := by omega
  refine ⟨by grind, ?_, ?_⟩
  · -- `r + s = u·B + y·B + q - q²`
    have hyB : (67108864 : Int) * 67108864 ≤ (y : Int) * 67108864 := by omega
    by_cases hc : 0 ≤ q
    · have hqB : q ≤ 67108864 := by omega
      have : q * q ≤ q * 67108864 := Int.mul_le_mul_of_nonneg_left hqB hc
      by_cases hq : q = 0
      · subst hq; omega
      · omega
    · by_cases h0 : q = -67108864
      · -- `q1 = 0`: `u = R·B ≥ B`
        subst h0
        have : (q1 : Int) = 0 := by omega
        have hu' : 67108864 ≤ u := by
          have : q1 = 0 := by omega
          rw [this] at hdiv; omega
        omega
      · -- `p = -q ≤ B - 1`: `p² + p ≤ B² - B`
        have hp2 : -q ≤ 67108863 := by omega
        have : (-q) * (-q) ≤ 67108863 * 67108863 := Int.mul_le_mul hp2 hp2 (by omega) (by decide)
        rw [Int.neg_mul_neg] at this
        omega
  · -- `r ≤ u·B < 2y·B ≤ 3s + 2`
    have : 0 ≤ q * q := by have := Int.sq_nonneg q; rwa [Int.pow_succ, Int.pow_one] at this
    omega

end Builtins.Float