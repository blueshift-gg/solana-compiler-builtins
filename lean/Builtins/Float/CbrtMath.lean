import Builtins.Float.Round
import Ieee754.Binary64.Cbrt

/-!
# Integer cube roots for `cbrtf` (proved)

The arithmetic of the cube root builtins, over `Nat`, with no reference to bytecode:

* `icbrt` (the model's restoring integer cube root) meets its two bounds
  (`cbrt_icbrt_spec`) and is pinned by them (`cbrt_icbrt_eq`).
* The integer Newton step `cbrtStep w y = ⌊(2y + ⌊w / y²⌋) / 3⌋` never goes below
  `x = ⌊∛w⌋` (`cbrtStep_ge`, AM-GM: `(3x - 2y)·y² ≤ x³`), and from `y ≥ x` it maps the
  excess `d = y - x` to `d'` with `y·(d' - 1) ≤ d² + 1` (`cbrtStep_excess`).
* `cbrtY3 w`: the seed `cbrtSeed w = ⌊w / (3·12288²)⌋ + 8192` (the tangent of `∛w` at
  `12288³`: at least `x`, `cbrtSeed_ge`, and at most `1519` above it on
  `2^39 ≤ w < 2^42`, `cbrtSeed_excess`) and three steps. The excess goes
  `1519 → 282 → 10 → 1` (`cbrt_contract`), so `cbrtY3 w` is `⌊∛w⌋` or `⌊∛w⌋ + 1`
  (`cbrtY3_bounds`).
* `cbrt_final`: one Newton step for `∛W` from `Y`, within `2^11` of `⌊∛W⌋ ≥ 2^24`, lands
  on `⌊∛W⌋` or `⌊∛W⌋ + 1`.
* `cbrt_rne`: rounding the model's integer root with its sticky bit,
  `2·⌊∛(N·8^t)⌋ + s`, to `t + 1` fewer bits (nearest, ties to even) gives the integer `F`
  nearest `∛N`, identified by `(2F - 1)³ < 8N < (2F + 1)³`; the tie the sticky bit rules
  out would make `8N` an odd cube.
-/

namespace Builtins.Float

open Ieee754.Binary64 (shiftRightRNE icbrt cbrtGo)

/-! ## Cubes -/

theorem cbrt_sq_nonneg (a : Int) : 0 ≤ a * a := by
  have := Int.sq_nonneg a; rwa [Int.pow_succ, Int.pow_one] at this

theorem cbrt_cube_le {a b : Nat} (h : a ≤ b) : a * a * a ≤ b * b * b :=
  Nat.mul_le_mul (Nat.mul_le_mul h h) h

theorem cbrt_cube_lt {a b : Nat} (h : a < b) : a * a * a < b * b * b := by
  have h1 : a * a ≤ b * b := Nat.mul_le_mul (Nat.le_of_lt h) (Nat.le_of_lt h)
  have h2 : 0 < b := by omega
  have h3 : b * b * a < b * b * b := Nat.mul_lt_mul_of_pos_left h (Nat.mul_pos h2 h2)
  have h4 : a * a * a ≤ b * b * a := Nat.mul_le_mul_right _ h1
  omega

/-- The cube is strictly monotone, read backwards. -/
theorem cbrt_lt_of_cube_lt {a b : Nat} (h : a * a * a < b * b * b) : a < b := by
  apply Nat.lt_of_not_le; intro h'; have := cbrt_cube_le h'; omega

theorem cbrt_le_of_cube_le {a b : Nat} (h : a * a * a ≤ b * b * b) : a ≤ b := by
  apply Nat.le_of_not_lt; intro h'; have := cbrt_cube_lt h'; omega

/-! ## `icbrt` -/

theorem cbrtGo_spec (n : Nat) : ∀ (b r : Nat), r * r * r ≤ n →
    n < (r + 2 ^ b) * (r + 2 ^ b) * (r + 2 ^ b) →
    cbrtGo n b r * cbrtGo n b r * cbrtGo n b r ≤ n ∧
      n < (cbrtGo n b r + 1) * (cbrtGo n b r + 1) * (cbrtGo n b r + 1) := by
  intro b
  induction b with
  | zero => intro r h1 h2; simpa [cbrtGo] using And.intro h1 h2
  | succ b ih =>
    intro r h1 h2
    simp only [cbrtGo]
    split
    · next h =>
      apply ih _ h
      rw [show r + 2 ^ b + 2 ^ b = r + 2 ^ (b + 1) by rw [Nat.pow_succ]; omega]
      exact h2
    · next h => exact ih _ h1 (by omega)

/-- `icbrt n` is `⌊∛n⌋`. -/
theorem cbrt_icbrt_spec (n : Nat) :
    icbrt n * icbrt n * icbrt n ≤ n ∧ n < (icbrt n + 1) * (icbrt n + 1) * (icbrt n + 1) := by
  apply cbrtGo_spec n _ 0 (by simp)
  have h1 : n < 2 ^ (n.log2 + 1) := Nat.lt_log2_self
  have h2 : 2 ^ (n.log2 + 1) ≤ 2 ^ (3 * (n.log2 / 3 + 1)) := Nat.pow_le_pow_right (by decide) (by omega)
  have h3 : 2 ^ (3 * (n.log2 / 3 + 1)) =
      2 ^ (n.log2 / 3 + 1) * 2 ^ (n.log2 / 3 + 1) * 2 ^ (n.log2 / 3 + 1) := by
    rw [show 3 * (n.log2 / 3 + 1) = (n.log2 / 3 + 1) + (n.log2 / 3 + 1) + (n.log2 / 3 + 1) by omega,
      Nat.pow_add, Nat.pow_add]
  simp only [Nat.zero_add]
  omega

/-- The two bounds pin `icbrt`. -/
theorem cbrt_icbrt_eq {n x : Nat} (h1 : x * x * x ≤ n) (h2 : n < (x + 1) * (x + 1) * (x + 1)) :
    icbrt n = x := by
  obtain ⟨a, b⟩ := cbrt_icbrt_spec n
  have c : icbrt n < x + 1 := cbrt_lt_of_cube_lt (Nat.lt_of_le_of_lt a h2)
  have d : x < icbrt n + 1 := cbrt_lt_of_cube_lt (Nat.lt_of_le_of_lt h1 b)
  omega

/-! ## The Newton step -/

/-- One integer Newton step for `∛w` from `y`. -/
def cbrtStep (w y : Nat) : Nat := (2 * y + w / (y * y)) / 3

/-- AM-GM: `(3x - 2y)·y² ≤ x³`. -/
theorem cbrt_amgm (x y : Nat) : (3 * x - 2 * y) * (y * y) ≤ x * x * x := by
  by_cases hy : 2 * y ≤ 3 * x
  · have e : ((3 * x - 2 * y : Nat) : Int) = 3 * (x : Int) - 2 * y := by omega
    have h0 : (0 : Int) ≤ ((x : Int) - y) * ((x : Int) - y) * ((x : Int) + 2 * y) :=
      Int.mul_nonneg (cbrt_sq_nonneg _) (by omega)
    have : (((3 * x - 2 * y) * (y * y) : Nat) : Int) ≤ ((x * x * x : Nat) : Int) := by
      push_cast [e]; grind
    exact_mod_cast this
  · rw [show 3 * x - 2 * y = 0 by omega]; simp

/-- A Newton step never undershoots `⌊∛w⌋`. -/
theorem cbrtStep_ge {w y x : Nat} (hy : 0 < y) (hx : x * x * x ≤ w) : x ≤ cbrtStep w y := by
  unfold cbrtStep
  have a := cbrt_amgm x y
  have b : 3 * x - 2 * y ≤ w / (y * y) :=
    (Nat.le_div_iff_mul_le (Nat.mul_pos hy hy)).2 (Nat.le_trans a hx)
  omega

/-- From `y ≥ ⌊∛w⌋ = x`, the excess `d = y - x` becomes `d'` with `y·(d' - 1) ≤ d² + 1`. -/
theorem cbrtStep_excess {w y x : Nat} (hx2 : w < (x + 1) * (x + 1) * (x + 1)) (hy : x ≤ y) :
    y * (cbrtStep w y - x - 1) ≤ (y - x) * (y - x) + 1 := by
  unfold cbrtStep
  have hy0 : 0 < y ∨ y = 0 := by omega
  rcases hy0 with hy0 | hy0
  · generalize hq : w / (y * y) = q
    have h1 : q * (y * y) ≤ w := hq ▸ Nat.div_mul_le_self w (y * y)
    generalize hy' : (2 * y + q) / 3 = z
    have h2 : 3 * z ≤ 2 * y + q := by omega
    by_cases hc : x + 1 ≤ z
    · -- `3y²·z ≤ 2y³ + w < 2y³ + (x + 1)³`
      apply Nat.le_of_not_lt; intro hlt
      have h3 : (3 * z) * (y * y) ≤ (2 * y + q) * (y * y) := Nat.mul_le_mul_right _ h2
      have : ((y * (z - x - 1) : Nat) : Int) ≥ (((y - x) * (y - x) + 1 + 1 : Nat) : Int) := by
        exact_mod_cast hlt
      have e1 : ((z - x - 1 : Nat) : Int) = (z : Int) - x - 1 := by omega
      have e2 : ((y - x : Nat) : Int) = (y : Int) - x := by omega
      have h3' : ((3 * z * (y * y) : Nat) : Int) ≤ (((2 * y + q) * (y * y) : Nat) : Int) := by
        exact_mod_cast h3
      have h1' : ((q * (y * y) : Nat) : Int) ≤ (w : Int) := by exact_mod_cast h1
      have hx2' : (w : Int) < ((x : Int) + 1) * ((x : Int) + 1) * ((x : Int) + 1) := by
        exact_mod_cast hx2
      push_cast [e1, e2] at this h3' h1'
      -- `3y·(y(z - x - 1)) ≥ 3y·((y - x)² + 2)`
      have hm := Int.mul_le_mul_of_nonneg_left this (show (0 : Int) ≤ 3 * y by omega)
      have hd : (0 : Int) ≤ ((y : Int) - x) := by omega
      -- `d³ - 3d² + 3d = d·((d - 3/2)² + 3/4) ≥ 0`
      have hq3 : (0 : Int) ≤ ((y : Int) - x) * ((y : Int) - x) - 3 * ((y : Int) - x) + 3 := by
        have := cbrt_sq_nonneg (2 * ((y : Int) - x) - 3)
        grind
      have hk : (0 : Int) ≤ ((y : Int) - x) * (((y : Int) - x) * ((y : Int) - x) - 3 * ((y : Int) - x) + 3) :=
        Int.mul_nonneg hd hq3
      have hyd : (0 : Int) ≤ (y : Int) * ((y : Int) - x) := Int.mul_nonneg (by omega) hd
      grind
    · rw [show z - x - 1 = 0 by omega]; simp
  · subst hy0; simp

/-- The seed `⌊w / (3·12288²)⌋ + 8192`. -/
def cbrtSeed (w : Nat) : Nat := w / 452984832 + 8192

/-- Three steps from the seed: `⌊∛w⌋` or one more on `[2^39, 2^42)`. -/
def cbrtY3 (w : Nat) : Nat := cbrtStep w (cbrtStep w (cbrtStep w (cbrtSeed w)))

/-- The tangent at `p = 12288`: `3p²·x ≤ x³ + 2p³`, as `3p²·(x - 2p/3) ≤ x³`. -/
theorem cbrt_tangent (x : Nat) : 452984832 * (x - 8192) ≤ x * x * x := by
  by_cases hx : 8192 ≤ x
  · have e : ((x - 8192 : Nat) : Int) = (x : Int) - 8192 := by omega
    have h0 : (0 : Int) ≤ ((x : Int) - 12288) * ((x : Int) - 12288) * ((x : Int) + 24576) :=
      Int.mul_nonneg (cbrt_sq_nonneg _) (by omega)
    have : ((452984832 * (x - 8192) : Nat) : Int) ≤ ((x * x * x : Nat) : Int) := by
      rw [Int.natCast_mul, Int.natCast_mul, Int.natCast_mul, e]; grind
    exact Int.ofNat_le.1 this
  · rw [show x - 8192 = 0 by omega]; simp

/-- The seed is at least `⌊∛w⌋`. -/
theorem cbrtSeed_ge {w x : Nat} (hx : x * x * x ≤ w) : x ≤ cbrtSeed w := by
  unfold cbrtSeed
  have a := cbrt_tangent x
  have b : x - 8192 ≤ w / 452984832 :=
    (Nat.le_div_iff_mul_le (by decide)).2 (by rw [Nat.mul_comm]; omega)
  omega

theorem cbrtSeed_pos (w : Nat) : 0 < cbrtSeed w := by unfold cbrtSeed; omega

/-- On `2^13 ≤ x < 2^14` the seed is at most `1519` above `x = ⌊∛w⌋`. -/
theorem cbrtSeed_excess {w x : Nat} (hx2 : w < (x + 1) * (x + 1) * (x + 1)) (hlo : 8192 ≤ x)
    (hhi : x < 16384) : cbrtSeed w - x ≤ 1519 := by
  unfold cbrtSeed
  generalize hq : w / 452984832 = q
  have h1 : q * 452984832 ≤ w := hq ▸ Nat.div_mul_le_self w 452984832
  apply Nat.le_of_not_lt; intro hlt
  have hlt' : (1520 : Int) + x ≤ (q : Int) + 8192 := by omega
  have h1' : (q : Int) * 452984832 ≤ (w : Int) := by omega
  have hx2' : (w : Int) < ((x : Int) + 1) * ((x : Int) + 1) * ((x : Int) + 1) := by
    exact_mod_cast hx2
  -- `(x - p)² ≤ 4096²`, `x + 2p < 40960`, `x² < 2^28`
  have hs : ((x : Int) - 12288) * ((x : Int) - 12288) ≤ 4096 * 4096 := by
    have a : -4096 ≤ (x : Int) - 12288 := by omega
    have b : (x : Int) - 12288 ≤ 4096 := by omega
    by_cases hn : 0 ≤ (x : Int) - 12288
    · exact Int.mul_le_mul b b hn (by decide)
    · have := Int.mul_le_mul (show -((x : Int) - 12288) ≤ 4096 by omega)
        (show -((x : Int) - 12288) ≤ 4096 by omega) (by omega) (by decide)
      rwa [Int.neg_mul_neg] at this
  have hc : ((x : Int) - 12288) * ((x : Int) - 12288) * ((x : Int) + 24576) ≤
      4096 * 4096 * ((x : Int) + 24576) :=
    Int.mul_le_mul_of_nonneg_right hs (by omega)
  have hxx : (x : Int) * x ≤ 16384 * 16384 :=
    Int.mul_le_mul (by omega) (by omega) (by omega) (by decide)
  grind

/-- One step of the excess bound: from `y·(d' - 1) ≤ d² + 1`, `d ≤ D`, `y ≥ 2^13`. -/
theorem cbrt_contract {y d d' D : Nat} (hy : 8192 ≤ y) (hd : d ≤ D)
    (h : y * (d' - 1) ≤ d * d + 1) : d' ≤ (D * D + 1) / 8192 + 1 := by
  have b : 8192 * (d' - 1) ≤ y * (d' - 1) := Nat.mul_le_mul_right _ hy
  have c : d * d ≤ D * D := Nat.mul_le_mul hd hd
  have : d' - 1 ≤ (D * D + 1) / 8192 :=
    (Nat.le_div_iff_mul_le (by decide)).2 (by rw [Nat.mul_comm]; omega)
  omega

/-- Three Newton steps from the seed leave `⌊∛w⌋` or one more. -/
theorem cbrtY3_bounds {w x : Nat} (hx : x * x * x ≤ w) (hx2 : w < (x + 1) * (x + 1) * (x + 1))
    (hlo : 8192 ≤ x) (hhi : x < 16384) : x ≤ cbrtY3 w ∧ cbrtY3 w ≤ x + 1 := by
  have p0 := cbrtSeed_pos w
  have g0 := cbrtSeed_ge hx
  have e0 := cbrtSeed_excess hx2 hlo hhi
  have g1 := cbrtStep_ge (w := w) p0 hx
  have s1 := cbrtStep_excess hx2 g0
  have e1 := cbrt_contract (by omega) e0 s1
  have g2 := cbrtStep_ge (w := w) (show 0 < cbrtStep w (cbrtSeed w) by omega) hx
  have s2 := cbrtStep_excess hx2 g1
  have e2 := cbrt_contract (by omega) e1 s2
  have g3 := cbrtStep_ge (w := w) (show 0 < cbrtStep w (cbrtStep w (cbrtSeed w)) by omega) hx
  have s3 := cbrtStep_excess hx2 g2
  have e3 := cbrt_contract (by omega) e2 s3
  simp only [Nat.reduceMul, Nat.reduceAdd, Nat.reduceDiv] at e3
  unfold cbrtY3
  constructor <;> omega

/-! ## The last step, at full width -/

/-- One Newton step for `∛W` from `Y`, within `2^11` of `X = ⌊∛W⌋` (`Y ≥ 2^24`), lands on
`X` or `X + 1`. -/
theorem cbrt_final {W Y X : Nat} (h1 : X * X * X ≤ W) (h2 : W < (X + 1) * (X + 1) * (X + 1))
    (hY : 16777216 ≤ Y) (hc1 : Y ≤ X + 2048) (hc2 : X < Y + 2048) :
    X ≤ cbrtStep W Y ∧ cbrtStep W Y ≤ X + 1 := by
  refine ⟨cbrtStep_ge (by omega) h1, ?_⟩
  unfold cbrtStep
  generalize hq : W / (Y * Y) = q
  have hq1 : q * (Y * Y) ≤ W := hq ▸ Nat.div_mul_le_self W (Y * Y)
  apply Nat.le_of_not_lt; intro hlt
  have hz : 3 * (X + 2) ≤ 2 * Y + q := by omega
  have hz' : ((3 * (X + 2) * (Y * Y) : Nat) : Int) ≤ (((2 * Y + q) * (Y * Y) : Nat) : Int) := by
    exact_mod_cast Nat.mul_le_mul_right (Y * Y) hz
  have hq1' : ((q * (Y * Y) : Nat) : Int) ≤ (W : Int) := by exact_mod_cast hq1
  have h2' : (W : Int) < ((X : Int) + 1) * ((X : Int) + 1) * ((X : Int) + 1) := by exact_mod_cast h2
  push_cast at hz' hq1'
  -- `e = Y - (X + 1)`, `|e| ≤ 2049`
  have hs : ((Y : Int) - X - 1) * ((Y : Int) - X - 1) ≤ 2049 * 2049 := by
    by_cases hn : 0 ≤ (Y : Int) - X - 1
    · exact Int.mul_le_mul (by omega) (by omega) hn (by decide)
    · have := Int.mul_le_mul (show -((Y : Int) - X - 1) ≤ 2049 by omega)
        (show -((Y : Int) - X - 1) ≤ 2049 by omega) (by omega) (by decide)
      rwa [Int.neg_mul_neg] at this
  have hc : ((Y : Int) - X - 1) * ((Y : Int) - X - 1) * (2 * (Y : Int) + X + 1) ≤
      2049 * 2049 * (2 * (Y : Int) + X + 1) :=
    Int.mul_le_mul_of_nonneg_right hs (by omega)
  have hYY : 16777216 * (Y : Int) ≤ (Y : Int) * Y :=
    Int.mul_le_mul_of_nonneg_right (by omega) (by omega)
  grind

/-- `W / (Y·2^11)² = w·2^11 / y²` for `W = w·2^33`, `Y = y·2^11`: the last step from
`y·2^11` is `(y·2^12 + w·2^11 / y²) / 3`. -/
theorem cbrt_final_step (w y : Nat) :
    cbrtStep (w * 8589934592) (y * 2048) = (y * 4096 + w * 2048 / (y * y)) / 3 := by
  unfold cbrtStep
  have : w * 8589934592 / (y * 2048 * (y * 2048)) = w * 2048 / (y * y) := by
    rw [show w * 8589934592 = w * 2048 * 4194304 by omega,
      show y * 2048 * (y * 2048) = y * y * 4194304 by grind]
    exact Nat.mul_div_mul_right _ _ (by decide)
  rw [this]; congr 2; omega

/-! ## Rounding -/

/-- Rounding `∛(W/8)` from `X = ⌊∛W⌋` (`W` even): `F = (X + 1) / 2` is the integer
nearest `∛(W/8)`, as `(2F - 1)³ < W < (2F + 1)³`. -/
theorem cbrt_round {W X : Nat} (h1 : X * X * X ≤ W) (h2 : W < (X + 1) * (X + 1) * (X + 1))
    (hW : W % 2 = 0) (hX : 1 ≤ X) :
    (2 * ((X + 1) / 2) - 1) * (2 * ((X + 1) / 2) - 1) * (2 * ((X + 1) / 2) - 1) < W ∧
      W < (2 * ((X + 1) / 2) - 1 + 2) * (2 * ((X + 1) / 2) - 1 + 2) *
        (2 * ((X + 1) / 2) - 1 + 2) := by
  rcases Nat.mod_two_eq_zero_or_one X with hp | hp
  · -- `X` even: `2F - 1 = X - 1`
    have e : 2 * ((X + 1) / 2) - 1 = X - 1 := by omega
    rw [e, show X - 1 + 2 = X + 1 by omega]
    exact ⟨Nat.lt_of_lt_of_le (cbrt_cube_lt (by omega)) h1, h2⟩
  · -- `X` odd: `2F - 1 = X`, and the odd cube `X³` is not the even `W`
    have e : 2 * ((X + 1) / 2) - 1 = X := by omega
    rw [e]
    refine ⟨?_, Nat.lt_of_lt_of_le h2 (cbrt_cube_le (by omega))⟩
    have odd : X * X * X % 2 = 1 := by
      rw [Nat.mul_mod, Nat.mul_mod X X, hp]
    omega

/-- A number within less than half a unit of `F·2^k` rounds (`k` bits off, nearest, ties
to even) to `F`. -/
theorem cbrt_shiftRightRNE_near {x F k : Nat} (hk : 0 < k) (h1 : F * 2 ^ k < x + 2 ^ (k - 1))
    (h2 : x < F * 2 ^ k + 2 ^ (k - 1)) : shiftRightRNE x k = F := by
  rw [Ieee754.Binary64.shiftRightRNE_eq_add x hk]
  have hp : 2 ^ k = 2 * 2 ^ (k - 1) := by rw [← Nat.pow_succ']; congr 1; omega
  have hA := Nat.two_pow_pos (k - 1)
  have hP := Nat.two_pow_pos k
  by_cases hx : F * 2 ^ k ≤ x
  · have hq : x / 2 ^ k = F :=
      Nat.div_eq_of_lt_le hx (by rw [Nat.succ_mul]; omega)
    have hr : x % 2 ^ k = x - F * 2 ^ k := by
      rw [Nat.mod_eq_sub_mul_div, hq, Nat.mul_comm]
    rw [hq, hr, ite_eq_right (by omega)]; rfl
  · have hF : 1 ≤ F := by
      apply Nat.pos_of_ne_zero; intro h0; subst h0; omega
    have hs : (F - 1) * 2 ^ k + 2 ^ k = F * 2 ^ k := by
      rw [← Nat.succ_mul, Nat.succ_eq_add_one, Nat.sub_add_cancel hF]
    have hq : x / 2 ^ k = F - 1 :=
      Nat.div_eq_of_lt_le (by omega) (by rw [Nat.succ_mul]; omega)
    have hr : x % 2 ^ k = x - (F - 1) * 2 ^ k := by
      rw [Nat.mod_eq_sub_mul_div, hq, Nat.mul_comm]
    rw [hq, hr, ite_eq_left (by omega)]
    omega

/-- The model's rounding of a cube root: with `r = ⌊∛(N·8^t)⌋` (`t ≥ 1`) and its sticky
bit, `2r + s` rounded to `t + 1` fewer bits (nearest, ties to even) is the integer `F`
nearest `∛N`, which `(2F - 1)³ < 8N < (2F + 1)³` pins (`G = 2F - 1`). -/
theorem cbrt_rne {N F G t : Nat} (ht : 1 ≤ t) (hG : G + 1 = 2 * F)
    (h1 : G * G * G < 8 * N) (h2 : 8 * N < (G + 2) * (G + 2) * (G + 2)) :
    shiftRightRNE (2 * icbrt (N * 8 ^ t) +
        if icbrt (N * 8 ^ t) * icbrt (N * 8 ^ t) * icbrt (N * 8 ^ t) ≠ N * 8 ^ t then 1 else 0)
        (t + 1) = F := by
  have hA : 8 ^ t = 2 * 2 ^ (t - 1) * (2 * 2 ^ (t - 1)) * (2 * 2 ^ (t - 1)) := by
    rw [show 2 * 2 ^ (t - 1) = 2 ^ t by rw [← Nat.pow_succ']; congr 1; omega, ← Nat.pow_add,
      ← Nat.pow_add, show t + t + t = 3 * t by omega, Nat.pow_mul]
  have hK : 2 ^ (t + 1) = 4 * 2 ^ (t - 1) := by
    rw [show t + 1 = (t - 1) + 2 by omega, Nat.pow_add]; simp [Nat.mul_comm]
  have hH : 2 ^ (t + 1 - 1) = 2 * 2 ^ (t - 1) := by
    rw [show t + 1 - 1 = (t - 1) + 1 by omega, Nat.pow_succ, Nat.mul_comm]
  generalize hr : icbrt (N * 8 ^ t) = r
  obtain ⟨r1, r2⟩ := cbrt_icbrt_spec (N * 8 ^ t)
  rw [hr] at r1 r2
  rw [hA] at r1 r2 ⊢
  have hA0 := Nat.two_pow_pos (t - 1)
  generalize 2 ^ (t - 1) = A at *
  have eN : N * (2 * A * (2 * A) * (2 * A)) = 8 * N * (A * A * A) := by grind
  rw [eN] at r1 r2 ⊢
  have hAA : 0 < A * A * A := Nat.mul_pos (Nat.mul_pos hA0 hA0) hA0
  have lo : G * A ≤ r := by
    apply Nat.le_of_not_lt; intro hlt
    have a : (r + 1) * (r + 1) * (r + 1) ≤ (G * A) * (G * A) * (G * A) := cbrt_cube_le hlt
    have b : (G * A) * (G * A) * (G * A) < 8 * N * (A * A * A) := by
      rw [show (G * A) * (G * A) * (G * A) = G * G * G * (A * A * A) by grind]
      exact Nat.mul_lt_mul_of_pos_right h1 hAA
    omega
  have hi : r < (G + 2) * A := by
    apply Nat.lt_of_not_le; intro hle
    have a : ((G + 2) * A) * ((G + 2) * A) * ((G + 2) * A) ≤ r * r * r := cbrt_cube_le hle
    have b : 8 * N * (A * A * A) < ((G + 2) * A) * ((G + 2) * A) * ((G + 2) * A) := by
      rw [show ((G + 2) * A) * ((G + 2) * A) * ((G + 2) * A) =
        (G + 2) * (G + 2) * (G + 2) * (A * A * A) by grind]
      exact Nat.mul_lt_mul_of_pos_right h2 hAA
    omega
  -- no tie: `2r + s = G·2A` would make `8N` the odd cube `G³`
  have notie : ¬ (2 * r + (if r * r * r ≠ 8 * N * (A * A * A) then 1 else 0) = 2 * (G * A)) := by
    intro e
    by_cases hs : r * r * r ≠ 8 * N * (A * A * A)
    · rw [ite_eq_left hs] at e; omega
    · rw [ite_eq_right hs] at e
      have hr' : r = G * A := by omega
      have hs' : r * r * r = 8 * N * (A * A * A) := Decidable.of_not_not hs
      rw [hr', show (G * A) * (G * A) * (G * A) = G * G * G * (A * A * A) by grind] at hs'
      have := Nat.eq_of_mul_eq_mul_right hAA hs'
      omega
  have hFA : F * (4 * A) = 2 * (G * A) + 2 * A := by
    have : F * (4 * A) = (2 * F) * (2 * A) := by grind
    rw [this, ← hG]; grind
  have hGA : (G + 2) * A = G * A + 2 * A := by grind
  apply cbrt_shiftRightRNE_near (by omega)
  · rw [hK, hH, hFA]
    have := Nat.le_add_right (2 * r) (if r * r * r ≠ 8 * N * (A * A * A) then 1 else 0)
    omega
  · rw [hK, hH, hFA]
    have : (if r * r * r ≠ 8 * N * (A * A * A) then 1 else 0) ≤ 1 := by split <;> omega
    omega

end Builtins.Float
