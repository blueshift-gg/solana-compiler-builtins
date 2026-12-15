import Builtins.Float.Cbrtf.Impl
import Builtins.Float.CbrtMath

/-!
# `cbrtf`: the bytecode's Newton steps are `cbrtY3`

`cbrtfNewton_spec`: on `2^39 ≤ w < 2^42`, the bytecode's seed and three Newton steps
compute `cbrtSeed`, the steps and `cbrtY3` of `w.toNat` (`Builtins/Float/CbrtMath.lean`)
exactly: every iterate stays in `[2^13, 2^15)`, so no product or sum wraps around, and no
divisor is zero (`cbrtf_y0_ne` …).
-/

namespace Builtins.Float

open Ieee754.Binary64 (icbrt)

/-- A step `(2y + w / y²) / 3` from `y` with `y.toNat = Y`, `0 < Y < 2^16`, `w < 2^42`:
no wrap-around. -/
theorem cbrtf_step_toNat (w y : BitVec 64) {Y : Nat} (hY : y.toNat = Y) (h0 : 0 < Y)
    (h1 : Y < 65536) (hw : w.toNat < 4398046511104) :
    (cbrtfStep w y).toNat = cbrtStep w.toNat Y := by
  have hyy : (y * y).toNat = Y * Y := by
    rw [BitVec.toNat_mul, hY]; exact Nat.mod_eq_of_lt (by
      have := Nat.mul_lt_mul_of_lt_of_lt h1 h1; omega)
  have hpos : 0 < Y * Y := Nat.mul_pos h0 h0
  have hq : (w / (y * y)).toNat = w.toNat / (Y * Y) := by
    rw [BitVec.toNat_udiv, hyy]
  have hq' : w.toNat / (Y * Y) ≤ w.toNat := Nat.div_le_self _ _
  have hs : (y <<< 1).toNat = 2 * Y := by
    rw [BitVec.toNat_shiftLeft, hY, Nat.shiftLeft_eq]; simp only [Nat.pow_one]
    omega
  unfold cbrtfStep cbrtStep
  rw [BitVec.toNat_udiv, BitVec.toNat_add, hs, hq]
  simp only [BitVec.toNat_ofNat, Nat.reducePow, Nat.reduceMod]
  rw [Nat.mod_eq_of_lt (by omega)]

/-- The seed, the three Newton steps, and their bounds, on `2^39 ≤ w < 2^42`. -/
theorem cbrtfNewton_spec (w : BitVec 64) (h1 : 549755813888 ≤ w.toNat)
    (h2 : w.toNat < 4398046511104) :
    8192 ≤ (cbrtfY0 w).toNat ∧ (cbrtfY0 w).toNat < 65536 ∧
      8192 ≤ (cbrtfStep w (cbrtfY0 w)).toNat ∧ (cbrtfStep w (cbrtfY0 w)).toNat < 65536 ∧
      8192 ≤ (cbrtfStep w (cbrtfStep w (cbrtfY0 w))).toNat ∧
      (cbrtfStep w (cbrtfStep w (cbrtfY0 w))).toNat < 65536 ∧
      (cbrtfNewton w).toNat = cbrtY3 w.toNat := by
  obtain ⟨x1, x2⟩ := cbrt_icbrt_spec w.toNat
  generalize hx : icbrt w.toNat = x at x1 x2
  have hlo : 8192 ≤ x := by
    apply Nat.le_of_not_lt; intro hlt
    have := cbrt_cube_le (show x + 1 ≤ 8192 by omega); omega
  have hhi : x < 16384 := by
    apply Nat.lt_of_not_le; intro hle
    have := cbrt_cube_le hle; omega
  -- the seed
  have e0 : (cbrtfY0 w).toNat = cbrtSeed w.toNat := by
    unfold cbrtfY0
    rw [BitVec.toNat_add, BitVec.toNat_udiv]
    simp only [BitVec.toNat_ofNat, Nat.reducePow, Nat.reduceMod]
    unfold cbrtSeed
    exact Nat.mod_eq_of_lt (by omega)
  have g0 := cbrtSeed_ge x1
  have d0 := cbrtSeed_excess x2 hlo hhi
  have e1 := cbrtf_step_toNat w _ e0 (by omega) (by omega) h2
  have g1 := cbrtStep_ge (w := w.toNat) (y := cbrtSeed w.toNat) (by omega) x1
  have s1 := cbrtStep_excess x2 g0
  have d1 := cbrt_contract (by omega) d0 s1
  have e2 := cbrtf_step_toNat w _ e1 (by omega) (by omega) h2
  have g2 := cbrtStep_ge (w := w.toNat) (y := cbrtStep w.toNat (cbrtSeed w.toNat)) (by omega) x1
  have s2 := cbrtStep_excess x2 g1
  have d2 := cbrt_contract (by omega) d1 s2
  simp only [Nat.reduceMul, Nat.reduceAdd, Nat.reduceDiv] at d1 d2
  have e3 := cbrtf_step_toNat w _ e2 (by omega) (by omega) h2
  refine ⟨by omega, by omega, by omega, by omega, by omega, by omega, ?_⟩
  unfold cbrtfNewton cbrtY3; exact e3

theorem cbrtf_sq_ne {y : BitVec 64} (h1 : 8192 ≤ y.toNat) (h2 : y.toNat < 65536) :
    ¬ (y * y = 0#64) := by
  intro h
  have := congrArg BitVec.toNat h
  rw [BitVec.toNat_mul, Nat.mod_eq_of_lt (by
    have := Nat.mul_lt_mul_of_lt_of_lt h2 h2; omega)] at this
  simp only [BitVec.toNat_ofNat, Nat.zero_mod] at this
  have := Nat.mul_pos (show 0 < y.toNat by omega) (show 0 < y.toNat by omega)
  omega

/-- `cbrtY3` on `[2^39, 2^42)` is in `[2^13, 2^14]`. -/
theorem cbrtf_y3_bounds (w : BitVec 64) (h1 : 549755813888 ≤ w.toNat)
    (h2 : w.toNat < 4398046511104) :
    8192 ≤ (cbrtfNewton w).toNat ∧ (cbrtfNewton w).toNat ≤ 16384 := by
  rw [(cbrtfNewton_spec w h1 h2).2.2.2.2.2.2]
  obtain ⟨x1, x2⟩ := cbrt_icbrt_spec w.toNat
  generalize icbrt w.toNat = x at x1 x2
  have hlo : 8192 ≤ x := by
    apply Nat.le_of_not_lt; intro hlt
    have := cbrt_cube_le (show x + 1 ≤ 8192 by omega); omega
  have hhi : x < 16384 := by
    apply Nat.lt_of_not_le; intro hle
    have := cbrt_cube_le hle; omega
  have := cbrtY3_bounds x1 x2 hlo hhi
  omega

/-- The four divisors of the tail are never zero on `[2^39, 2^42)`. -/
theorem cbrtf_divs_ne (w : BitVec 64) (h1 : 549755813888 ≤ w.toNat)
    (h2 : w.toNat < 4398046511104) :
    ¬ (cbrtfY0 w * cbrtfY0 w = 0#64) ∧
      ¬ (cbrtfStep w (cbrtfY0 w) * cbrtfStep w (cbrtfY0 w) = 0#64) ∧
      ¬ (cbrtfStep w (cbrtfStep w (cbrtfY0 w)) * cbrtfStep w (cbrtfStep w (cbrtfY0 w)) = 0#64) ∧
      ¬ (cbrtfNewton w * cbrtfNewton w = 0#64) := by
  obtain ⟨a, b, c, d, e, f, -⟩ := cbrtfNewton_spec w h1 h2
  obtain ⟨g, h⟩ := cbrtf_y3_bounds w h1 h2
  exact ⟨cbrtf_sq_ne a b, cbrtf_sq_ne c d, cbrtf_sq_ne e f, cbrtf_sq_ne g (by omega)⟩

end Builtins.Float
