import Builtins.Float.Sqrt.Steps
import Builtins.Float.SqrtMath

/-!
# `sqrt`, `sqrtf`: the bytecode's Newton steps are `sqrtY3`

`sqrtNewtonBV_spec`: on any 64-bit `h`, the bytecode's seed and three Newton steps
(`y2 + h / y2` before the last halving, and after it) compute `sqrtY2`/`sqrtY3` of
`h.toNat` (`Builtins/Float/SqrtMath.lean`) exactly: no step wraps around
(`Builtins/Float/Sqrt/Steps.lean`). `sqrtNewtonBV` is that expression, as both
transcriptions (`sqrtTail`, `sqrtfImpl`) use.
-/

namespace Builtins.Float

/-- The seed and three Newton steps on `h`, the last one before its halving:
`y2 + h / y2`. -/
def sqrtNewtonBV (h : BitVec 64) : BitVec 64 :=
  let y0 := h / 0xc000000#64 + 0x3000000#64
  let y1 := (y0 + h / y0) >>> 1
  let y2 := (y1 + h / y1) >>> 1
  y2 + h / y2

theorem sqrt_seed_toNat (h : BitVec 64) :
    (h / 201326592#64 + 50331648#64).toNat = sqrtSeed h.toNat := by
  have h2 : h.toNat / 201326592 ≤ 2 ^ 64 / 201326592 := Nat.div_le_div_right (Nat.le_of_lt h.isLt)
  rw [BitVec.toNat_add, BitVec.toNat_udiv]
  simp only [BitVec.toNat_ofNat, Nat.reducePow, Nat.reduceMod]
  rw [Nat.mod_eq_of_lt (by omega)]
  rfl

theorem sqrt_half_toNat (x : BitVec 64) : (x >>> 1).toNat = x.toNat / 2 := by
  rw [BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow, Nat.pow_one]

theorem sqrtNewtonBV_spec (h : BitVec 64) :
    (sqrtNewtonBV h).toNat = sqrtY2 h.toNat + h.toNat / sqrtY2 h.toNat ∧
      (sqrtNewtonBV h >>> 1).toNat = sqrtY3 h.toNat := by
  dsimp only [sqrtNewtonBV]
  have ⟨a0, b0⟩ := sqrt_seed_bounds h
  have e0 := sqrt_seed_toNat h
  generalize h / 201326592#64 + 50331648#64 = y0 at *
  have ⟨s1, c1, d1⟩ := sqrt_step_bounds h y0 50331648 91676300629 (by decide) a0 b0 (by decide)
  have ⟨a1, b1⟩ := sqrt_half_bounds _ _ _ c1 d1
  have e1 : ((y0 + h / y0) >>> 1).toNat = sqrtStep h.toNat (sqrtSeed h.toNat) := by
    rw [sqrt_half_toNat, s1, e0]; rfl
  generalize (y0 + h / y0) >>> 1 = y1 at *
  have ⟨s2, c2, d2⟩ := sqrt_step_bounds h y1 25165824 229170000000 (by decide) (by omega)
    (by omega) (by decide)
  have ⟨a2, b2⟩ := sqrt_half_bounds _ _ _ c2 d2
  have e2 : ((y1 + h / y1) >>> 1).toNat = sqrtY2 h.toNat := by
    rw [sqrt_half_toNat, s2, e1]; rfl
  generalize (y1 + h / y1) >>> 1 = y2 at *
  have ⟨s3, _, _⟩ := sqrt_step_bounds h y2 12582912 1000000000000 (by decide) (by omega)
    (by omega) (by decide)
  refine ⟨by rw [s3, e2], ?_⟩
  rw [sqrt_half_toNat, s3, e2]; rfl

/-- `t &&& ~1` is `2·⌊t / 2⌋`. -/
theorem sqrtNewtonBV_den (h : BitVec 64) :
    (sqrtNewtonBV h &&& 0xfffffffffffffffe#64).toNat = 2 * sqrtY3 h.toNat := by
  rw [sqrt_and_even, ← sqrt_half_toNat, (sqrtNewtonBV_spec h).2, Nat.mul_comm]

end Builtins.Float
