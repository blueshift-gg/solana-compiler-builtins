import Ieee754.Binary64

/-!
# Sanity lemmas for the binary64 model

Each is checked by the kernel (`decide +kernel`, no `Lean.ofReduceBool`). Bit patterns
are written in hex: `1.0 = 0x3ff0000000000000`, `2.0 = 0x4000000000000000`, ….
`lake exe ieee-check` is the randomized comparison with the host.
-/

namespace Ieee754.Test

open Ieee754.Binary64

/-! ## Decoding -/

theorem decode_one : decode 0x3ff0000000000000 = .finite false (2 ^ 52) (-52) := by decide +kernel
theorem decode_minSub : decode 0x0000000000000001 = .finite false 1 (-1074) := by decide +kernel
theorem decode_negZero : decode 0x8000000000000000 = .zero true := by decide +kernel
theorem decode_negInf : decode 0xfff0000000000000 = .inf true := by decide +kernel
theorem decode_sNaN : decode 0x7ff0000000000001 = .nan := by decide +kernel

/-! ## Addition and subtraction -/

/-- `1 + 2 = 3`. -/
theorem add_one_two : add 0x3ff0000000000000 0x4000000000000000 = 0x4008000000000000 := by
  decide +kernel

/-- `0.1 + 0.2 = 0.30000000000000004`. -/
theorem add_tenths : add 0x3fb999999999999a 0x3fc999999999999a = 0x3fd3333333333334 := by
  decide +kernel

/-- `2^53 + 1 = 2^53` (a tie, to even). -/
theorem add_tie_down : add 0x4340000000000000 0x3ff0000000000000 = 0x4340000000000000 := by
  decide +kernel

/-- `2^53 + 3 = 2^53 + 4` (a tie, to even). -/
theorem add_tie_up : add 0x4340000000000000 0x4008000000000000 = 0x4340000000000002 := by
  decide +kernel

/-- `+0 + -0 = +0`, `-0 + -0 = -0`. -/
theorem add_zeros : add 0x0000000000000000 0x8000000000000000 = 0x0000000000000000 ∧
    add 0x8000000000000000 0x8000000000000000 = 0x8000000000000000 := by decide +kernel

/-- `1 - 1 = +0`, `-1 - -1 = +0`. -/
theorem sub_self : sub 0x3ff0000000000000 0x3ff0000000000000 = 0x0000000000000000 ∧
    sub 0xbff0000000000000 0xbff0000000000000 = 0x0000000000000000 := by decide +kernel

/-- `max + max = +∞`. -/
theorem add_overflow : add 0x7fefffffffffffff 0x7fefffffffffffff = 0x7ff0000000000000 := by
  decide +kernel

/-- `max + minSub = max`: the widest alignment (2098 bits) rounds back. -/
theorem add_far : add 0x7fefffffffffffff 0x0000000000000001 = 0x7fefffffffffffff := by
  decide +kernel

/-- `minNormal - minSub` is the largest subnormal (gradual underflow, exact). -/
theorem sub_subnormal : sub 0x0010000000000000 0x0000000000000001 = 0x000fffffffffffff := by
  decide +kernel

/-- `∞ - ∞` is NaN. -/
theorem sub_inf : isNaN (sub 0x7ff0000000000000 0x7ff0000000000000) = true := by decide +kernel

/-- `x + NaN` is NaN. -/
theorem add_nan : isNaN (add 0x3ff0000000000000 0x7ff0000000000001) = true := by decide +kernel

/-! ## Multiplication -/

/-- `1.5 · 1.5 = 2.25`. -/
theorem mul_exact : mul 0x3ff8000000000000 0x3ff8000000000000 = 0x4002000000000000 := by
  decide +kernel

/-- `minSub · 0.5 = +0` (a tie, to even 0), `minSub · 1.5 = 2 · minSub` (a tie, to
even 2), `-minSub · 0.5 = -0`. -/
theorem mul_underflow_ties : mul 0x0000000000000001 0x3fe0000000000000 = 0x0000000000000000 ∧
    mul 0x0000000000000001 0x3ff8000000000000 = 0x0000000000000002 ∧
    mul 0x8000000000000001 0x3fe0000000000000 = 0x8000000000000000 := by decide +kernel

/-- `max · 2 = +∞`. -/
theorem mul_overflow : mul 0x7fefffffffffffff 0x4000000000000000 = 0x7ff0000000000000 := by
  decide +kernel

/-- `∞ · 0` is NaN; `-∞ · 2 = -∞`; `-0 · 3 = -0`. -/
theorem mul_specials : isNaN (mul 0x7ff0000000000000 0x0000000000000000) = true ∧
    mul 0xfff0000000000000 0x4000000000000000 = 0xfff0000000000000 ∧
    mul 0x8000000000000000 0x4008000000000000 = 0x8000000000000000 := by decide +kernel

/-! ## Division -/

/-- `1 / 3 = 0.3333333333333333`. -/
theorem div_third : div 0x3ff0000000000000 0x4008000000000000 = 0x3fd5555555555555 := by
  decide +kernel

/-- `1 / 0 = +∞`, `-1 / 0 = -∞`, `0 / 0` and `∞ / ∞` are NaN, `1 / ∞ = +0`. -/
theorem div_specials : div 0x3ff0000000000000 0x0000000000000000 = 0x7ff0000000000000 ∧
    div 0xbff0000000000000 0x0000000000000000 = 0xfff0000000000000 ∧
    isNaN (div 0x0000000000000000 0x0000000000000000) = true ∧
    isNaN (div 0x7ff0000000000000 0x7ff0000000000000) = true ∧
    div 0x3ff0000000000000 0x7ff0000000000000 = 0x0000000000000000 := by decide +kernel

/-- `minSub / 2 = +0` (a tie, to even), `3 · minSub / 2 = 2 · minSub` (a tie, to even). -/
theorem div_subnormal_ties : div 0x0000000000000001 0x4000000000000000 = 0x0000000000000000 ∧
    div 0x0000000000000003 0x4000000000000000 = 0x0000000000000002 := by decide +kernel

/-! ## Conversions -/

/-- `u64 → f64`: `0 ↦ +0`, `2^53 + 1 ↦ 2^53` (tie), `2^53 + 3 ↦ 2^53 + 4` (tie),
`u64::MAX ↦ 2^64`. -/
theorem ofNat64_examples : ofNat64 0 = 0x0000000000000000 ∧
    ofNat64 0x20000000000001 = 0x4340000000000000 ∧
    ofNat64 0x20000000000003 = 0x4340000000000002 ∧
    ofNat64 0xffffffffffffffff = 0x43f0000000000000 := by decide +kernel

/-- `f64 → u64`, saturating: `NaN ↦ 0`, `-1 ↦ 0`, `-∞ ↦ 0`, `1.9 ↦ 1`, `2^63 ↦ 2^63`,
`2^64 ↦ u64::MAX`, `+∞ ↦ u64::MAX`. -/
theorem toNat64Sat_examples : toNat64Sat 0x7ff8000000000000 = 0 ∧
    toNat64Sat 0xbff0000000000000 = 0 ∧ toNat64Sat 0xfff0000000000000 = 0 ∧
    toNat64Sat 0x3ffe666666666666 = 1 ∧
    toNat64Sat 0x43e0000000000000 = 0x8000000000000000 ∧
    toNat64Sat 0x43f0000000000000 = 0xffffffffffffffff ∧
    toNat64Sat 0x7ff0000000000000 = 0xffffffffffffffff := by decide +kernel

/-! ## Comparisons -/

/-- `+0 ≥ -0` but not `+0 > -0`; `2 > 1`; `-∞ < minSub`; NaN compares false. -/
theorem cmp_examples : ge 0x0000000000000000 0x8000000000000000 = true ∧
    gt 0x0000000000000000 0x8000000000000000 = false ∧
    gt 0x4000000000000000 0x3ff0000000000000 = true ∧
    lt 0xfff0000000000000 0x0000000000000001 = true ∧
    ge 0x7ff8000000000000 0x7ff8000000000000 = false ∧
    ge 0x3ff0000000000000 0x7ff8000000000000 = false := by decide +kernel

/-! ## Rounding with a sticky bit -/

/-- `(2^54 + 2) · 2^-2` with a sticky bit is just above the tie `2^52 + ½`: it rounds
up; without the sticky bit it is the tie and rounds to even (down). -/
theorem roundNearestEven_sticky :
    roundNearestEven false (2 ^ 54 + 2) (-2 - 52) true = 0x3ff0000000000001 ∧
    roundNearestEven false (2 ^ 54 + 2) (-2 - 52) false = 0x3ff0000000000000 := by
  decide +kernel

/-! ## Carries into the next binade: overflow and `MIN_POSITIVE` -/

/-- `MAX + ulp(MAX)/2` is a tie whose round-up carries out of the top binade: `+∞`.
`MAX + ulp(MAX)/4` stays `MAX`. -/
theorem add_overflow_carry : add 0x7fefffffffffffff 0x7c90000000000000 = 0x7ff0000000000000 ∧
    add 0x7fefffffffffffff 0x7c80000000000000 = 0x7fefffffffffffff := by decide +kernel

/-- `MAX · (1 + ulp)` rounds up past `MAX`: `+∞` (carry, then overflow). -/
theorem mul_overflow_carry : mul 0x7fefffffffffffff 0x3ff0000000000001 = 0x7ff0000000000000 := by
  decide +kernel

/-- Subnormal results that round up into `MIN_POSITIVE` (`0x0010000000000000`):
`maxSub + minSub` (exact), `maxSub · (1 + ulp)` and `MIN_POSITIVE · (1 - 2^-53)`
(both round up across the subnormal/normal boundary). -/
theorem round_to_minPositive : add 0x000fffffffffffff 0x0000000000000001 = 0x0010000000000000 ∧
    mul 0x000fffffffffffff 0x3ff0000000000001 = 0x0010000000000000 ∧
    mul 0x0010000000000000 0x3fefffffffffffff = 0x0010000000000000 := by decide +kernel

/-- `MIN_POSITIVE / (1 + ulp)` rounds down to the largest subnormal, and
`1 / MAX` rounds to the subnormal `2^-1024`. -/
theorem div_below_minPositive : div 0x0010000000000000 0x3ff0000000000001 = 0x000fffffffffffff ∧
    div 0x3ff0000000000000 0x7fefffffffffffff = 0x0004000000000000 := by decide +kernel

end Ieee754.Test
