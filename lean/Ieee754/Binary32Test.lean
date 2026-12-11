import Ieee754.Binary32

/-!
# Sanity lemmas for the binary32 model

Each is checked by the kernel (`decide +kernel`, no `Lean.ofReduceBool`). Bit patterns are
in hex: `1.0 = 0x3f800000`, `2.0 = 0x40000000`, …. `lake exe ieee-check` is the randomized
comparison with the host's `Float32`.
-/

namespace Ieee754.Binary32Test

open Ieee754.Binary32

/-! ## Decoding and classification -/

theorem decode_one : decode 0x3f800000 = .finite false (2 ^ 23) (-23) := by decide +kernel
theorem decode_minSub : decode 0x00000001 = .finite false 1 (-149) := by decide +kernel
theorem decode_max : decode 0x7f7fffff = .finite false (2 ^ 24 - 1) 104 := by decide +kernel
theorem decode_negZero : decode 0x80000000 = .zero true := by decide +kernel
theorem decode_negInf : decode 0xff800000 = .inf true := by decide +kernel
theorem decode_sNaN : decode 0x7f800001 = .nan := by decide +kernel

theorem classify_examples : isNaN 0xffc00000 = true ∧ isInf 0xff800000 = true ∧
    isZero 0x80000000 = true ∧ isSubnormal 0x007fffff = true ∧ isNormal 0x00800000 = true ∧
    isFinite 0x7f7fffff = true ∧ isFinite 0x7f800000 = false := by decide +kernel

/-! ## Rounding -/

/-- `2^24 + 1` is a tie: to even (`2^24`); `2^24 + 3` rounds up to `2^24 + 4`. -/
theorem roundExact_ties : roundExact false (2 ^ 24 + 1) 0 = 0x4b800000 ∧
    roundExact false (2 ^ 24 + 3) 0 = 0x4b800002 := by decide +kernel

/-- `MAX + ulp(MAX)/2` (a tie whose round-up carries out of the top binade) is `+∞`;
just below it stays `MAX`. -/
theorem roundExact_overflow : roundExact false (2 ^ 25 - 1) 103 = 0x7f800000 ∧
    roundExact true (2 ^ 25 - 1) 103 = 0xff800000 ∧
    roundExact false (2 ^ 26 - 3) 102 = 0x7f7fffff := by decide +kernel

/-- Half the smallest subnormal rounds to `±0` (a tie, to even), `1.5 ·` it to two of it;
the largest subnormal plus half an ulp carries into `MIN_POSITIVE`. -/
theorem roundExact_subnormal : roundExact false 1 (-150) = 0x00000000 ∧
    roundExact true 1 (-150) = 0x80000000 ∧ roundExact false 3 (-150) = 0x00000002 ∧
    roundExact false (2 ^ 24 - 1) (-150) = 0x00800000 := by decide +kernel

/-- `1 / 3`, and `1 / 3 · 2^-140` (a subnormal), as rationals. -/
theorem roundRat_third : roundRat false 1 3 0 = 0x3eaaaaab ∧
    roundRat false 1 3 (-140) = 0x000000ab := by decide +kernel

/-! ## Arithmetic -/

/-- `0.1 + 0.2 = 0.3` in binary32 (`0x3e99999a`, the rounding of the exact sum). -/
theorem add_tenths : add 0x3dcccccd 0x3e4ccccd = 0x3e99999a := by decide +kernel

/-- `+0 + -0 = +0`, `1 - 1 = +0`, `∞ - ∞` is NaN. -/
theorem add_specials : add 0x00000000 0x80000000 = 0x00000000 ∧
    sub 0x3f800000 0x3f800000 = 0x00000000 ∧ isNaN (sub 0x7f800000 0x7f800000) = true := by
  decide +kernel

/-- `MAX · 2 = +∞`; `minSub · 0.5 = +0` (a tie, to even). -/
theorem mul_examples : mul 0x7f7fffff 0x40000000 = 0x7f800000 ∧
    mul 0x00000001 0x3f000000 = 0x00000000 := by decide +kernel

/-- `1 / 3`, `1 / 0 = +∞`, `0 / 0` is NaN. -/
theorem div_examples : div 0x3f800000 0x40400000 = 0x3eaaaaab ∧
    div 0x3f800000 0x00000000 = 0x7f800000 ∧ isNaN (div 0x00000000 0x00000000) = true := by
  decide +kernel

/-! ## Conversions -/

/-- f32 → f64 is exact: `1.5`, the smallest subnormal `2^-149`, `MAX`, `-0`, `-∞`; a
NaN stays a NaN. -/
theorem toBinary64_examples : toBinary64 0x3fc00000 = 0x3ff8000000000000 ∧
    toBinary64 0x00000001 = 0x36a0000000000000 ∧
    toBinary64 0x7f7fffff = 0x47efffffe0000000 ∧
    toBinary64 0x80000000 = 0x8000000000000000 ∧
    toBinary64 0xff800000 = 0xfff0000000000000 ∧
    Binary64.isNaN (toBinary64 0x7f800001) = true := by decide +kernel

/-- f64 → f32: `0.1` rounds to `0x3dcccccd`; `1 + 2^-24` is a tie (to even, `1`) and
`1 + 3 · 2^-24` rounds up; `f64::MAX` and `MAX32 + ulp/2` overflow to `+∞`; `2^-150` is a
tie to `+0`, just above it rounds to the smallest subnormal; a NaN stays a NaN. -/
theorem ofBinary64_examples : ofBinary64 0x3fb999999999999a = 0x3dcccccd ∧
    ofBinary64 0x3ff0000010000000 = 0x3f800000 ∧
    ofBinary64 0x3ff0000030000000 = 0x3f800002 ∧
    ofBinary64 0x7fefffffffffffff = 0x7f800000 ∧
    ofBinary64 0x47effffff0000000 = 0x7f800000 ∧
    ofBinary64 0x47efffffefffffff = 0x7f7fffff ∧
    ofBinary64 0x3690000000000000 = 0x00000000 ∧
    ofBinary64 0x3690000000000001 = 0x00000001 ∧
    ofBinary64 0xbff0000000000000 = 0xbf800000 ∧
    isNaN (ofBinary64 0x7ff0000000000001) = true := by decide +kernel

/-! ## Comparisons -/

/-- `+0 ≥ -0` but not `+0 > -0`; `2 > 1`; `-∞ < minSub`; NaN compares false. -/
theorem cmp_examples : ge 0x00000000 0x80000000 = true ∧ gt 0x00000000 0x80000000 = false ∧
    gt 0x40000000 0x3f800000 = true ∧ lt 0xff800000 0x00000001 = true ∧
    ge 0x7fc00000 0x7fc00000 = false ∧ eq 0x80000000 0x00000000 = true ∧
    unord 0x3f800000 0xffc00001 = true := by decide +kernel

end Ieee754.Binary32Test
