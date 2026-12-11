import Ieee754.Binary64.RoundToInt

/-!
# Sanity lemmas for `roundToIntegral`

Kernel-checked (`decide +kernel`) examples of `floor`, `ceil`, `trunc`, `round` and
`roundEven`, on the cases that tell the directions apart: signed zeros, halves (ties),
the carry into the next binade, `|x| ≥ 2^52`, subnormals, infinities and NaN.
`lake exe ieee-check` is the randomized comparison with the host's libm. Bit patterns:
`0.5 = 0x3fe0…`, `1 = 0x3ff0…`, `1.5 = 0x3ff8…`, `2 = 0x4000…`, `2.5 = 0x4004…`,
`3 = 0x4008…`, `-0 = 0x8000…`, `-1 = 0xbff0…`, `-2 = 0xc000…`, `-3 = 0xc008…`.
-/

namespace Ieee754.Test

open Ieee754.Binary64

/-- `2.5`: floor 2, ceil 3, trunc 2, round 3 (away), roundEven 2. -/
theorem roundToInt_two_and_half :
    floor 0x4004000000000000 = 0x4000000000000000 ∧
    ceil 0x4004000000000000 = 0x4008000000000000 ∧
    trunc 0x4004000000000000 = 0x4000000000000000 ∧
    round 0x4004000000000000 = 0x4008000000000000 ∧
    roundEven 0x4004000000000000 = 0x4000000000000000 := by decide +kernel

/-- `-2.5`: floor -3, ceil -2, trunc -2, round -3, roundEven -2. -/
theorem roundToInt_neg_two_and_half :
    floor 0xc004000000000000 = 0xc008000000000000 ∧
    ceil 0xc004000000000000 = 0xc000000000000000 ∧
    trunc 0xc004000000000000 = 0xc000000000000000 ∧
    round 0xc004000000000000 = 0xc008000000000000 ∧
    roundEven 0xc004000000000000 = 0xc000000000000000 := by decide +kernel

/-- `1.5`: roundEven 2 (the even neighbour is above). -/
theorem roundEven_one_and_half : roundEven 0x3ff8000000000000 = 0x4000000000000000 := by
  decide +kernel

/-- `-0.5`: floor -1, ceil -0, trunc -0, round -1, roundEven -0. -/
theorem roundToInt_neg_half :
    floor 0xbfe0000000000000 = 0xbff0000000000000 ∧
    ceil 0xbfe0000000000000 = 0x8000000000000000 ∧
    trunc 0xbfe0000000000000 = 0x8000000000000000 ∧
    round 0xbfe0000000000000 = 0xbff0000000000000 ∧
    roundEven 0xbfe0000000000000 = 0x8000000000000000 := by decide +kernel

/-- `0.25`: floor +0, ceil 1, round +0; `-0.25`: floor -1, ceil -0, round -0. -/
theorem roundToInt_quarter :
    floor 0x3fd0000000000000 = 0x0000000000000000 ∧
    ceil 0x3fd0000000000000 = 0x3ff0000000000000 ∧
    round 0x3fd0000000000000 = 0x0000000000000000 ∧
    floor 0xbfd0000000000000 = 0xbff0000000000000 ∧
    ceil 0xbfd0000000000000 = 0x8000000000000000 ∧
    round 0xbfd0000000000000 = 0x8000000000000000 := by decide +kernel

/-- The largest double below 1 (`0x3fef…f`): round and roundEven 1, trunc +0. -/
theorem roundToInt_below_one :
    round 0x3fefffffffffffff = 0x3ff0000000000000 ∧
    roundEven 0x3fefffffffffffff = 0x3ff0000000000000 ∧
    trunc 0x3fefffffffffffff = 0x0000000000000000 := by decide +kernel

/-- The largest double below 2 (`0x3fff…f`): ceil 2 (a carry into the next binade),
floor 1; its negation: floor -2, ceil -1. -/
theorem roundToInt_carry :
    ceil 0x3fffffffffffffff = 0x4000000000000000 ∧
    floor 0x3fffffffffffffff = 0x3ff0000000000000 ∧
    floor 0xbfffffffffffffff = 0xc000000000000000 ∧
    ceil 0xbfffffffffffffff = 0xbff0000000000000 := by decide +kernel

/-- `2^52 - 0.5` (`0x432f…f`, the last value with a fraction): roundEven `2^52` (a tie
from an odd integer), round `2^52`, floor `2^52 - 1`. -/
theorem roundToInt_last_fraction :
    roundEven 0x432fffffffffffff = 0x4330000000000000 ∧
    round 0x432fffffffffffff = 0x4330000000000000 ∧
    floor 0x432fffffffffffff = 0x432ffffffffffffe := by decide +kernel

/-- `2^52 + 1` and `1e300` are integers: unchanged by every direction. -/
theorem roundToInt_integers :
    floor 0x4330000000000001 = 0x4330000000000001 ∧
    ceil 0xc330000000000001 = 0xc330000000000001 ∧
    roundEven 0x7e37e43c8800759c = 0x7e37e43c8800759c ∧
    round 0xfe37e43c8800759c = 0xfe37e43c8800759c := by decide +kernel

/-- Signed zeros and subnormals: `floor(-0) = -0`, `ceil(+0) = +0`, `floor(minSub) = +0`,
`floor(-minSub) = -1`, `ceil(minSub) = 1`, `ceil(-minSub) = -0`, `round(-minSub) = -0`. -/
theorem roundToInt_zeros_subnormals :
    floor 0x8000000000000000 = 0x8000000000000000 ∧
    ceil 0x0000000000000000 = 0x0000000000000000 ∧
    floor 0x0000000000000001 = 0x0000000000000000 ∧
    floor 0x8000000000000001 = 0xbff0000000000000 ∧
    ceil 0x0000000000000001 = 0x3ff0000000000000 ∧
    ceil 0x8000000000000001 = 0x8000000000000000 ∧
    round 0x8000000000000001 = 0x8000000000000000 := by decide +kernel

/-- `±∞` are unchanged; a NaN gives a NaN. -/
theorem roundToInt_specials :
    floor 0xfff0000000000000 = 0xfff0000000000000 ∧
    roundEven 0x7ff0000000000000 = 0x7ff0000000000000 ∧
    isNaN (trunc 0x7ff0000000000001) = true ∧
    isNaN (ceil 0xfff8000000000000) = true := by decide +kernel

end Ieee754.Test
