import Ieee754.Binary32.RoundToInt

/-!
# Sanity lemmas for the binary32 `roundToIntegral`

Kernel-checked (`decide +kernel`) examples of `Binary32.floor`, `ceil`, `trunc`, `round`
and `roundEven`, on the cases that tell the directions apart: signed zeros, halves (ties),
the carry into the next binade, `|x| ≥ 2^23`, subnormals, infinities and NaN.
`lake exe ieee-check` is the randomized comparison with the host's libm. Bit patterns:
`0.25 = 0x3e80…`, `0.5 = 0x3f00…`, `1 = 0x3f80…`, `1.5 = 0x3fc0…`, `2 = 0x4000…`,
`2.5 = 0x4020…`, `3 = 0x4040…`, `-0 = 0x8000…`, `-1 = 0xbf80…`, `-2 = 0xc000…`,
`-3 = 0xc040…`.
-/

namespace Ieee754.Test32Round

open Ieee754.Binary32

/-- `2.5`: floor 2, ceil 3, trunc 2, round 3 (away), roundEven 2. -/
theorem roundToInt32_two_and_half :
    floor 0x40200000 = 0x40000000 ∧ ceil 0x40200000 = 0x40400000 ∧
    trunc 0x40200000 = 0x40000000 ∧ round 0x40200000 = 0x40400000 ∧
    roundEven 0x40200000 = 0x40000000 := by decide +kernel

/-- `-2.5`: floor -3, ceil -2, trunc -2, round -3, roundEven -2. -/
theorem roundToInt32_neg_two_and_half :
    floor 0xc0200000 = 0xc0400000 ∧ ceil 0xc0200000 = 0xc0000000 ∧
    trunc 0xc0200000 = 0xc0000000 ∧ round 0xc0200000 = 0xc0400000 ∧
    roundEven 0xc0200000 = 0xc0000000 := by decide +kernel

/-- `1.5`: roundEven 2 (the even neighbour is above). -/
theorem roundEven32_one_and_half : roundEven 0x3fc00000 = 0x40000000 := by decide +kernel

/-- `-0.5`: floor -1, ceil -0, trunc -0, round -1, roundEven -0. -/
theorem roundToInt32_neg_half :
    floor 0xbf000000 = 0xbf800000 ∧ ceil 0xbf000000 = 0x80000000 ∧
    trunc 0xbf000000 = 0x80000000 ∧ round 0xbf000000 = 0xbf800000 ∧
    roundEven 0xbf000000 = 0x80000000 := by decide +kernel

/-- `0.25`: floor +0, ceil 1, round +0; `-0.25`: floor -1, ceil -0, round -0. -/
theorem roundToInt32_quarter :
    floor 0x3e800000 = 0x00000000 ∧ ceil 0x3e800000 = 0x3f800000 ∧
    round 0x3e800000 = 0x00000000 ∧ floor 0xbe800000 = 0xbf800000 ∧
    ceil 0xbe800000 = 0x80000000 ∧ round 0xbe800000 = 0x80000000 := by decide +kernel

/-- The largest float below 1 (`0x3f7fffff`): round and roundEven 1, trunc +0. -/
theorem roundToInt32_below_one :
    round 0x3f7fffff = 0x3f800000 ∧ roundEven 0x3f7fffff = 0x3f800000 ∧
    trunc 0x3f7fffff = 0x00000000 := by decide +kernel

/-- The largest float below 2 (`0x3fffffff`): ceil 2 (a carry into the next binade),
floor 1; its negation: floor -2, ceil -1. -/
theorem roundToInt32_carry :
    ceil 0x3fffffff = 0x40000000 ∧ floor 0x3fffffff = 0x3f800000 ∧
    floor 0xbfffffff = 0xc0000000 ∧ ceil 0xbfffffff = 0xbf800000 := by decide +kernel

/-- `2^23 - 0.5` (`0x4affffff`, the last value with a fraction): roundEven `2^23` (a tie
from an odd integer), round `2^23`, floor `2^23 - 1`. -/
theorem roundToInt32_last_fraction :
    roundEven 0x4affffff = 0x4b000000 ∧ round 0x4affffff = 0x4b000000 ∧
    floor 0x4affffff = 0x4afffffe := by decide +kernel

/-- `2^23 + 1` and `1e30` are integers: unchanged by every direction. -/
theorem roundToInt32_integers :
    floor 0x4b000001 = 0x4b000001 ∧ ceil 0xcb000001 = 0xcb000001 ∧
    roundEven 0x7149f2ca = 0x7149f2ca ∧ round 0xf149f2ca = 0xf149f2ca := by decide +kernel

/-- Signed zeros and subnormals: `floor(-0) = -0`, `ceil(+0) = +0`, `floor(minSub) = +0`,
`floor(-minSub) = -1`, `ceil(minSub) = 1`, `ceil(-minSub) = -0`, `round(-minSub) = -0`. -/
theorem roundToInt32_zeros_subnormals :
    floor 0x80000000 = 0x80000000 ∧ ceil 0x00000000 = 0x00000000 ∧
    floor 0x00000001 = 0x00000000 ∧ floor 0x80000001 = 0xbf800000 ∧
    ceil 0x00000001 = 0x3f800000 ∧ ceil 0x80000001 = 0x80000000 ∧
    round 0x80000001 = 0x80000000 := by decide +kernel

/-- `±∞` are unchanged; a NaN gives a NaN. -/
theorem roundToInt32_specials :
    floor 0xff800000 = 0xff800000 ∧ roundEven 0x7f800000 = 0x7f800000 ∧
    isNaN (trunc 0x7f800001) = true ∧ isNaN (ceil 0xffc00000) = true := by decide +kernel

end Ieee754.Test32Round
