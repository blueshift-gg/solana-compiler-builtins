import Ieee754.Binary64

/-!
# IEEE-754 binary64: square root

`sqrt`, IEEE 754-2019 §5.4.1 `squareRoot` (C's `sqrt`, LLVM's `llvm.sqrt.f64`), on top of
the reference model (`Ieee754.Binary64`), computed as every operation there is: the exact
result, rounded once.

* `+0`, `-0` and `+∞` are their own square roots; a NaN, `-∞` and every negative finite
  number give a NaN (§7.2: the canonical `nanBits` here; the builtin spec accepts any
  quiet NaN, `AgreesQNaN` of `Ieee754.Binary64.MinMax`).
* A positive finite `m · 2^e` is written `n · 2^(e - k)` with `n = m · 2^k` and `e - k`
  even (`k` is `sqrtExtra` or one more), so its square root is `√n · 2^((e - k) / 2)`.
  The integer square root `r = ⌊√n⌋` (`Nat.sqrt`, Lean core's, with
  `r² ≤ n < (r + 1)²`) and a sticky bit (`r² ≠ n`, the root is inexact) round it to
  nearest, ties to even (`roundNearestEven`). That is exact because `n ≥ 2^110` makes
  `r ≥ 2^55`, more than two bits beyond the 53 kept (the module doc of
  `Ieee754.Binary64`). A square root is never a tie, and the result is always normal
  (the smallest is `√(2^-1074) = 2^-537`) and finite.

`lake exe ieee-check` compares it with the host's `sqrt`.
-/

namespace Ieee754.Binary64

/-- The scaling of the significand in `sqrt`: `n = m · 2^k`, `k = sqrtExtra` or one more,
so `n ≥ 2^110` and the integer root has at least 56 bits. -/
def sqrtExtra : Nat := 110

/-- IEEE 754-2019 `squareRoot` (`sqrt`): correctly rounded (nearest, ties to even); `±0`
and `+∞` unchanged; NaN for a NaN, `-∞` or any negative finite number. -/
def sqrt (a : Bits) : Bits :=
  match decode a with
  | .nan => nanBits
  | .inf s => if s then nanBits else infBits false
  | .zero s => zeroBits s
  | .finite s m e =>
    if s then nanBits
    else
      let k := if e % 2 = 0 then sqrtExtra else sqrtExtra + 1
      let n := m * 2 ^ k
      let r := Nat.sqrt n
      roundNearestEven false r ((e - k) / 2) (r * r ≠ n)

end Ieee754.Binary64
