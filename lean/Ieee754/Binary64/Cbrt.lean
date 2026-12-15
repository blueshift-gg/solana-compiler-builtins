import Ieee754.Binary64

/-!
# IEEE-754 binary64: cube root

`cbrt` (C's `cbrt`), on top of the reference model (`Ieee754.Binary64`), computed as every
operation there is: the exact result, rounded once. C only asks `cbrt` for a
"real cube root" (libm's is not correctly rounded); this model is the correctly rounded
one (IEEE 754-2019 §9.2 `rootn(x, 3)`, nearest, ties to even), which is stronger.

* `+0`, `-0`, `+∞` and `-∞` are their own cube roots; a NaN gives a NaN (§7.2: the
  canonical `nanBits` here; the builtin specs accept any quiet NaN).
* A finite `(-1)^s · m · 2^e` is written `(-1)^s · n · 2^(e - k)` with `n = m · 2^k` and
  `3 ∣ e - k` (`k` is `cbrtExtra` plus `(e - cbrtExtra) mod 3`), so its cube root is
  `(-1)^s · ∛n · 2^((e - k) / 3)`: `cbrt(-x) = -cbrt(x)`. The integer cube root
  `r = ⌊∛n⌋` (`icbrt`, with `r³ ≤ n < (r + 1)³`) and a sticky bit (`r³ ≠ n`, the root is
  inexact) round it to nearest, ties to even (`roundNearestEven`). That is exact because
  `n ≥ 2^165` makes `r ≥ 2^55`, more than two bits beyond the 53 kept (the module doc of
  `Ieee754.Binary64`). A cube root is never a tie (that would make `m · 2^e` the cube of
  an odd multiple of half an ulp, with more than 53 significant bits), and the result is
  always normal and finite (`2^-358 ≤ |cbrt x| < 2^342`).

`icbrt` is the bitwise (restoring) integer cube root: from the top bit down, keep a bit if
the cube stays at most `n`.

`lake exe ieee-check` checks `cbrt` against the definition of correct rounding, exactly
(the result's rounding interval holds the operand), and counts how often the host's libm
`cbrt` differs.
-/

namespace Ieee754.Binary64

/-- The restoring cube root: `cbrtGo n b r` tries the bits `2^(b-1)`, …, `1` on top of `r`,
keeping each one whose cube stays at most `n`. -/
def cbrtGo (n : Nat) : Nat → Nat → Nat
  | 0, r => r
  | b + 1, r =>
    let t := r + 2 ^ b
    cbrtGo n b (if t * t * t ≤ n then t else r)

/-- `⌊∛n⌋`: the `r` with `r³ ≤ n < (r + 1)³`. -/
def icbrt (n : Nat) : Nat := cbrtGo n (n.log2 / 3 + 1) 0

/-- The scaling of the significand in `cbrt`: `n = m · 2^k`, `k` is `cbrtExtra` plus
`(e - cbrtExtra) mod 3`, so `n ≥ 2^165` and the integer root has at least 56 bits. -/
def cbrtExtra : Nat := 165

/-- The cube root, correctly rounded (nearest, ties to even); `±0` and `±∞` unchanged;
NaN for a NaN. -/
def cbrt (a : Bits) : Bits :=
  match decode a with
  | .nan => nanBits
  | .inf s => infBits s
  | .zero s => zeroBits s
  | .finite s m e =>
    let k := cbrtExtra + ((e - cbrtExtra) % 3).toNat
    let n := m * 2 ^ k
    let r := icbrt n
    roundNearestEven s r ((e - k) / 3) (r * r * r ≠ n)

end Ieee754.Binary64
