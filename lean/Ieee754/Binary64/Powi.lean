import Ieee754.Binary64

/-!
# IEEE-754 binary64: `powi`, raising to an integer power

`powi a b` (`__powidf2`, LLVM's `llvm.powi.f64.i32`, Rust's `f64::powi`) is not an IEEE
754 operation, and neither LLVM's LangRef ("the order of evaluation of multiplications
is not defined") nor Rust's documentation ("unspecified precision") pins its rounding.
Its meaning is an algorithm: compiler-rt's `__powidf2`, which upstream
`compiler_builtins` (`float/pow.rs`) computes too, square and multiply over the bits of
`|b|`, every product and the final reciprocal a correctly rounded binary64 operation
(`mul`, `div`):

```text
r = 1
loop { if b odd: r = r * a;  b /= 2 (toward zero);  if b == 0: break;  a = a * a }
result = if b < 0 { 1 / r } else { r }
```

`powiLoop` is that loop on `n = |b|` (the bits of `b /= 2` toward zero are those of
`|b| >>= 1`, and the parity of `b` is that of `|b|`); `|b| ≤ 2^31` has at most 32 bits,
so 32 rounds of fuel always reach the `break` (`powiLoop_fuel`). The result is the same
sequence of roundings, so it pins the result bit for bit; only a NaN's payload is free
(`AgreesNaN`, as for `mul` and `div`).
-/

namespace Ieee754.Binary64

/-- `1.0`. -/
def oneBits : Bits := 0x3ff0000000000000

/-- `k` rounds of compiler-rt's loop from the power `a`, the accumulator `r` and the
exponent bits `n` left: `r = r * a` for an odd `n`, then stop if `n / 2 = 0`, else
`a = a * a` and go on with `n / 2`. -/
def powiLoop : Nat → Bits → Bits → Nat → Bits
  | 0, _, r, _ => r
  | k + 1, a, r, n =>
    let r := if n % 2 = 1 then mul r a else r
    if n / 2 = 0 then r else powiLoop k (mul a a) r (n / 2)

/-- `a^b` for an `i32` `b`, as compiler-rt's `__powidf2` computes it: square and multiply
over the bits of `|b|` from `r = 1`, then `1 / r` for a negative `b`. -/
def powi (a : Bits) (b : BitVec 32) : Bits :=
  let r := powiLoop 32 a oneBits b.toInt.natAbs
  if b.toInt < 0 then div oneBits r else r

/-- More fuel than the bits of `n` changes nothing: `32` rounds cover every `|b|`. -/
theorem powiLoop_fuel (k : Nat) (a r : Bits) {n : Nat} (h : n < 2 ^ k) :
    powiLoop (k + 1) a r n = powiLoop k a r n := by
  induction k generalizing a r n with
  | zero =>
    have : n = 0 := by omega
    subst this; rfl
  | succ k ih =>
    show (let r := if n % 2 = 1 then mul r a else r
          if n / 2 = 0 then r else powiLoop (k + 1) (mul a a) r (n / 2)) =
         (let r := if n % 2 = 1 then mul r a else r
          if n / 2 = 0 then r else powiLoop k (mul a a) r (n / 2))
    dsimp only
    split
    · rfl
    · have : n / 2 < 2 ^ k := by rw [Nat.pow_succ] at h; omega
      exact ih _ _ this

end Ieee754.Binary64
