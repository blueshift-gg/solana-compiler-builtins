import Ieee754.Binary64.IntConv

/-!
# binary64 to the 128-bit integers

The conversions from binary64 to `u128` and `i128`, on top of `Ieee754.Binary64`
(`decode`) and `Ieee754.Binary64.IntConv` (`truncNat`), as `toNat64Sat`/`toInt64Sat` state
the 64-bit ones:

* `toNat128Sat`: `f64 → u128` (`__fixunsdfti`), Rust's saturating `as u128`: truncation
  toward zero, NaN and negatives to 0, `≥ 2^128` (and `+∞`) to `u128::MAX`.
* `toInt128Sat`: `f64 → i128` (`__fixdfti`), Rust's saturating `as i128`: truncation toward
  zero, NaN to 0, values `≥ 2^127` (and `+∞`) to `i128::MAX`, values `≤ -2^127` (and `-∞`)
  to `i128::MIN`.

The result is a `BitVec 128`, the two's complement for `i128`. `lake exe ieee-check`
compares both with a reference built from the host's `Float` (`Float.floor` and
`Float.toUInt64` on the two 64-bit halves).
-/

namespace Ieee754.Binary64

/-- `f64 → u128`, Rust's saturating `as u128` (`__fixunsdfti`): truncate toward zero; NaN
and negative values (and `-∞`) give 0; values `≥ 2^128` and `+∞` give `u128::MAX`. -/
def toNat128Sat (a : Bits) : BitVec 128 :=
  match decode a with
  | .nan => 0
  | .zero _ => 0
  | .inf s => if s then 0 else BitVec.allOnes 128
  | .finite s m e =>
    if s then 0
    else
      let v := truncNat m e
      if 2 ^ 128 ≤ v then BitVec.allOnes 128 else BitVec.ofNat 128 v

/-- `f64 → i128`, Rust's saturating `as i128` (`__fixdfti`): truncate toward zero; NaN
gives 0; magnitudes `≥ 2^127` (and `±∞`) give `i128::MAX` or `i128::MIN` by the sign (so
`-2^127`, which fits, gives `i128::MIN` too). -/
def toInt128Sat (a : Bits) : BitVec 128 :=
  match decode a with
  | .nan => 0
  | .zero _ => 0
  | .inf s => if s then BitVec.ofNat 128 (2 ^ 127) else BitVec.ofNat 128 (2 ^ 127 - 1)
  | .finite s m e =>
    let v := truncNat m e
    if 2 ^ 127 ≤ v then (if s then BitVec.ofNat 128 (2 ^ 127) else BitVec.ofNat 128 (2 ^ 127 - 1))
    else if s then -BitVec.ofNat 128 v else BitVec.ofNat 128 v

end Ieee754.Binary64
