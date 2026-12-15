import Ieee754.Binary32.IntConv

/-!
# binary32 to the 128-bit integers

The conversions from binary32 to `u128` and `i128`, on top of `Ieee754.Binary32`
(`decode`) and `Ieee754.Binary32.IntConv` (`truncNat`), as `toNat64Sat`/`toInt64Sat` state
the 64-bit ones:

* `toNat128Sat`: `f32 → u128` (`__fixunssfti`), Rust's saturating `as u128`: truncation
  toward zero, NaN and negatives to 0, `+∞` to `u128::MAX` (every finite binary32 is
  below `2^128`; the saturation case is stated anyway, as for binary64).
* `toInt128Sat`: `f32 → i128` (`__fixsfti`), Rust's saturating `as i128`: truncation toward
  zero, NaN to 0, values `≥ 2^127` (and `+∞`) to `i128::MAX`, values `≤ -2^127` (and `-∞`)
  to `i128::MIN`.

The result is a `BitVec 128`, the two's complement for `i128`. `lake exe ieee-check`
compares both with a reference built from the host's `Float32`.
-/

namespace Ieee754.Binary32

/-- `f32 → u128`, Rust's saturating `as u128` (`__fixunssfti`): truncate toward zero; NaN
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

/-- `f32 → i128`, Rust's saturating `as i128` (`__fixsfti`): truncate toward zero; NaN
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

end Ieee754.Binary32
