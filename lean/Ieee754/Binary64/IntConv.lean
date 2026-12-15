import Ieee754.Binary64

/-!
# Signed and 32-bit integer conversions

The conversions between binary64 and the signed and 32-bit integers, on top of
`Ieee754.Binary64` (`ofNat64`, `toNat64Sat`, `roundExact`, `decode`):

* `ofInt64`: `i64 → f64` (`__floatdidf`), round to nearest even, `0 ↦ +0`.
* `ofInt32`, `ofNat32`: `i32 → f64` (`__floatsidf`), `u32 → f64` (`__floatunsidf`), of
  the `BitVec 32` argument; exact, since a 32-bit integer fits in 53 bits.
* `toInt64Sat`: `f64 → i64` (`__fixdfdi`), Rust's saturating `as i64`: truncation toward
  zero, NaN to 0, values `≥ 2^63` (and `+∞`) to `i64::MAX`, values `≤ -2^63` (and `-∞`)
  to `i64::MIN`.

`lake exe ieee-check` compares `ofInt64` and `toInt64Sat` with the host's `Float`.
-/

namespace Ieee754.Binary64

/-- `i64 → f64` (the two's complement `i`), round to nearest even (`__floatdidf`). -/
def ofInt64 (i : BitVec 64) : Bits := roundExact (decide (i.toInt < 0)) i.toInt.natAbs 0

/-- `i32 → f64` (`__floatsidf`), exact. -/
def ofInt32 (i : BitVec 32) : Bits := ofInt64 (i.signExtend 64)

/-- `u32 → f64` (`__floatunsidf`), exact. -/
def ofNat32 (u : BitVec 32) : Bits := ofNat64 (u.setWidth 64)

/-- `i64::MIN`, `-2^63`. -/
def int64Min : BitVec 64 := 0x8000000000000000

/-- `i64::MAX`, `2^63 - 1`. -/
def int64Max : BitVec 64 := 0x7fffffffffffffff

/-- `|x|` truncated toward zero, for the finite value `m · 2^e`. -/
def truncNat (m : Nat) (e : Int) : Nat := if 0 ≤ e then m * 2 ^ e.toNat else m / 2 ^ (-e).toNat

/-- `f64 → i64`, Rust's saturating `as i64` (`__fixdfdi`): truncate toward zero; NaN gives
0; magnitudes `≥ 2^63` (and `±∞`) give `i64::MAX` or `i64::MIN` by the sign (so `-2^63`,
which fits, gives `i64::MIN` too). -/
def toInt64Sat (a : Bits) : BitVec 64 :=
  match decode a with
  | .nan => 0
  | .zero _ => 0
  | .inf s => if s then int64Min else int64Max
  | .finite s m e =>
    let v := truncNat m e
    if 2 ^ 63 ≤ v then (if s then int64Min else int64Max)
    else if s then -BitVec.ofNat 64 v else BitVec.ofNat 64 v

end Ieee754.Binary64
