import Ieee754.Binary32

/-!
# binary32 and the 32- and 64-bit integers

The conversions between binary32 and the integers, on top of `Ieee754.Binary32`
(`roundExact`, `decode`), as `Ieee754.Binary64` states its own (`ofNat64`, `toNat64Sat`):

* `ofNat64`, `ofInt64`: `u64 → f32` (`__floatundisf`), `i64 → f32` (`__floatdisf`), round
  to nearest, ties to even, `0 ↦ +0`.
* `ofNat32`, `ofInt32`: `u32 → f32` (`__floatunsisf`), `i32 → f32` (`__floatsisf`), of the
  `BitVec 32` argument; rounded too (a 32-bit integer may need 32 significant bits, f32
  holds 24).
* `toNat64Sat`, `toInt64Sat`: `f32 → u64` (`__fixunssfdi`), `f32 → i64` (`__fixsfdi`),
  Rust's saturating `as`: truncation toward zero; NaN to 0; for `u64`, negative values
  (and `-∞`) to 0 and values `≥ 2^64` (and `+∞`) to `u64::MAX`; for `i64`, magnitudes
  `≥ 2^63` (and `±∞`) to `i64::MAX` or `i64::MIN` by the sign.

`lake exe ieee-check` compares each with the host's `Float32`.
-/

namespace Ieee754.Binary32

/-- `u64 → f32`, round to nearest, ties to even (`__floatundisf`). -/
def ofNat64 (u : BitVec 64) : Bits := roundExact false u.toNat 0

/-- `i64 → f32` (the two's complement `i`), round to nearest, ties to even
(`__floatdisf`). -/
def ofInt64 (i : BitVec 64) : Bits := roundExact (decide (i.toInt < 0)) i.toInt.natAbs 0

/-- `u32 → f32`, round to nearest, ties to even (`__floatunsisf`). -/
def ofNat32 (u : BitVec 32) : Bits := roundExact false u.toNat 0

/-- `i32 → f32` (the two's complement `i`), round to nearest, ties to even
(`__floatsisf`). -/
def ofInt32 (i : BitVec 32) : Bits := roundExact (decide (i.toInt < 0)) i.toInt.natAbs 0

/-- `|x|` truncated toward zero, for the finite value `m · 2^e`. -/
def truncNat (m : Nat) (e : Int) : Nat := if 0 ≤ e then m * 2 ^ e.toNat else m / 2 ^ (-e).toNat

/-- `f32 → u64`, Rust's saturating `as u64` (`__fixunssfdi`): truncate toward zero; NaN
and negative values (and `-∞`) give 0; values `≥ 2^64` and `+∞` give `u64::MAX`. -/
def toNat64Sat (a : Bits) : BitVec 64 :=
  match decode a with
  | .nan => 0
  | .zero _ => 0
  | .inf s => if s then 0 else BitVec.allOnes 64
  | .finite s m e =>
    if s then 0
    else
      let v := truncNat m e
      if 2 ^ 64 ≤ v then BitVec.allOnes 64 else BitVec.ofNat 64 v

/-- `f32 → i64`, Rust's saturating `as i64` (`__fixsfdi`): truncate toward zero; NaN gives
0; magnitudes `≥ 2^63` (and `±∞`) give `i64::MAX` or `i64::MIN` by the sign (so `-2^63`,
which fits, gives `i64::MIN` too). -/
def toInt64Sat (a : Bits) : BitVec 64 :=
  match decode a with
  | .nan => 0
  | .zero _ => 0
  | .inf s => if s then 0x8000000000000000 else 0x7fffffffffffffff
  | .finite s m e =>
    let v := truncNat m e
    if 2 ^ 63 ≤ v then (if s then 0x8000000000000000 else 0x7fffffffffffffff)
    else if s then -BitVec.ofNat 64 v else BitVec.ofNat 64 v

end Ieee754.Binary32
