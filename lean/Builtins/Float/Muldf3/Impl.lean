/-!
# `__muldf3`: a `BitVec 64` transcription of the Rust source

`muldf3Impl a b` is `src/float/muldf3.rs` (with `normalize_f64` and `widen_mul_u64` from
`src/float/common.rs` inlined), written over `BitVec 64` in the shape the shipped
bytecode computes it. `Builtins/Float/Muldf3/Layer1.lean` proves that the bytecode
returns exactly `muldf3Impl (r1) (r2)` in `r0` (`muldf3_impl`). Relating `muldf3Impl` to
`Ieee754.Binary64.mul` is a separate, pure-math step.

The stages, with Rust's names:

* `muldf3Front a b`: the operand classification. `Sum.inl r` is an early `return r`
  (NaN, infinity, zero operands); `Sum.inr op` carries the significands (subnormals
  normalized, `normalize_f64`) and the exponent adjustment `scale`.
* `wideMul x y`: `widen_mul_u64(a_significand | implicit_bit, (b_significand |
  implicit_bit) << 11)`, as 32-bit limbs.
* `muldf3Core aExp bExp sign op`: the product, its normalization by one bit, and
  `muldf3Round`: overflow, then `muldf3RoundFinite`: the subnormal shift with sticky bit,
  and `muldf3Pack` (sign, round to nearest even).

## Where the transcription follows the bytecode rather than the source

The math layer should know these (each is also noted at the definition):

* **`leading_zeros`** is `clz64`, defined as the bytecode computes it: `64` for `0`,
  else the SWAR popcount (`popcount64`) of the complement of the smear (`smear64`, `x |=
  x >> 1; … x |= x >> 32`). The intended lemma is `clz64 x = 63 - Nat.log2 x.toNat` for
  `x ≠ 0`.
* **Shifts by a register** are `shl`/`shr`, the amount taken `mod 64` (as sBPF does).
* **The `normalize_f64` shift** `leading_zeros - 11` is computed as
  `((clz + 0xfffffff5) << 32) >> 32` (a `u32` `wrapping_sub` zero-extended; `normShift`).
  The exponent correction `1 - shift` is `12 - clz` (`scale`, a 64-bit wrapping value; for
  `b`, `scale - clz + 12`; `normB`).
* **`wrapping_sub(1) >= max_exponent - 1`** is tested as `e + (-0x7ff) < -0x7fe`
  (unsigned, `expSpecial`).
* **Exponents are 64-bit registers.** `product_exponent` (an `i32` in Rust) is
  `bExp + aExp + scale - 0x3ff` (or `- 0x3fe` when the product's top bit is at 105),
  wrapping in `BitVec 64`, and its tests are signed 64-bit ones: `0x7fe <ₛ e` (`e ≥ 0x7ff`)
  and `e <ₛ 1` (`e ≤ 0`). The denormal shift `1 - e` is tested `> 63` unsigned, and
  `bits - shift` is `((e + 63) << 32) >> 32` (zero-extended `u32`).
* **`product_low >> 63`** is taken from the high limb alone, `loTop >>> 63` where
  `lo = loTop ||| (t0 & 0xffffffff)` (`wideMul`): the same bit.
* **Packing.** `product_high & one` in the ties case is taken before the sign is or-ed in
  (`muldf3Pack`); the sign bit does not change bit 0. An infinite operand times a
  nonzero one returns `product_sign | inf` (Rust: `a_abs | product_sign` with `a_abs = inf`).
* **`muldf3Impl`** is `Sum.elim id (muldf3Core …)` of `muldf3Front`, and the subnormal
  normalization is split into `a`'s (inline in `muldf3Front`) and `normB`, so that the
  bytecode proof can name the intermediate stages.
* **Unreachable path kept.** `clz64 0 = 64` makes `normShift` 53; the bytecode keeps that
  branch even though a subnormal significand is never `0` there.
-/

namespace Builtins.Float.Muldf3

/-- `x | x >> 1 | x >> 2 | …`: every bit below the top set bit set (the first half of the
bytecode's `leading_zeros`). -/
def smear64 (x : BitVec 64) : BitVec 64 :=
  let x := x ||| x >>> 1
  let x := x ||| x >>> 2
  let x := x ||| x >>> 4
  let x := x ||| x >>> 8
  let x := x ||| x >>> 16
  x ||| x >>> 32

/-- The SWAR popcount of the bytecode's `leading_zeros` (`ctpop` lowered by LLVM). -/
def popcount64 (x : BitVec 64) : BitVec 64 :=
  let x := x - (x >>> 1 &&& 0x5555555555555555#64)
  let x := (x &&& 0x3333333333333333#64) + (x >>> 2 &&& 0x3333333333333333#64)
  let x := x + x >>> 4 &&& 0x0f0f0f0f0f0f0f0f#64
  (x * 0x0101010101010101#64) >>> 56

/-- `x.leading_zeros()` as the bytecode computes it: `64` for `0` (a branch), else the
popcount of `!smear64 x`. Intended math lemma: `clz64 x = 63 - Nat.log2 x.toNat` for `x ≠ 0`. -/
def clz64 (x : BitVec 64) : BitVec 64 :=
  if x = 0#64 then 64#64 else popcount64 (smear64 x ^^^ 0xffffffffffffffff#64)

/-- `x << n` by a register, as sBPF computes it: the amount taken `mod 64`. (Shifts by a
constant are written `x <<< k`.) -/
def shl (x n : BitVec 64) : BitVec 64 := x <<< (n.toNat % 64)

/-- `x >> n` (logical) by a register, the amount taken `mod 64`. -/
def shr (x n : BitVec 64) : BitVec 64 := x >>> (n.toNat % 64)

/-- The shift amount of `normalize_f64`, `leading_zeros - 11`, from `z = clz64 sig`: the
bytecode adds `0xfffffff5` and zero-extends the low 32 bits (`u32` `wrapping_sub`). -/
def normShift (z : BitVec 64) : BitVec 64 :=
  ((z + 0xfffffff5#64) <<< 32) >>> 32

/-- `normalize_f64(sig).1`: `sig << (leading_zeros(sig) - 11)`, the top bit moved to bit 52. -/
def normSig (sig : BitVec 64) : BitVec 64 := shl sig (normShift (clz64 sig))

/-- The biased exponent field, `(rep >> 52) & 0x7ff`. -/
def expOf (x : BitVec 64) : BitVec 64 := x >>> 52 &&& 0x7ff#64

/-- `product_sign = (a_rep ^ b_rep) & sign_bit` (the bytecode xors `b` into `a`'s copy). -/
def signOf (a b : BitVec 64) : BitVec 64 := (b ^^^ a) &&& 0x8000000000000000#64

/-- `e.wrapping_sub(1) >= max_exponent - 1` (`e = 0` or `e = 0x7ff`), as the bytecode tests
it: `e + (-0x7ff) < -0x7fe`, unsigned. -/
def expSpecial (e : BitVec 64) : Prop :=
  e + 0xfffffffffffff801#64 < 0xfffffffffffff802#64

instance (e : BitVec 64) : Decidable (expSpecial e) := by
  unfold expSpecial; infer_instance

/-- The values `muldf3Front` hands to the product: the significands (without the implicit
bit; subnormals normalized so their top bit is bit 52) and `scale` (Rust's `scale`,
the sum of `normalize_f64`'s exponent corrections, a wrapping 64-bit value). -/
structure Operands where
  aSig : BitVec 64
  bSig : BitVec 64
  scale : BitVec 64

/-- The `b` half of the subnormal normalization, `if b_abs < implicit_bit { let (e, s) =
normalize_f64(b_significand); scale += e; b_significand = s; }`, after `a`'s: from
`bAbs = b & abs_mask`, `bSig = b & significand_mask`, `a`'s significand `aSig` and the
`scale` so far. The bytecode computes `scale - clz + 12`. -/
def normB (bAbs bSig aSig scale : BitVec 64) : Operands :=
  if bAbs < 0x10000000000000#64 then ⟨aSig, normSig bSig, scale - clz64 bSig + 12#64⟩
  else ⟨aSig, bSig, scale⟩

/-- The classification block of `__muldf3`: an early return (`Sum.inl`), or the operands
of the product (`Sum.inr`). Rust:

```
if a_exponent.wrapping_sub(1) >= 0x7fe || b_exponent.wrapping_sub(1) >= 0x7fe {
    NaN → a | quiet / b | quiet; inf·0 → qNaN; inf·x → inf | sign; 0·x → sign;
    subnormals → normalize_f64
}
```
-/
def muldf3Front (a b : BitVec 64) : BitVec 64 ⊕ Operands :=
  let sign := signOf a b
  let aSig := a &&& 0xfffffffffffff#64          -- a_rep & significand_mask
  let bSig := b &&& 0xfffffffffffff#64
  if ¬ (expSpecial (expOf a) ∨ expSpecial (expOf b)) then .inr ⟨aSig, bSig, 0#64⟩
  else
    let aAbs := a &&& 0x7fffffffffffffff#64      -- a_rep & abs_mask
    let bAbs := b &&& 0x7fffffffffffffff#64
    if 0x7ff0000000000000#64 < aAbs then .inl (a ||| 0x8000000000000#64)   -- a NaN: quiet it
    else if 0x7ff0000000000000#64 < bAbs then .inl (b ||| 0x8000000000000#64)
    else if aAbs = 0x7ff0000000000000#64 then
      (if bAbs = 0#64 then .inl 0x7ff8000000000000#64           -- inf · 0 = qNaN
       else .inl (sign ||| 0x7ff0000000000000#64))
    else if bAbs = 0x7ff0000000000000#64 then
      (if aAbs = 0#64 then .inl 0x7ff8000000000000#64
       else .inl (sign ||| 0x7ff0000000000000#64))
    else if aAbs = 0#64 then .inl sign                          -- ±0 · finite
    else if bAbs = 0#64 then .inl sign
    else
      -- subnormal operands: `normalize_f64` (`normSig`), whose exponent correction
      -- `1 - shift` is `12 - clz`; first `a`, then `b` (`normB`).
      .inr (if aAbs < 0x10000000000000#64 then normB bAbs bSig (normSig aSig) (12#64 - clz64 aSig)
            else normB bAbs bSig aSig 0#64)

/-- `widen_mul_u64` of `x | implicit_bit` and `(y | implicit_bit) << 11` in 32-bit limbs
(the bytecode or-s each implicit bit into the high limb): `lo = loTop ||| loBot` and
`hi`, with `loTop = t2 << 32` kept apart because the bytecode reads `product_low >> 63`
from it. -/
structure Wide where
  loTop : BitVec 64
  lo : BitVec 64
  hi : BitVec 64

/-- `widen_mul_u64(x | implicit_bit, (y | implicit_bit) << exponent_bits)`, step by step
as the bytecode does it. -/
def wideMul (x y : BitVec 64) : Wide :=
  let aLo := (x <<< 32) >>> 32                 -- a_lo
  let aHi := (x >>> 32) ||| 0x100000#64         -- a_hi, implicit bit 52 included
  let y := y <<< 11
  let bLo := (y <<< 32) >>> 32                 -- b_lo
  let bHi := (y >>> 32) ||| 0x80000000#64       -- b_hi, implicit bit 63 included
  let t0 := bLo * aLo
  let t1 := (t0 >>> 32) + aHi * bLo
  let t2 := ((t1 <<< 32) >>> 32) + bHi * aLo
  let hi := (t1 >>> 32) + bHi * aHi + (t2 >>> 32)
  let loTop := t2 <<< 32
  ⟨loTop, loTop ||| ((t0 <<< 32) >>> 32), hi⟩

/-- The end of `__muldf3`: or in the sign, then round to nearest, ties to even, on the
bits below (`lo`, the round bit at 63). The tie case adds `hi & 1` (before the sign is
or-ed in, as the bytecode does). -/
def muldf3Pack (sign hi lo : BitVec 64) : BitVec 64 :=
  if 0x8000000000000000#64 < lo then (hi ||| sign) + 1#64
  else if lo = 0x8000000000000000#64 then (hi ||| sign) + (hi &&& 1#64)
  else hi ||| sign

/-- `muldf3Round` once the exponent `e` is known to be below `max_exponent`: the subnormal
shift (with sticky bit) or flush to zero when `e ≤ 0`, else the exponent field; then
`muldf3Pack`. -/
def muldf3RoundFinite (sign hi lo e : BitVec 64) : BitVec 64 :=
  if e.slt 1#64 then                                             -- e <= 0
    let shift := 1#64 - e
    if 63#64 < shift then sign                                   -- shift >= bits: ±0
    else
      -- `bits - shift` as the bytecode computes it: `((e + 63) << 32) >> 32`
      let back := ((e + 63#64) <<< 32) >>> 32
      let sticky := if shl lo back = 0#64 then 0#64 else 1#64
      muldf3Pack sign (shr hi shift) ((shl hi back ||| shr lo shift) ||| sticky)
  else muldf3Pack sign ((hi &&& 0xfffffffffffff#64) ||| e <<< 52) lo

/-- From the normalized product (`hi` with its top bit at 52, `lo` below it) and
`product_exponent` `e` (wrapping, tested signed): overflow to infinity, else
`muldf3RoundFinite`. -/
def muldf3Round (sign hi lo e : BitVec 64) : BitVec 64 :=
  if (0x7fe#64).slt e then sign ||| 0x7ff0000000000000#64      -- e >= max_exponent: ±inf
  else muldf3RoundFinite sign hi lo e

/-- The product and everything after it, from the biased exponents `aExp`, `bExp`, the
sign and `muldf3Front`'s operands. `product_exponent = aExp + bExp + scale - 1023`
(computed `bExp + aExp + scale + (-0x3ff)`), one more when the product's bit 105 is set;
otherwise the product is shifted left by one. -/
def muldf3Core (aExp bExp sign : BitVec 64) (op : Operands) : BitVec 64 :=
  let w := wideMul op.aSig op.bSig
  let e := bExp + aExp + op.scale
  if w.hi &&& 0x10000000000000#64 = 0#64 then
    muldf3Round sign ((w.hi <<< 1) ||| (w.loTop >>> 63)) (w.lo <<< 1) (e + 0xfffffffffffffc01#64)
  else
    muldf3Round sign w.hi w.lo (e + 0xfffffffffffffc02#64)

/-- `__muldf3(a, b)` on the bit patterns, as the bytecode computes it. -/
def muldf3Impl (a b : BitVec 64) : BitVec 64 :=
  (muldf3Front a b).elim id (muldf3Core (expOf a) (expOf b) (signOf a b))

end Builtins.Float.Muldf3
