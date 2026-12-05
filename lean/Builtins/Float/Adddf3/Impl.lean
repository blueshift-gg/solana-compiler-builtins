import Sbpf.Triple
import Builtins.Generated.Program
import Builtins.Generated.Entries

/-!
# `__adddf3`: the transcription of `src/float/adddf3.rs`

`adddf3Impl a b` is `__adddf3` on the bit patterns `a`, `b`, written in `BitVec 64` after
the Rust source (`src/float/adddf3.rs`, `normalize_f64` of `src/float/common.rs`), one
helper per stage; `adddf3ImplSpec` is the spec "`r0 = adddf3Impl r1 r2`, no memory writes,
at most 237 CUs". `Builtins/Float/Adddf3/Layer1.lean` proves that the bytecode meets it
(`adddf3_impl`); relating `adddf3Impl` to `Ieee754.Binary64.add` is a separate step.

Each stage is a function of the values live at its start that returns the final result
(the Rust `return`s are the branches that do not call the next stage):

* `adddf3Impl`: the special cases (NaN, infinity, zero operands), then `addFinite`;
* `addFinite`: order the operands by magnitude (`a_rep`, `b_rep`), then `addOrdered`;
* `addOrdered`: the exponent fields and significands of `a_rep` and `b_rep`, `a`'s
  normalized if subnormal (`normalizeExp`/`normalizeSig`), then `addB`;
* `addB`: `b`'s normalized if subnormal, the result's sign and `subtraction`, then
  `addNormalized`;
* `addNormalized`: the implicit bit and 3 guard bits, the alignment of `b`'s significand
  (`alignSig`), then `addAligned`;
* `addAligned`: the sum or difference of the significands and its renormalization, then
  `roundPack`;
* `roundPack`: overflow to infinity, the subnormal shift, then `pack`;
* `pack`: the bit fields and round to nearest, ties to even.

## Where the transcription follows the bytecode instead of the Rust text

* `leading_zeros` is `clz64`, computed as the bytecode does: `smear` (or-ing in the right
  shifts by 1, 2, 4, …, 32) and a SWAR population count of the complement (`popcount`).
  It is 64 for `0`. The math layer needs one lemma about it
  (`clz64 x = 63 - Nat.log2 x.toNat` for `x ≠ 0`).
* The `i32` exponents are held as `BitVec 64` values that read as two's complement
  integers, as in the bytecode: `normalize_f64`'s `1 - shift` is `12 - clz64 sig`, the
  alignment `a_exponent.wrapping_sub(b_exponent) as u64` is the 64-bit difference, the
  exponent tests are signed 64-bit comparisons (`BitVec.slt`: `(2046#64).slt e` is
  `a_exponent >= max_exponent`, `e.slt 1#64` is `a_exponent <= 0`), and `pack` shifts the
  64-bit value (`(a_exponent as u64) << 52`). The exponents that occur are small (between
  about `-110` and `2047`), where all of this agrees with the `i32` arithmetic.
* Shift amounts are taken modulo 64 (`x <<< (n.toNat % 64)`), the sBPF semantics: every
  shift the Rust code makes is by less than 64 on the paths that reach it.
* `normalize_f64`'s `shift = clz - 11` and the subtraction's `shift = clz - 8` are 64-bit
  differences here; in the bytecode they are 32-bit (`(x << 32) >> 32`), which is the
  same modulo 64.

Everything else is the Rust text: the special-case test `a_abs.wrapping_sub(1) >=
inf_rep - 1` (the bytecode tests `a_abs - inf_rep <u 0x8010000000000001`), the carry's
sticky bit `(a + b) & 1` (the bytecode takes `b & 1`: `a`'s guard bits are 0), the round
to even `result & 1` (the bytecode takes the low bit of `significand >> 3`), and the
order of the operands of `|` and `+`. The layer-1 proof shows each equal to the bytecode's
form.

The bytecode's `normalize_f64` has a branch for a zero significand (it sets the count to
64 without computing it); `clz64 0 = 64` covers it. It is unreachable: a zero operand is a
special case.
-/

namespace Builtins.Float.Adddf3

open Sbpf

/-! ## Constants (`let` bindings at the top of `__adddf3`) -/

/-- `sign_bit = 1 << 63`. -/
abbrev signBit : BitVec 64 := 0x8000000000000000#64
/-- `abs_mask = sign_bit - 1`. -/
abbrev absMask : BitVec 64 := 0x7fffffffffffffff#64
/-- `inf_rep = exponent_mask = 0x7ff << 52`. -/
abbrev infRep : BitVec 64 := 0x7ff0000000000000#64
/-- `quiet_bit = implicit_bit >> 1`. -/
abbrev quietBit : BitVec 64 := 0x8000000000000#64
/-- `qnan_rep = exponent_mask | quiet_bit`. -/
abbrev qnanRep : BitVec 64 := 0x7ff8000000000000#64
/-- `significand_mask = implicit_bit - 1`. -/
abbrev sigMask : BitVec 64 := 0xfffffffffffff#64
/-- `implicit_bit = 1 << 52`. -/
abbrev implicitBit : BitVec 64 := 0x10000000000000#64

/-! ## `leading_zeros` -/

/-- One step of `smear`: `x | x >> k`. -/
def smearStep (x : BitVec 64) (k : Nat) : BitVec 64 := x ||| x >>> k

/-- `x` with every bit below its highest set bit set (`x | x >> 1`, then `| … >> 2`, …,
`| … >> 32`): the first half of the bytecode's `leading_zeros`. -/
def smear (x : BitVec 64) : BitVec 64 :=
  smearStep (smearStep (smearStep (smearStep (smearStep (smearStep x 1) 2) 4) 8) 16) 32

/-- SWAR popcount, step 1: the number of set bits in each 2-bit field. -/
def pcPairs (x : BitVec 64) : BitVec 64 := x - (x >>> 1 &&& 0x5555555555555555#64)

/-- SWAR popcount, step 2: in each 4-bit field. -/
def pcNibbles (x : BitVec 64) : BitVec 64 :=
  (x &&& 0x3333333333333333#64) + (x >>> 2 &&& 0x3333333333333333#64)

/-- SWAR popcount, step 3: in each byte. -/
def pcBytes (x : BitVec 64) : BitVec 64 := (x + x >>> 4) &&& 0x0f0f0f0f0f0f0f0f#64

/-- The number of set bits of `x`, by the SWAR steps of the bytecode (pairs, nibbles,
bytes, then the sum of the bytes in the top byte by a multiplication). -/
def popcount (x : BitVec 64) : BitVec 64 :=
  (pcBytes (pcNibbles (pcPairs x)) * 0x0101010101010101#64) >>> 56

/-- `x.leading_zeros()` as the bytecode computes it: the set bits of the complement of
`smear x` (64 for `x = 0`). -/
def clz64 (x : BitVec 64) : BitVec 64 :=
  popcount (smear x ^^^ 0xffffffffffffffff#64)

/-! ## `normalize_f64` (`src/float/common.rs`) -/

/-- `normalize_f64(sig).0`: `1 - shift` with `shift = sig.leading_zeros() - 11`
(`implicit_bit.leading_zeros() = 11`). -/
def normalizeExp (sig : BitVec 64) : BitVec 64 := 12#64 - clz64 sig

/-- `normalize_f64(sig).1`: `sig << shift`. -/
def normalizeSig (sig : BitVec 64) : BitVec 64 := sig <<< ((clz64 sig - 11#64).toNat % 64)

/-! ## The stages, last first -/

/-- Packing and rounding: `round_guard_sticky = a_significand & 7`, the significand
without its implicit bit, the exponent field and the sign, then round to nearest, ties
to even (`result += result & 1` on a tie). -/
def pack (resultSign aExp aSig : BitVec 64) : BitVec 64 :=
  let roundGuardSticky := aSig &&& 7#64
  let result := (aSig >>> 3 &&& sigMask) ||| aExp <<< 52 ||| resultSign
  if 4#64 < roundGuardSticky then result + 1#64
  else if roundGuardSticky = 4#64 then result + (result &&& 1#64)
  else result

/-- `a_exponent >= max_exponent`: infinity with the result's sign. `a_exponent <= 0`: shift
the significand right by `1 - a_exponent` with a sticky bit (the subnormal range), and
exponent 0. Then `pack`. -/
def roundPack (resultSign aExp aSig : BitVec 64) : BitVec 64 :=
  if (2046#64).slt aExp then infRep ||| resultSign
  else if aExp.slt 1#64 then
    let shift := 1#64 - aExp
    let sticky : BitVec 64 := if aSig <<< ((64#64 - shift).toNat % 64) ≠ 0 then 1 else 0
    pack resultSign 0 ((aSig >>> (shift.toNat % 64)) ||| sticky)
  else pack resultSign aExp aSig

/-- The significands (with 3 guard bits) added or subtracted. A difference of zero is
`+0`; a smaller difference is shifted back up to the implicit bit's position (`shift`
from `leading_zeros`, the exponent lowered by it); a carry out of the sum is shifted
down with a sticky bit, the exponent raised. -/
def addAligned (resultSign : BitVec 64) (subtraction : Bool) (aExp aSig bSig : BitVec 64) :
    BitVec 64 :=
  if subtraction then
    let aSig := aSig - bSig
    if aSig = 0 then 0
    else if aSig < implicitBit <<< 3 then
      let shift := clz64 aSig - 8#64
      roundPack resultSign (aExp - shift) (aSig <<< (shift.toNat % 64))
    else roundPack resultSign aExp aSig
  else
    let aSig := aSig + bSig
    if aSig &&& implicitBit <<< 4 ≠ 0 then
      let sticky := aSig &&& 1#64
      roundPack resultSign (aExp + 1#64) (aSig >>> 1 ||| sticky)
    else roundPack resultSign aExp aSig

/-- `b`'s significand shifted right by `align = a_exponent - b_exponent`, with a sticky
bit; `1` (only the sticky bit) when `align >= 64`. -/
def alignSig (align sig : BitVec 64) : BitVec 64 :=
  if align ≠ 0 then
    if align < 64#64 then
      let sticky : BitVec 64 := if sig <<< ((64#64 - align).toNat % 64) ≠ 0 then 1 else 0
      sig >>> (align.toNat % 64) ||| sticky
    else 1#64
  else sig

/-- The implicit bit and 3 guard bits on both significands, `b`'s aligned to `a`'s
exponent, then `addAligned`. -/
def addNormalized (resultSign : BitVec 64) (subtraction : Bool) (aExp aSig bExp bSig : BitVec 64) :
    BitVec 64 :=
  let aSig := (aSig ||| implicitBit) <<< 3
  let bSig := (bSig ||| implicitBit) <<< 3
  let align := aExp - bExp
  addAligned resultSign subtraction aExp aSig (alignSig align bSig)

/-- `b`'s exponent and significand normalized if subnormal (exponent 0); the result's
sign (`a_rep`'s) and whether the signs differ; then `addNormalized`. -/
def addB (aRep bRep aExp aSig bExp bSig : BitVec 64) : BitVec 64 :=
  let bExp' := if bExp = 0 then normalizeExp bSig else bExp
  let bSig' := if bExp = 0 then normalizeSig bSig else bSig
  addNormalized (aRep &&& signBit) ((aRep ^^^ bRep) &&& signBit != 0) aExp aSig bExp' bSig'

/-- The exponent fields and significands of `a_rep` and `b_rep`; `a`'s normalized if
subnormal; then `addB`. -/
def addOrdered (aRep bRep : BitVec 64) : BitVec 64 :=
  let aExp := aRep >>> 52 &&& 0x7ff#64
  let bExp := bRep >>> 52 &&& 0x7ff#64
  let aSig := aRep &&& sigMask
  let bSig := bRep &&& sigMask
  let aExp' := if aExp = 0 then normalizeExp aSig else aExp
  let aSig' := if aExp = 0 then normalizeSig aSig else aSig
  addB aRep bRep aExp' aSig' bExp bSig

/-- `if b_abs > a_abs { swap }`: `a_rep` the operand of larger magnitude. -/
def addFinite (a b : BitVec 64) : BitVec 64 :=
  if a &&& absMask < b &&& absMask then addOrdered b a else addOrdered a b

/-- `__adddf3(a, b)` on bit patterns. The special cases (an operand that is zero, infinite
or NaN; Rust: `a_abs.wrapping_sub(1) >= inf_rep - 1 || …`): a NaN operand quietened,
`inf + -inf` the quiet NaN, an infinity, `0 + 0` as `a & b` (`-0` only if both are),
the other operand when one is zero. Everything else: `addFinite`. -/
def adddf3Impl (a b : BitVec 64) : BitVec 64 :=
  let aAbs := a &&& absMask
  let bAbs := b &&& absMask
  if infRep - 1#64 ≤ aAbs - 1#64 ∨ infRep - 1#64 ≤ bAbs - 1#64 then
    if infRep < aAbs then aAbs ||| quietBit
    else if infRep < bAbs then bAbs ||| quietBit
    else if aAbs = infRep then (if a ^^^ b = signBit then qnanRep else a)
    else if bAbs = infRep then b
    else if aAbs = 0 then (if bAbs = 0 then a &&& b else b)
    else if bAbs = 0 then a
    else addFinite a b
  else addFinite a b

-- Spot checks (`1 + 2 = 3`, `1 + -1 = +0`, `inf + -inf = qNaN`, subnormal `+` subnormal,
-- overflow to `inf`, the tie `1 + 2^-53 = 1` rounded to even, `max + -min_subnormal`).
#guard adddf3Impl 0x3ff0000000000000#64 0x4000000000000000#64 == 0x4008000000000000#64
#guard adddf3Impl 0x3ff0000000000000#64 0xbff0000000000000#64 == 0#64
#guard adddf3Impl 0x7ff0000000000000#64 0xfff0000000000000#64 == 0x7ff8000000000000#64
#guard adddf3Impl 0x0000000000000001#64 0x0000000000000001#64 == 0x0000000000000002#64
#guard adddf3Impl 0x7fefffffffffffff#64 0x7fefffffffffffff#64 == 0x7ff0000000000000#64
#guard adddf3Impl 0x3ff0000000000000#64 0x3ca0000000000000#64 == 0x3ff0000000000000#64
#guard adddf3Impl 0x7fefffffffffffff#64 0x8000000000000001#64 == 0x7fefffffffffffff#64
#guard clz64 1#64 == 63#64 && clz64 0x8000000000000000#64 == 0#64 && clz64 0#64 == 64#64

/-- The transcription spec of `__adddf3`: `r0 = adddf3Impl r1 r2`, no memory writes, at
most 237 CUs (the bound of `adddf3Spec`, the most expensive feasible path, tight). -/
def adddf3ImplSpec : Spec where
  pre _ := True
  post s s' := s'.regs 0 = adddf3Impl (s.regs 1) (s.regs 2)
  writes _ _ := False
  cuBound _ := 237

end Builtins.Float.Adddf3
