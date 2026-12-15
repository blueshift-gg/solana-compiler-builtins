import Ieee754.Gen
import Ieee754.Gen32

/-!
# Random operands of the fused multiply-adds

The operand triples `(a, b, c)` of `lake exe ieee-check`'s `fma` and `fma32` checks: a
pair of the arithmetic's generator (`Gen.pair`, `Gen32.pair`) and an addend aimed at what
the single rounding has to get right:

* a cancellation: `-(a · b)` rounded (the model's `mul`), a few ulps off, so the exact sum
  is the product's low part;
* a rounding midpoint: half an ulp of the rounded product, give or take an ulp of the
  addend, so the result hangs on bits far below the product's last one;
* an addend in a nearby binade (alignment shifts around the precision), a zero, or any.
-/

open Ieee754.Gen

namespace Ieee754.FmaGen

/-- `x` plus `k - j`, as bits. -/
def nudge (x : Binary64.Bits) (k j : Nat) : Binary64.Bits :=
  x + BitVec.ofNat 64 k - BitVec.ofNat 64 j

/-- An `fma` triple (binary64). -/
def triple : Gen (Binary64.Bits × Binary64.Bits × Binary64.Bits) := do
  let (a, b) ← pair
  let p := Binary64.mul a b
  let s ← bool
  let c ← match ← below 8 with
    | 0 | 1 => f64
    | 2 | 3 => -- cancellation
      pure (nudge (Binary64.neg p) (← below 5) (← below 5))
    | 4 => -- half an ulp of the product, nudged
      let E := Binary64.biasedExp p
      let E' := if E < 53 then 0 else E - 53
      pure (nudge (mk s E' 0) (← below 3) (← below 3))
    | 5 | 6 => -- a nearby binade
      let d : Int := (← below 141 : Nat) - 70
      let E := ((Binary64.biasedExp p : Int) + d).toNat % 2047
      pure (mk s E (← frac))
    | _ => pure (mk s 0 0)
  return (a, b, c)

/-- `x` plus `k - j`, as binary32 bits. -/
def nudge32 (x : Binary32.Bits) (k j : Nat) : Binary32.Bits :=
  x + BitVec.ofNat 32 k - BitVec.ofNat 32 j

/-- An `fma32` triple (binary32). -/
def triple32 : Gen (Binary32.Bits × Binary32.Bits × Binary32.Bits) := do
  let (a, b) ← Gen32.pair
  let p := Binary32.mul a b
  let s ← bool
  let c ← match ← below 8 with
    | 0 | 1 => Gen32.f32
    | 2 | 3 => -- cancellation
      pure (nudge32 (Binary32.neg p) (← below 5) (← below 5))
    | 4 => -- half an ulp of the product, nudged
      let E := Binary32.biasedExp p
      let E' := if E < 24 then 0 else E - 24
      pure (nudge32 (Gen32.mk s E' 0) (← below 3) (← below 3))
    | 5 | 6 => -- a nearby binade
      let d : Int := (← below 81 : Nat) - 40
      let E := ((Binary32.biasedExp p : Int) + d).toNat % 255
      pure (Gen32.mk s E (← Gen32.frac))
    | _ => pure (Gen32.mk s 0 0)
  return (a, b, c)

end Ieee754.FmaGen
