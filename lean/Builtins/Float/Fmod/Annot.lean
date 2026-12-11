import Sbpf.VcSplit
import Builtins.Float.Fmod.Spec
import Builtins.Float.Fmod.Impl
import Builtins.Generated.Code.Fmod
import Builtins.Contains

/-!
# `fmod`: the layer-1 annotation

The cut points of `fmod`'s bytecode (`Builtins.Generated.Code.fmod`, from slot `e = 0` of
`Code.fmod.prog`), each with the invariant "the rest
of the transcription on the live registers is the result" (`fmodRest`: the remainder `r3`,
the exponent difference left `r4`, the divisor `my = r5 ≠ 0`, `ey = r1` and the sign
`sx = r0`) and the CUs still needed:

* `e + 49`: the first loop (a round of eight steps, 18 CUs, while `d > 87`);
* `e + 69`: the second loop (a step, 4 CUs, while `d > 10`);
* `e + 73`: the last step, the zero test and the normalization (at most
  `3 + fmodNormMax ey`);
* `e + 118`: invariant `False`, after the final `goto` (`e + 117`), so that its dead
  fall-through stops there whatever function follows.
-/

namespace Builtins.Float

open Sbpf

/-- The code of `fmod` is a leaf: it stays in its slots and calls nothing. -/
theorem fmod_leaf : Generated.Code.fmod.LeafOk := by leaf_ok

/-- `fmodNormMax` by cases, for `omega`. -/
theorem fmodNormMax_cases (e : Nat) :
    (e < 15 ∧ fmodNormMax e = 29) ∨ (15 ≤ e ∧ e < 31 ∧ fmodNormMax e = 30) ∨
      (31 ≤ e ∧ e < 47 ∧ fmodNormMax e = 32) ∨ (47 ≤ e ∧ fmodNormMax e = 33) := by
  unfold fmodNormMax
  by_cases h1 : 47 ≤ e <;> by_cases h2 : 31 ≤ e <;> by_cases h3 : 15 ≤ e <;> simp [h1, h2, h3] <;> omega

/-- `fmodSpec` with the post `r0 = fmodImpl r1 r2`: the bytecode is the transcription. -/
def fmodImplSpec : Spec :=
  { fmodSpec with post := fun s s' => s'.regs 0 = fmodImpl (s.regs 1) (s.regs 2) }

/-- What is left at a cut point, on the live registers. -/
def fmodRest (s : State) : BitVec 64 :=
  fmodTail (fmodReduce (s.regs 3) (s.regs 4) (s.regs 5)) (s.regs 1) (s.regs 0)

/-- The CUs from `e + 73` on, at most. -/
def fmodV73 (s : State) : Nat := 3 + fmodNormMax (s.regs 1).toNat

/-- The CUs from `e + 69` on, at most: 4 per step left. -/
def fmodV69 (s : State) : Nat := 4 * ((s.regs 4).toNat / 11) + fmodV73 s

/-- The CUs from `e + 49` on, at most: 18 per round left, then the steps. -/
def fmodV49 (s : State) : Nat :=
  18 * ((s.regs 4).toNat / 88) + 4 * ((s.regs 4).toNat % 88 / 11) + 2 + fmodV73 s

def fmodAnnot (e : Nat) : Annot Generated.Code.fmod.prog where
  cuts := [e + 49, e + 69, e + 73, e + 118]
  inv j :=
    if j = e + 49 then some fun s0 s =>
      0x57#64 < s.regs 4 ∧ s.regs 5 ≠ 0#64 ∧ fmodRest s = fmodImpl (s0.regs 1) (s0.regs 2)
    else if j = e + 69 then some fun s0 s =>
      0xa#64 < s.regs 4 ∧ s.regs 4 ≤ 0x57#64 ∧ s.regs 5 ≠ 0#64 ∧
        fmodRest s = fmodImpl (s0.regs 1) (s0.regs 2)
    else if j = e + 73 then some fun s0 s =>
      s.regs 4 ≤ 0xa#64 ∧ s.regs 5 ≠ 0#64 ∧ fmodRest s = fmodImpl (s0.regs 1) (s0.regs 2)
    else if j = e + 118 then some fun _ _ => False
    else none
  variant j :=
    if j = e + 49 then some fun _ s => fmodV49 s
    else if j = e + 69 then some fun _ s => fmodV69 s
    else if j = e + 73 then some fun _ s => fmodV73 s
    else if j = e + 118 then some fun _ _ => 0
    else none

end Builtins.Float
