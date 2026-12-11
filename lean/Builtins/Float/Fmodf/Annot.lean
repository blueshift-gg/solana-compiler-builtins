import Sbpf.VcSplit
import Builtins.Float.Fmodf.Spec
import Builtins.Float.Fmodf.Impl
import Builtins.Generated.Code.Fmodf
import Builtins.Contains

/-!
# `fmodf`: the layer-1 annotation

The cut points of `fmodf`'s bytecode (`Builtins.Generated.Code.fmodf`, from slot `e = 0` of
`Code.fmodf.prog`), each with the invariant "the rest
of the transcription on the live registers is the result" (`fmodfRest`: the remainder
`r1`, the exponent difference left `r5`, the divisor `my = r0 ≠ 0`, `ey = r4` and the sign
`sx = r3`) and the CUs still needed:

* `e + 42`: the loop (a step, 4 CUs, while `d > 39`);
* `e + 46`: the last step, the zero test and the normalization (at most
  `fmodfNormMax ey`).

The function ends in its `exit` (`e + 79`), so no cut point is needed after it.
-/

namespace Builtins.Float

open Sbpf

/-- The code of `fmodf` is a leaf: it stays in its slots and calls nothing. -/
theorem fmodf_leaf : Generated.Code.fmodf.LeafOk := by leaf_ok

/-- `fmodfNormMax` by cases, for `omega`. -/
theorem fmodfNormMax_cases (e : Nat) :
    (e < 15 ∧ fmodfNormMax e = 26) ∨ (15 ≤ e ∧ fmodfNormMax e = 27) := by
  unfold fmodfNormMax
  by_cases h : 15 ≤ e <;> simp [h] <;> omega

/-- `fmodfSpec` with the post `r0 = fmodfImpl r1 r2`: the bytecode is the transcription. -/
def fmodfImplSpec : Spec :=
  { fmodfSpec with post := fun s s' => s'.regs 0 = fmodfImpl (s.regs 1) (s.regs 2) }

/-- What is left at a cut point, on the live registers. -/
def fmodfRest (s : State) : BitVec 64 :=
  fmodfTail (fmodfReduce (s.regs 1) (s.regs 5) (s.regs 0)) (s.regs 4) (s.regs 3)

/-- The CUs from `e + 46` on, at most. -/
def fmodfV46 (s : State) : Nat := fmodfNormMax (s.regs 4).toNat

/-- The CUs from `e + 42` on, at most: 4 per step left. -/
def fmodfV42 (s : State) : Nat := 4 * ((s.regs 5).toNat / 40) + fmodfV46 s

def fmodfAnnot (e : Nat) : Annot Generated.Code.fmodf.prog where
  cuts := [e + 42, e + 46]
  inv j :=
    if j = e + 42 then some fun s0 s =>
      0x27#64 < s.regs 5 ∧ s.regs 0 ≠ 0#64 ∧ fmodfRest s = fmodfImpl (s0.regs 1) (s0.regs 2)
    else if j = e + 46 then some fun s0 s =>
      s.regs 5 ≤ 0x27#64 ∧ s.regs 0 ≠ 0#64 ∧ fmodfRest s = fmodfImpl (s0.regs 1) (s0.regs 2)
    else none
  variant j :=
    if j = e + 42 then some fun _ s => fmodfV42 s
    else if j = e + 46 then some fun _ s => fmodfV46 s
    else none

end Builtins.Float
