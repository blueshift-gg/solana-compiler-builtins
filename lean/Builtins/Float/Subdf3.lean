import Sbpf.Triple
import Builtins.Generated.Program
import Builtins.Generated.Entries
import Ieee754.Binary64
import Builtins.Float.Entry
import Builtins.Float.Adddf3
import Builtins.NoVacuity
import Sbpf.VcgenTac

/-!
# `__subdf3`: f64 subtraction (proved)

ABI (the harness wrapper's call site, `llvm-objdump` of
`program-test/target/bpfel-unknown-none/release/libprogram_test.so`): `a` and `b` are
passed as their IEEE-754 bit patterns, `a` in `r1` and `b` in `r2`
(`ldxdw r1, [r10 - 0x20]; ldxdw r2, [r10 - 0x18]` right before the `call` at slot
2820), and the result comes back in `r0` (stored with `stxdw [r10 - 0x10], r0` right
after the call).

Contract: `r0` is `a - b` rounded to nearest, ties to even (`Binary64.sub`, i.e.
`a + (-b)`), bit for bit including the sign of zero; where the IEEE result is NaN, any
NaN.

`__subdf3` flips the sign of `r2` and makes a nested `call` to `__adddf3` (it is
`lddw r3, 0x8000000000000000; xor64 r2, r3; call __adddf3; exit`). So it writes no
memory of its own, but its `pre` gives what the nested call needs (`Sbpf/Triple.lean`,
"Composition"): one more frame below the depth limit, and an `r10` that does not wrap
when the frame is pushed.

Proof: `subdf3_impl` runs the four instructions with `vcgen_tac`, the nested call
summarized by `Adddf3.adddf3_impl` (`__adddf3` returns `adddf3Impl r1 r2` within 251 CUs,
`Builtins/Float/Adddf3/Layer1.lean`) through the annotation's `calls` (`Satisfies.call`):
the result is `adddf3Impl a (b ^ SIGN_BIT)`, within `3 + 251 + 1 = 255` CUs. Then
`Adddf3.adddf3Impl_agrees` (`Builtins/Float/Adddf3/Math.lean`) with `b ^ SIGN_BIT =
neg b` and `sub a b = add a (neg b)` (the model's definition) gives the contract.
`subdf3_verified` combines them with `Satisfies.mono`.

No vacuity (semantic, `Builtins/NoVacuity.lean`): `subdf3_not_wrong_post` refutes the
post with the result plus one (on `1.0 - 2.0`, result `0xbff0000000000000`).
The bound 255 is `4 +` `__adddf3`'s 251, which is not attained (see
`Builtins/Float/Adddf3.lean`), so neither is 255: the most expensive feasible run is
`4 + 237 = 241` CUs. `subdf3_cu` proves that `a = 0x0008000000000001`,
`b = 0x0004000000000000` (both subnormal; `-b` is `__adddf3`'s worst case) takes exactly
241 CUs, with `Adddf3.Worst.cu` (exactly 237 CUs on that input) as the callee summary, so
`subdf3_not_cu240` refutes every bound below 241. The bound over-approximates by 14 CUs.
-/

namespace Builtins.Float

open Sbpf Ieee754.Binary64

/-- The entry slot of `__subdf3` in the harness program (`Generated/Entries.lean`). -/
def subdf3Entry : Nat := (Generated.entry "subdf3").getD 0

example : (Generated.entry "subdf3").isSome = true := by decide

/-- The spec of `__subdf3`: inputs in `r1`, `r2` (any bits), result in `r0`. -/
def subdf3Spec : Spec where
  pre s := s.frames.length + 1 < maxCallDepth ∧ (s.regs 10).toNat + stackFrameSize < 2 ^ 64
  post s s' := AgreesNaN (sub (s.regs 1) (s.regs 2)) (s'.regs 0)
  writes _ _ := False
  -- The longest path: `lddw`, `xor64`, `call` and `exit` (4 CUs) plus the nested
  -- `__adddf3` (251). The body is loop-free; `lake exe spec-check` recomputes this
  -- from the bytecode and fails if it differs.
  cuBound _ := 255

/-- `subdf3Spec` is not vacuous: a real call entry meets its `pre` and bound (proved). -/
theorem subdf3Spec_feasible : subdf3Spec.Feasible Generated.program subdf3Entry :=
  feasible_of_entryState (cu := 1000) ⟨by decide, by decide⟩ (by decide)

/-- The transcription spec of `__subdf3`: `r0 = adddf3Impl r1 (r2 ^ SIGN_BIT)`. -/
def subdf3ImplSpec : Spec :=
  { subdf3Spec with
    post := fun s s' =>
      s'.regs 0 = Adddf3.adddf3Impl (s.regs 1) (s.regs 2 ^^^ 0x8000000000000000#64) }

/-- The nested call (slot `3`) summarized by `__adddf3`'s transcription spec. -/
def subdf3Annot : Annot Generated.program where
  calls j := if j = subdf3Entry + 3 then
    some ⟨adddf3Entry, Adddf3.adddf3ImplSpec, Adddf3.adddf3_impl⟩ else none

/-- `__subdf3` returns `adddf3Impl a (b ^ SIGN_BIT)` within 255 CUs. -/
theorem subdf3_impl : Satisfies Generated.program subdf3Entry subdf3ImplSpec := by
  vcgen_tac (a := subdf3Annot) [subdf3ImplSpec, subdf3Spec, subdf3Annot, subdf3Entry,
    adddf3Entry, Adddf3.adddf3ImplSpec]

/-- `__subdf3` meets `subdf3Spec`. -/
theorem subdf3_verified : Verified Generated.program subdf3Entry subdf3Spec where
  sat := subdf3_impl.mono (fun _ h => h)
    (fun s s' _ h => by
      show AgreesNaN (sub (s.regs 1) (s.regs 2)) (s'.regs 0)
      rw [show s'.regs 0 = Adddf3.adddf3Impl (s.regs 1) (s.regs 2 ^^^ 0x8000000000000000#64)
        from h]
      exact Adddf3.adddf3Impl_agrees _ _)
    (fun _ _ _ h => h) (fun _ _ => Nat.le_refl _)
  feasible := subdf3Spec_feasible
  cuIndep := fun _ _ => rfl

/-! ## No vacuity -/

/-- `1.0 - 2.0` (`0x3ff0000000000000 - 0x4000000000000000 = 0xbff0000000000000`). -/
def subdf3Witness : State :=
  argState subdf3Entry 255 0x3ff0000000000000#64 0x4000000000000000#64 0 0

/-- The result plus one. -/
def subdf3PostPlusOne (s s' : State) : Prop :=
  s'.regs 0 = sub (s.regs 1) (s.regs 2) + 1

/-- The post with the result plus one fails on `1.0 - 2.0` (the result is not a NaN). -/
theorem subdf3_not_wrong_post :
    ¬ Satisfies Generated.program subdf3Entry { subdf3Spec with post := subdf3PostPlusOne } :=
  subdf3_verified.sat.refute_post subdf3Witness ⟨by decide, by decide⟩ rfl
    (argState_frames _ _ _ _ _ _) (by decide) fun s' h h' => by
      have hv : sub 0x3ff0000000000000#64 0x4000000000000000#64 = 0xbff0000000000000#64 := by
        decide
      have h1 : AgreesNaN (sub 0x3ff0000000000000#64 0x4000000000000000#64) (s'.regs 0) := h
      have h2 : s'.regs 0 = sub 0x3ff0000000000000#64 0x4000000000000000#64 + 1 := h'
      rw [hv] at h1 h2
      rw [h2] at h1
      revert h1; decide

/-- The worst-case run: `__adddf3`'s worst input (`b` negated), exactly `4 + 237` CUs. -/
def subdf3CuSpec : Spec :=
  { subdf3Spec with
    pre := fun s => subdf3Spec.pre s ∧ s.regs 1 = 0x0008000000000001#64 ∧
      s.regs 2 = 0x0004000000000000#64 ∧ s.regs 0 = 0 ∧ s.regs 4 = 0 ∧ s.regs 5 = 0 ∧
      s.regs 6 = 0 ∧ s.regs 7 = 0 ∧ s.regs 8 = 0 ∧ s.regs 9 = 0 ∧ 241 ≤ s.cu
    post := fun s s' => s'.cu + 241 = s.cu
    cuBound := fun _ => 241 }

/-- The nested call summarized by `__adddf3`'s exact worst-case run. -/
def subdf3CuAnnot : Annot Generated.program where
  calls j := if j = subdf3Entry + 3 then
    some ⟨adddf3Entry, Adddf3.Worst.cuSpec, Adddf3.Worst.cu⟩ else none

/-- On `a = 0x0008000000000001`, `b = 0x0004000000000000`, exactly 241 CUs. -/
theorem subdf3_cu : Satisfies Generated.program subdf3Entry subdf3CuSpec := by
  vcgen_tac (a := subdf3CuAnnot) [subdf3CuSpec, subdf3Spec, subdf3CuAnnot, subdf3Entry,
    adddf3Entry, Adddf3.Worst.cuSpec, Adddf3.Worst.Pre]

/-- The worst-case input as a concrete call entry, with 255 CUs (the spec's bound). -/
def subdf3WorstWitness : State :=
  argState subdf3Entry 255 0x0008000000000001#64 0x0004000000000000#64 0 0

/-- No spec bound below 241 holds: the worst feasible input takes exactly 241 CUs (the
spec's 255 is not tight, see the module doc). -/
theorem subdf3_not_cu240 :
    ¬ Satisfies Generated.program subdf3Entry { subdf3Spec with cuBound := fun _ => 240 } :=
  subdf3_cu.refute_cu subdf3WorstWitness ⟨by decide, by decide⟩
    ⟨⟨by decide, by decide⟩, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, by decide⟩ rfl
    (argState_frames _ _ _ _ _ _) (by decide) (by decide) (fun _ h => h) (by decide)

end Builtins.Float
