import Sbpf.Triple
import Builtins.Generated.Program
import Builtins.Generated.Entries
import Ieee754.Binary64
import Builtins.Float.Entry
import Builtins.Float.Adddf3
import Builtins.Float.Subdf3.Worst
import Builtins.NoVacuity
import Sbpf.VcgenTac
import Builtins.Float.Subdf3.Spec
import Builtins.Correct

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
summarized by `Adddf3.adddf3_impl` (`__adddf3` returns `adddf3Impl r1 r2` within 236 CUs,
`Builtins/Float/Adddf3/Layer1.lean`) through the annotation's `calls` (`Satisfies.call`):
the result is `adddf3Impl a (b ^ SIGN_BIT)`, within `3 + 236 + 1 = 240` CUs. Then
`Adddf3.adddf3Impl_agrees` (`Builtins/Float/Adddf3/Math.lean`) with `b ^ SIGN_BIT =
neg b` and `sub a b = add a (neg b)` (the model's definition) gives the contract.
`subdf3_verified` combines them with `Satisfies.mono`.

No vacuity (semantic, `Sbpf/NoVacuity.lean`): `subdf3_not_wrong_post` refutes the
post with the result plus one (on `1.0 - 2.0`, result `0xbff0000000000000`).
The bound 240 is `4 +` `__adddf3`'s tight 236 (see `Builtins/Float/Adddf3.lean`), and is
tight too: `a = 0x0008000000000001`, `b = 0x0004000000000000` (both subnormal; `-b` is
`__adddf3`'s worst case), given 239 CUs, runs out before it returns (`Subdf3.Worst.faults`,
run in the kernel, `Builtins/Float/Subdf3/Worst.lean`), so `subdf3_not_cu239` refutes every
bound below 240. (The longest syntactic path,
`4 + 250 = 254`, is not feasible.)
-/

namespace Builtins.Float

open Sbpf Ieee754.Binary64

/-- `subdf3Spec` is not vacuous: a real call entry meets its `pre` and bound (proved). -/
theorem subdf3Spec_feasible : subdf3Spec.Feasible Generated.program subdf3Entry :=
  feasible_of_entryState (cu := 1000) ⟨by decide, by decide, (callEntry_frameOk (entryState_callEntry Generated.program _ _))⟩ (by decide)

/-- The transcription spec of `__subdf3`: `r0 = adddf3Impl r1 (r2 ^ SIGN_BIT)`. -/
def subdf3ImplSpec : Spec :=
  { subdf3Spec with
    post := fun s s' =>
      s'.regs 0 = Adddf3.adddf3Impl (s.regs 1) (s.regs 2 ^^^ 0x8000000000000000#64) }

/-- The nested call (slot `3`) summarized by `__adddf3`'s transcription spec. -/
def subdf3Annot : Annot Generated.program where
  calls j := if j = subdf3Entry + 3 then
    some ⟨adddf3Entry, Adddf3.adddf3ImplSpec, Adddf3.adddf3_impl⟩ else none

/-- `__subdf3` returns `adddf3Impl a (b ^ SIGN_BIT)` within 240 CUs. -/
theorem subdf3_impl : Satisfies Generated.program subdf3Entry subdf3ImplSpec := by
  vcgen_tac (a := subdf3Annot) [subdf3ImplSpec, subdf3Spec, subdf3Annot, subdf3Entry,
    adddf3Entry, Adddf3.adddf3ImplSpec]

/-- The semantics of `__subdf3`, the same for every build: `subdf3Spec` without its bound
(`Builtins/Correct.lean`). -/
def subdf3Sem : SemSpec := subdf3Spec.sem

/-- `__subdf3` meets `subdf3Spec`. -/
theorem subdf3_verified : Verified Generated.program subdf3Entry (subdf3Sem.withBound subdf3Spec.cuBound) :=
  show Verified Generated.program subdf3Entry subdf3Spec from {
  sat := subdf3_impl.mono (fun _ h => h)
    (fun s s' _ h => by
      show AgreesNaN (sub (s.regs 1) (s.regs 2)) (s'.regs 0)
      rw [show s'.regs 0 = Adddf3.adddf3Impl (s.regs 1) (s.regs 2 ^^^ 0x8000000000000000#64)
        from h]
      exact Adddf3.adddf3Impl_agrees _ _)
    (fun _ _ _ h => h) (fun _ _ => Nat.le_refl _)
  feasible := subdf3Spec_feasible
  cuIndep := fun _ _ => rfl }

/-- Every build of `__subdf3` must meet `subdf3Sem`: this one does (within the harness bound). -/
theorem subdf3_correct : Correct Generated.program subdf3Entry subdf3Sem :=
  subdf3_verified.correct

/-! ## No vacuity -/

/-- `1.0 - 2.0` (`0x3ff0000000000000 - 0x4000000000000000 = 0xbff0000000000000`). -/
def subdf3Witness : State :=
  argState subdf3Entry 240 0x3ff0000000000000#64 0x4000000000000000#64 0 0

/-- The result plus one. -/
def subdf3PostPlusOne (s s' : State) : Prop :=
  s'.regs 0 = sub (s.regs 1) (s.regs 2) + 1

/-- The post with the result plus one fails on `1.0 - 2.0` (the result is not a NaN). -/
theorem subdf3_not_wrong_post :
    ¬ Correct Generated.program subdf3Entry { subdf3Sem with post := subdf3PostPlusOne } :=
  have hp : subdf3Spec.pre subdf3Witness := ⟨by decide, by decide, (callEntry_frameOk (argState_callEntry Generated.program _ _ _ _ _ _))⟩
  Correct.refute_post (sp := subdf3Spec) subdf3_verified.sat subdf3_verified.cuIndep subdf3Witness
    (fun _ => hp) (fun _ => hp) rfl (argState_frames _ _ _ _ _ _) fun _ s' h h' => by
      dsimp only [subdf3Spec] at h
      have hv : sub 0x3ff0000000000000#64 0x4000000000000000#64 = 0xbff0000000000000#64 := by
        decide
      have h1 : AgreesNaN (sub 0x3ff0000000000000#64 0x4000000000000000#64) (s'.regs 0) := h
      have h2 : s'.regs 0 = sub 0x3ff0000000000000#64 0x4000000000000000#64 + 1 := h'
      rw [hv] at h1 h2
      rw [h2] at h1
      revert h1; decide

/-- No spec bound below 240 holds: the worst feasible input runs out of 239 CUs, so the
spec's bound is tight. -/
theorem subdf3_not_cu239 :
    ¬ Satisfies Generated.program subdf3Entry { subdf3Spec with cuBound := fun _ => 239 } :=
  Satisfies.refute_fault (Subdf3.Worst.witness 239) ⟨by decide, by decide, (callEntry_frameOk (argState_callEntry Generated.program _ _ _ _ _ _))⟩ rfl
    (argState_frames _ _ _ _ _ _) (Nat.le_refl _) Subdf3.Worst.faults

end Builtins.Float
