import Sbpf.Triple
import Builtins.Generated.Program
import Builtins.Generated.Entries
import Builtins.Float.Entry
import Builtins.Float.Powidf2.Exact
import Builtins.Float.Powidf2.Math
import Builtins.Float.Powidf2.Worst
import Builtins.NoVacuity
import Builtins.Float.Powidf2.Spec
import Builtins.Correct

/-!
# `__powidf2`: f64 to an `i32` power (proved)

ABI (the harness wrapper's call site, `llvm-objdump` of
`program-test/target/bpfel-unknown-none/release/libprogram_test.so`): the base `a` as its
IEEE-754 bit pattern in `r1`, the exponent `b`, an `i32`, in the low half of `r2`, through a
`callx` (the harness calls the symbol through a black-boxed pointer); the result in `r0`.
Codegen's callers of the libcall (`f64::powi`, `llvm.powi.f64.i32`) load the exponent
zero-extended (`r2 = *(u32 *)…` before `call __powidf2` in `libcall-probe`); the spec reads
the low half only, whatever the high half holds.

Contract: `r0` is `Binary64.powi a b` (`Ieee754/Binary64/Powi.lean`), compiler-rt's and
upstream `compiler_builtins`' square and multiply over the bits of `|b|` with correctly
rounded `mul` and the final `div` for `b < 0`, bit for bit; any NaN where it is a NaN.
`powi` has no IEEE meaning of its own (LLVM leaves the order of the multiplications open,
Rust's documentation calls its precision unspecified); the spec pins this sequence.

The function calls `__muldf3` for every product and `__divdf3` for `1 / r`, and keeps `a`,
`r` and `n = |b|` in the callee-saved registers, with one copy of the loops per sign of `b`
(`src/float/powidf2.rs`). Its `pre` gives what the nested calls need (`Sbpf/Triple.lean`,
"Composition"): one more frame below the depth limit, and an `r10` that does not wrap
when the frame is pushed. It writes no memory.

Proof, in two layers:

1. `Powidf2.powidf2_cu_exact` (`Builtins/Float/Powidf2/Exact.lean`, annotation in
   `Powidf2/ExactAnnot.lean`): the bytecode returns `powidf2Impl a b`
   (`Builtins/Float/Powidf2/Impl.lean`) and uses exactly `powidf2CostOf a b` CUs, the calls
   summarized by the exact-cost specs of `__muldf3` and `__divdf3`
   (`Muldf3.muldf3_cu_exact`, `Divdf3.divdf3_cu_exact`).
2. `Powidf2.powidf2Impl_agrees` (`Builtins/Float/Powidf2/Math.lean`):
   `AgreesNaN (powi a b) (powidf2Impl a b)`, from `__muldf3`'s and `__divdf3`'s agreement
   with `mul` and `div`, NaN propagation, and `1 · a = a` for the product the bytecode skips.

`powidf2_verified` combines them.

**The CU bound** `powidf2CostOf a b` (`Powidf2/Spec.lean`, `Powidf2/Cost.lean`) is the exact
cost of each input: the bytecode's own instructions (a function of the bits of `|b|`) plus
each call at its callee's exact cost on its operands (`Muldf3.muldf3CostOf`,
`Divdf3.divdf3CostOf`, themselves exact: `muldf3_cu_exact`, `divdf3_cu_exact`). Every run
uses exactly the bound (`powidf2_cu_exact`), so it is reached on every input; one CU less fails
on `a = 0x1`, `b = 2` (226 CUs; the squaring of the least subnormal is `__muldf3`'s costliest
path), run in the kernel (`powidf2_not_cu`, `Builtins/Float/Powidf2/Worst.lean`).

No vacuity (semantic, `Sbpf/NoVacuity.lean`): `powidf2_not_wrong_post` refutes the post
with the result plus one (on `powi(1.5, 0) = 1.0`).
-/

namespace Builtins.Float

open Sbpf Ieee754.Binary64

#guard (Generated.entry "powidf2").isSome

/-- `powidf2Spec` is not vacuous: a real call entry meets its `pre` and bound (proved). -/
theorem powidf2Spec_feasible : powidf2Spec.Feasible Generated.program powidf2Entry :=
  feasible_of_entryState (cu := 1000)
    ⟨by decide, by decide, (callEntry_frameOk (entryState_callEntry Generated.program _ _))⟩
    (by decide +kernel)

/-- The semantics of `__powidf2`, the same for every build: `powidf2Spec` without its bound
(`Builtins/Correct.lean`). -/
def powidf2Sem : SemSpec := powidf2Spec.sem

/-- `__powidf2` meets `powidf2Spec`: `powidf2_cu_exact` gives the result and the cost, the
entry's `cuBound ≤ cu` its `pre`. -/
theorem powidf2_verified :
    Verified Generated.program powidf2Entry (powidf2Sem.withBound powidf2Spec.cuBound) :=
  show Verified Generated.program powidf2Entry powidf2Spec from {
  sat := fun s hp hpc hfr hc => by
    obtain ⟨n, s', hrun, ⟨h0, _⟩, hok, hb⟩ := Powidf2.powidf2_cu_exact s ⟨hp, hc⟩ hpc hfr hc
    refine ⟨n, s', hrun, ?_, hok, hb⟩
    show AgreesNaN (powi (s.regs 1) ((s.regs 2).setWidth 32)) (s'.regs 0)
    rw [h0]
    exact Powidf2.powidf2Impl_agrees _ _
  feasible := powidf2Spec_feasible
  cuIndep := fun _ _ => rfl }

/-- Every build of `__powidf2` must meet `powidf2Sem`: this one does (within the harness
bound). -/
theorem powidf2_correct : Correct Generated.program powidf2Entry powidf2Sem :=
  powidf2_verified.correct

/-! ## No vacuity -/

/-- `powi(1.5, 0) = 1.0` (`0x3ff8000000000000`, `0`, `0x3ff0000000000000`). -/
def powidf2Witness : State :=
  argState powidf2Entry 1000 0x3ff8000000000000#64 0#64 0 0

/-- The result plus one. -/
def powidf2PostPlusOne (s s' : State) : Prop :=
  s'.regs 0 = powi (s.regs 1) ((s.regs 2).setWidth 32) + 1

/-- The post with the result plus one fails on `powi(1.5, 0)` (the result is not a NaN). -/
theorem powidf2_not_wrong_post :
    ¬ Correct Generated.program powidf2Entry { powidf2Sem with post := powidf2PostPlusOne } :=
  have hp : powidf2Spec.pre powidf2Witness :=
    ⟨by decide, by decide, (callEntry_frameOk (argState_callEntry Generated.program _ _ _ _ _ _))⟩
  Correct.refute_post (sp := powidf2Spec) powidf2_verified.sat powidf2_verified.cuIndep
    powidf2Witness (fun _ => hp) (fun _ => hp) rfl (argState_frames _ _ _ _ _ _) fun _ s' h h' => by
      dsimp only [powidf2Spec, powidf2PostPlusOne] at h h'
      have e1 : powidf2Witness.regs 1 = 0x3ff8000000000000#64 := rfl
      have e2 : powidf2Witness.regs 2 = 0#64 := rfl
      have hv : powi 0x3ff8000000000000#64 ((0#64 : BitVec 64).setWidth 32) = 0x3ff0000000000000#64 := by
        decide
      rw [e1, e2, hv] at h h'
      have h1 := h
      rw [h'] at h1
      revert h1; decide

/-- The bound at `a = 0x1`, `b = 2`: 226 (the entry 18, the trailing-zero round's own 9, the
squaring of the least subnormal at `__muldf3`'s costliest 195, the exit 4). -/
theorem powidf2Cost_two : powidf2Spec.cuBound (Powidf2.Worst.witness 0) = 226 := by
  show Powidf2.powidf2CostOf 0x0000000000000001#64 ((2#64 : BitVec 64).setWidth 32) = 226
  rw [Powidf2.powidf2CostOf_pos_even _ 2#64 (by decide) (by decide) (by decide),
    Powidf2.powidf2TrailCostOf_even (by decide) (by decide),
    Powidf2.powidf2TrailCostOf_odd (by decide) (by decide), Powidf2.powidf2RestCostOf_lt (by decide)]
  have : Muldf3.muldf3CostOf 1#64 1#64 = 195 := by decide +kernel
  rw [this]; rfl

/-- The bound is reached: one CU less fails on `a = 0x1`, `b = 2`, which runs out of 225 CUs
(`Powidf2.Worst.faults`, run in the kernel, `Builtins/Float/Powidf2/Worst.lean`). (Every input
uses exactly its bound, `Powidf2.powidf2_cu_exact`.) -/
theorem powidf2_not_cu :
    ¬ Satisfies Generated.program powidf2Entry
      { powidf2Spec with cuBound := fun s => powidf2Spec.cuBound s - 1 } :=
  Satisfies.refute_fault (Powidf2.Worst.witness 225)
    ⟨by decide, by decide, (callEntry_frameOk (argState_callEntry Generated.program _ _ _ _ _ _))⟩ rfl
    (argState_frames _ _ _ _ _ _)
    (by show powidf2Spec.cuBound (Powidf2.Worst.witness 0) - 1 ≤ 225; rw [powidf2Cost_two]; decide)
    Powidf2.Worst.faults

end Builtins.Float
