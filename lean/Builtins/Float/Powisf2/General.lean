import Sbpf.Triple
import Builtins.Float.Entry
import Builtins.Float.Powisf2.Exact
import Builtins.Float.Powisf2.Math
import Builtins.Witness
import Builtins.Float.Powisf2.Spec
import Builtins.Correct

/-!
# `__powisf2`: f32 to an `i32` power (proved, for any program that holds its code and its callees')

ABI (the harness wrapper's call site, `llvm-objdump` of
`program-test/target/bpfel-unknown-none/release/libprogram_test.so`): the base `a`, an `f32`,
in the low half of `r1`, the exponent `b`, an `i32`, in the low half of `r2` (both high halves
anything), through a `callx` (the harness calls the symbol through a black-boxed pointer); the
result in `r0`, the `f32`'s bits zero-extended, as for the other f32 libcalls. Codegen's
callers of the libcall (`f32::powi`, `llvm.powi.f32.i32`) load the exponent zero-extended
(`r2 = *(u32 *)…` in `libcall-probe`, as for `__powidf2`); the spec reads the low half only.

Contract: `r0 < 2^32`, and its low half is `Binary32.powi a b` (`Ieee754/Binary32/Powi.lean`),
compiler-rt's and upstream `compiler_builtins`' square and multiply over the bits of `|b|`
with correctly rounded `mul` and the final `div` for `b < 0`, bit for bit; any quiet NaN where
it is a NaN (`Binary32.AgreesQNaN`). `powi` has no IEEE meaning of its own (LLVM leaves the
order of the multiplications open, Rust's documentation calls its precision unspecified); the
spec pins this sequence.

The function calls `__mulsf3` for every product and `__divsf3` for `1 / r`, keeps `r`, `n = |b|`
and the mask `2^k` of the next bit in callee-saved registers and `a` in `r0` (the register a
call returns in), with one copy of the loops per sign of `b` (`src/float/powisf2.rs`). The
bytecode skips the first product `1 · a`; where it returns `a` itself (`b = 1`, or `n` a power
of two with no squaring, which only `b = 1` is) it zero-extends it and quiets a NaN. Its `pre`
gives what the nested calls need (`Sbpf/Triple.lean`, "Composition"): one more frame below the
depth limit, and an `r10` that does not wrap when the frame is pushed. It writes no memory.

Proof, in two layers:

1. `Powisf2.powisf2_cu_exact_at` (`Builtins/Float/Powisf2/Exact.lean`, annotation in
   `Powisf2/ExactAnnot.lean`): the bytecode returns `powisf2Impl a b`
   (`Builtins/Float/Powisf2/Impl.lean`) and uses exactly `powisf2CostOf a b` CUs, the calls
   summarized by the exact-cost specs of `__mulsf3` and `__divsf3`
   (`Mulsf3.mulsf3_cu_exact_at`, `Divsf3.divsf3_cu_exact_at`).
2. `Powisf2.powisf2Impl_agrees` (`Builtins/Float/Powisf2/Math.lean`): `powisf2Impl a b` is
   zero-extended and agrees with `powi (f32Arg a) b` up to a quiet NaN's payload, from
   `__mulsf3`'s and `__divsf3`'s agreement with `mul` and `div`, NaN propagation, and
   `1 · a = a` for the product the bytecode skips.

`powisf2_verified_at` combines them.

Every theorem here is about any program `p` that holds `__powisf2`'s code at a slot `e`,
`__mulsf3`'s at `em` and `__divsf3`'s at `ed`, with the calls at `e + 16`, …, `e + 65` reaching
`em` and the one at `e + 69` reaching `ed` (`CallsTo`): the proofs run on the local program
`powisf2Q` (`Powisf2/Local.lean`) and move there by `Satisfies.reloc` (`powisf2_link`).
`Builtins/Float/Powisf2.lean` states them for the harness at its entry.

**The CU bound** `powisf2CostOf a b` (`Powisf2/Spec.lean`, `Powisf2/Cost.lean`) is the exact
cost of each input: the bytecode's own instructions (a function of the bits of `|b|`) plus
each call at its callee's exact cost on its operands (`Mulsf3.mulsf3CostOf`,
`Divsf3.divsf3CostOf`, themselves exact: `mulsf3_cu_exact`, `divsf3_cu_exact`). Every run uses
exactly the bound (`powisf2_cu_exact`), so it is reached on every input; one CU less fails on
`a = 1.5`, `b = 1` (24 CUs: the entry, the parity test and the zero-extended return), run in
the kernel (`powisf2_not_cu_at`).

No vacuity (semantic, `Sbpf/NoVacuity.lean`): `powisf2_not_wrong_post_at` refutes the post with
the result plus one (on `powi(1.5, 0) = 1.0`).
-/

namespace Builtins.Float

open Sbpf Ieee754

/-- `powisf2Spec` is not vacuous: a real call entry meets its `pre` and bound (proved). -/
theorem powisf2Spec_feasible (p : Program) (e : Nat) : powisf2Spec.Feasible p e :=
  feasible_of_entryState (cu := 1000)
    ⟨by decide_pc, by decide_pc, (callEntry_frameOk (entryState_callEntry p _ _))⟩
    (by
      show Powisf2.powisf2CostOf 0#64 ((0#64 : BitVec 64).setWidth 32) ≤ 1000
      rw [Powisf2.powisf2CostOf_pos_zero _ _ (by decide) (by decide)]; decide)

/-- The semantics of `__powisf2`, the same for every build: `powisf2Spec` without its bound
(`Builtins/Correct.lean`). -/
def powisf2Sem : SemSpec := powisf2Spec.sem

/-- `__powisf2` meets `powisf2Spec`: `powisf2_cu_exact` gives the result and the cost, the
entry's `cuBound ≤ cu` its `pre`. -/
theorem powisf2_verified_at (p : Program) (e em ed : Nat) (h : Contains p e Generated.Code.powisf2)
    (hm : Contains p em Generated.Code.mulsf3) (hd : Contains p ed Generated.Code.divsf3)
    (hcm : ∀ k ∈ powisf2MulSites, CallsTo p (e + k) em) (hcd : CallsTo p (e + 69) ed) :
    Verified p e (powisf2Sem.withBound powisf2Spec.cuBound) :=
  show Verified p e powisf2Spec from {
  sat := fun s hp hpc hfr hc => by
    obtain ⟨n, s', hrun, ⟨h0, _⟩, hok, hb⟩ :=
      Powisf2.powisf2_cu_exact_at p e em ed h hm hd hcm hcd s ⟨hp, hc⟩ hpc hfr hc
    refine ⟨n, s', hrun, ?_, hok, hb⟩
    show (s'.regs 0).toNat < 2 ^ 32 ∧ Binary32.AgreesQNaN
      (Binary32.powi (f32Arg (s.regs 1)) ((s.regs 2).setWidth 32)) (f32Arg (s'.regs 0))
    rw [h0]
    exact Powisf2.powisf2Impl_agrees _ _
  feasible := powisf2Spec_feasible p e
  cuIndep := fun _ _ => rfl }

/-- Every build of `__powisf2` must meet `powisf2Sem`: this one does (within the harness
bound). -/
theorem powisf2_correct_at (p : Program) (e em ed : Nat) (h : Contains p e Generated.Code.powisf2)
    (hm : Contains p em Generated.Code.mulsf3) (hd : Contains p ed Generated.Code.divsf3)
    (hcm : ∀ k ∈ powisf2MulSites, CallsTo p (e + k) em) (hcd : CallsTo p (e + 69) ed) :
    Correct p e powisf2Sem :=
  (powisf2_verified_at p e em ed h hm hd hcm hcd).correct

/-! ## No vacuity -/

/-- `powi(1.5, 0) = 1.0` (`0x3fc00000`, `0`, `0x3f800000`), at slot `e`. -/
def powisf2WitnessAt (e : Nat) : State :=
  argState e 1000 0x3fc00000#64 0#64 0 0

/-- The result plus one. -/
def powisf2PostPlusOne (s s' : State) : Prop :=
  f32Arg (s'.regs 0) = Binary32.powi (f32Arg (s.regs 1)) ((s.regs 2).setWidth 32) + 1

/-- The post with the result plus one fails on `powi(1.5, 0)` (the result is not a NaN). -/
theorem powisf2_not_wrong_post_at (p : Program) (e em ed : Nat) (h : Contains p e Generated.Code.powisf2)
    (hm : Contains p em Generated.Code.mulsf3) (hd : Contains p ed Generated.Code.divsf3)
    (hcm : ∀ k ∈ powisf2MulSites, CallsTo p (e + k) em) (hcd : CallsTo p (e + 69) ed) :
    ¬ Correct p e { powisf2Sem with post := powisf2PostPlusOne } :=
  have hp : powisf2Spec.pre (powisf2WitnessAt e) :=
    ⟨by decide_pc, by decide_pc, (callEntry_frameOk (argState_callEntry p _ _ _ _ _ _))⟩
  Correct.refute_post (sp := powisf2Spec) (powisf2_verified_at p e em ed h hm hd hcm hcd).sat
    (powisf2_verified_at p e em ed h hm hd hcm hcd).cuIndep (powisf2WitnessAt e) (fun _ => hp) (fun _ => hp) rfl
    (argState_frames _ _ _ _ _ _) fun _ s' h h' => by
      dsimp only [powisf2Spec, powisf2PostPlusOne] at h h'
      have e1 : (powisf2WitnessAt e).regs 1 = 0x3fc00000#64 := rfl
      have e2 : (powisf2WitnessAt e).regs 2 = 0#64 := rfl
      have hv : Binary32.powi (f32Arg 0x3fc00000#64) ((0#64 : BitVec 64).setWidth 32) =
          0x3f800000#32 := by decide
      rw [e1, e2, hv] at h h'
      have h1 := h.2
      rw [h'] at h1
      revert h1; decide

/-- The bound at `a = 1.5`, `b = 1`: 24 (the entry and parity test, 14; the return of `a`,
zero-extended, 10). -/
theorem powisf2Cost_oneAt (e : Nat) : powisf2Spec.cuBound
    (argState e 0 0x3fc00000#64 1#64 0 0) = 24 := by
  show Powisf2.powisf2CostOf 0x3fc00000#64 ((1#64 : BitVec 64).setWidth 32) = 24
  rw [Powisf2.powisf2CostOf_pos_odd _ _ (by decide) (by decide) (by decide),
    Powisf2.powisfRestCostOf_lt (by decide)]
  rfl

/-- With 23 CUs the input `a = 1.5`, `b = 1` runs out before it returns (no call on its
path; the local program). -/
theorem powisf2_faults_local :
    (runRet powisf2Q 300 (argState 0 23 0x3fc00000#64 1#64 0 0)).faultOf = some .cuExceeded := by
  rw [runRet, runDepth_eq_runDepthV]; decide +kernel

/-- With 23 CUs the input `a = 1.5`, `b = 1` runs out before it returns, in any program that
holds the three codes. -/
theorem powisf2_faults_at (p : Program) (e em ed : Nat) (h : Contains p e Generated.Code.powisf2)
    (hm : Contains p em Generated.Code.mulsf3) (hd : Contains p ed Generated.Code.divsf3)
    (hcm : ∀ k ∈ powisf2MulSites, CallsTo p (e + k) em) (hcd : CallsTo p (e + 69) ed) :
    (runRet p 300 (argState e 23 0x3fc00000#64 1#64 0 0)).isFault = true := by
  have := runRet_reloc (x := (⟨0, Generated.Code.powisf2.len⟩, e))
    (powisf2_link h hm hd hcm hcd) (by simp [powisf2Pieces])
    (s := argState 0 23 0x3fc00000#64 1#64 0 0) rfl (argState_frames _ _ _ _ _ _)
    (Step.eq_fault powisf2_faults_local) trivial
  rw [show argState e 23 0x3fc00000#64 1#64 0 0 =
    { argState 0 23 0x3fc00000#64 1#64 0 0 with pc := e } from rfl, this]
  rfl

/-- The bound is reached: one CU less fails on `a = 1.5`, `b = 1`. (Every input uses exactly
its bound, `Powisf2.powisf2_cu_exact_at`.) -/
theorem powisf2_not_cu_at (p : Program) (e em ed : Nat) (h : Contains p e Generated.Code.powisf2)
    (hm : Contains p em Generated.Code.mulsf3) (hd : Contains p ed Generated.Code.divsf3)
    (hcm : ∀ k ∈ powisf2MulSites, CallsTo p (e + k) em) (hcd : CallsTo p (e + 69) ed) :
    ¬ Satisfies p e { powisf2Spec with cuBound := fun s => powisf2Spec.cuBound s - 1 } :=
  Satisfies.refute_fault (argState e 23 0x3fc00000#64 1#64 0 0)
    ⟨by decide_pc, by decide_pc, (callEntry_frameOk (argState_callEntry p _ _ _ _ _ _))⟩ rfl
    (argState_frames _ _ _ _ _ _)
    (by
      show powisf2Spec.cuBound (argState e 23 0x3fc00000#64 1#64 0 0) - 1 ≤ 23
      rw [show powisf2Spec.cuBound (argState e 23 0x3fc00000#64 1#64 0 0) =
        powisf2Spec.cuBound (argState e 0 0x3fc00000#64 1#64 0 0) from rfl,
        powisf2Cost_oneAt]; decide)
    (powisf2_faults_at p e em ed h hm hd hcm hcd)

end Builtins.Float
