import Sbpf.VcgenTac
import Builtins.Generated.Program
import Builtins.Generated.Entries
import Ieee754.Binary32
import Builtins.Float.Entry
import Builtins.Float.Truncdfsf2Math
import Builtins.NoVacuity
import Builtins.Float.Truncdfsf2.Spec
import Builtins.Correct

/-!
# `__truncdfsf2`: f64 to f32, round to nearest even (proved)

ABI: the f64 argument is in `r1`, the f32 result comes back in `r0`, zero-extended: LLVM's
callers take a softened `float` libcall result as zero-extended (`zeroext`), and use the
register unmasked (passed on as the argument of another f32 libcall, or as
`to_bits() as u64`), so the spec pins the high half to zero.

Contract: the low half of `r0` is `Binary32.ofBinary64` of the input: rounded to nearest,
ties to even, overflowing to `±∞` (from `MAX + ulp/2` up), underflowing gradually
(subnormal results, a result that rounds to zero keeps the sign), any NaN for a NaN
(`Binary32.AgreesNaN`; the bytecode returns the quiet NaN `0x7fc00000` with the input's
sign). The high half is zero.

The function is a leaf: no `call`/`callx` and no load or store, so its footprint is empty
and it needs no call-depth headroom.

The bytecode (58 slots, `e = truncdfsf2Entry`) is `src/float/truncdfsf2.rs`: on the bits
below the sign, `abs < 2^-150` is `±0`; `abs < 2^-126` is a subnormal f32, the significand
`2^52 + f` rounded to nearest even at the variable shift `926 - E` (adding
`2^(s-1) - 1` and the kept lsb, then truncating); `abs < 2^128` is a normal f32 (or a
rounding carry to infinity), `abs` rebiased and rounded the same way at the shift 29 (one
`lddw` constant folds the rounding addend and the rebias); above that `±∞`, or the quiet
NaN.

Proof, in two layers:

1. `truncdfsf2_impl`: the bytecode computes `truncdfsf2Impl (r1)`, the transcription of the bytecode in
   `Builtins/Float/Truncdfsf2Math.lean` (`vcgen_tac`).
2. `Truncdfsf2Math.lean`: `truncdfsf2Impl_agrees`, a pure statement about the reference models, with no
   reference to the bytecode.

`truncdfsf2_verified` combines them with `Satisfies.mono`.

No vacuity (semantic, `Sbpf/NoVacuity.lean`): `truncdfsf2_not_wrong_post` refutes the post with
the result plus one, and `truncdfsf2_cu_worst` shows that the subnormal `2^-150` (`0x3690000000000000`) takes exactly 33 CUs (the
longest path), so `truncdfsf2_not_cu32` refutes the bound 32.
-/

namespace Builtins.Float

open Sbpf Ieee754

-- Two `vcgen_tac` runs: elaborate them one after the other, to keep the peak memory down.
set_option Elab.async false

/-- `truncdfsf2Spec` is not vacuous: a real call entry meets its `pre` and bound (proved). -/
theorem truncdfsf2Spec_feasible : truncdfsf2Spec.Feasible Generated.program truncdfsf2Entry :=
  feasible_of_entryState (cu := 1000) (callEntry_frameOk (entryState_callEntry Generated.program _ _)) (by decide)

/-- Layer 1: the bytecode's result is the transcription `truncdfsf2Impl` of its input. -/
def truncdfsf2ImplSpec : Spec :=
  { truncdfsf2Spec with post := fun s s' => s'.regs 0 = truncdfsf2Impl (s.regs 1) }

set_option maxHeartbeats 2000000 in
/-- `__truncdfsf2` computes `truncdfsf2Impl r1` within 33 CUs, writing no memory. -/
theorem truncdfsf2_impl : Satisfies Generated.program truncdfsf2Entry truncdfsf2ImplSpec := by
  vcgen_tac [truncdfsf2ImplSpec, truncdfsf2Spec, truncdfsf2Entry, truncdfsf2Impl]

/-- The semantics of `__truncdfsf2`, the same for every build: `truncdfsf2Spec` without its bound
(`Builtins/Correct.lean`). -/
def truncdfsf2Sem : SemSpec := truncdfsf2Spec.sem

/-- `__truncdfsf2` meets `truncdfsf2Spec`: layer 1 (`truncdfsf2_impl`) and layer 2. -/
theorem truncdfsf2_verified : Verified Generated.program truncdfsf2Entry (truncdfsf2Sem.withBound truncdfsf2Spec.cuBound) :=
  show Verified Generated.program truncdfsf2Entry truncdfsf2Spec from {
  sat := truncdfsf2_impl.mono (fun _ h => h)
    (fun s s' _ h => by
      simp only [truncdfsf2ImplSpec] at h
      simp only [truncdfsf2Spec]
      rw [h]
      exact truncdfsf2Impl_agrees _)
    (fun _ _ _ h => h) (fun _ _ => Nat.le_refl _)
  feasible := truncdfsf2Spec_feasible
  cuIndep := fun _ _ => rfl }

/-- Every build of `__truncdfsf2` must meet `truncdfsf2Sem`: this one does (within the harness bound). -/
theorem truncdfsf2_correct : Correct Generated.program truncdfsf2Entry truncdfsf2Sem :=
  truncdfsf2_verified.correct

/-! ## No vacuity -/

/-- The subnormal `2^-150` (`0x3690000000000000`). -/
def truncdfsf2Witness : State :=
  argState truncdfsf2Entry 33 0x3690000000000000#64 0 0 0

/-- On `truncdfsf2Witness`'s input, the run takes exactly 33 CUs. -/
def truncdfsf2CuSpec : Spec :=
  { truncdfsf2Spec with
    pre := fun s => s.regs 1 = 0x3690000000000000#64 ∧ 33 ≤ s.cu
    post := fun s s' => s'.cu + 33 = s.cu }

set_option maxHeartbeats 2000000 in
theorem truncdfsf2_cu_worst : Satisfies Generated.program truncdfsf2Entry truncdfsf2CuSpec := by
  vcgen_tac [truncdfsf2CuSpec, truncdfsf2Spec, truncdfsf2Entry]

/-- The result plus one. -/
def truncdfsf2PostPlusOne (s s' : State) : Prop :=
  s'.regs 0 = truncdfsf2Impl (s.regs 1) + 1

theorem truncdfsf2_not_wrong_post :
    ¬ Correct Generated.program truncdfsf2Entry { truncdfsf2Sem with post := truncdfsf2PostPlusOne } :=
  have hp : truncdfsf2Sem.pre truncdfsf2Witness := (callEntry_frameOk (argState_callEntry Generated.program _ _ _ _ _ _))
  Correct.refute_post (sem := truncdfsf2Sem) truncdfsf2_impl (fun _ _ => rfl) truncdfsf2Witness
    (fun _ => hp) (fun _ => hp) rfl (argState_frames _ _ _ _ _ _) fun _ s' h h' => by
      simp only [truncdfsf2ImplSpec, truncdfsf2PostPlusOne] at h h'
      rw [h] at h'
      simp at h'

theorem truncdfsf2_not_cu32 :
    ¬ Satisfies Generated.program truncdfsf2Entry { truncdfsf2Spec with cuBound := fun _ => 32 } :=
  truncdfsf2_cu_worst.refute_cu truncdfsf2Witness (callEntry_frameOk (argState_callEntry Generated.program _ _ _ _ _ _)) ⟨rfl, Nat.le_refl _⟩ rfl
    (argState_frames _ _ _ _ _ _) (by decide) (by decide) (fun _ h => h) (by decide)

end Builtins.Float
