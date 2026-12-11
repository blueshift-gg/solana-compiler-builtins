import Sbpf.VcgenTac
import Ieee754.Binary32
import Builtins.Float.Entry
import Builtins.Float.Truncdfsf2Math
import Builtins.Witness
import Builtins.Generated.Code.Truncdfsf2
import Builtins.Contains
import Builtins.Float.Truncdfsf2.Spec
import Builtins.Correct

/-!
# `__truncdfsf2`: f64 to f32, round to nearest even (proved, for any program that holds its code)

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

The bytecode (58 slots, `e` the slot from which a program holds `Builtins.Generated.Code.truncdfsf2`) is `src/float/truncdfsf2.rs`: on the bits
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

Every theorem here is about any program `p` that holds the code from a slot `e`
(`Contains p e Generated.Code.truncdfsf2`): the layer-1 proofs run on the code alone
(`Generated.Code.truncdfsf2.prog`, from slot 0) and move to `p` by `Satisfies.at_leaf`;
`Builtins/Float/Truncdfsf2.lean` states them for the harness at its entry.
-/

namespace Builtins.Float

open Sbpf Ieee754

/-- The code of `__truncdfsf2` is a leaf: it stays in its slots and calls nothing. -/
theorem truncdfsf2_leaf : Generated.Code.truncdfsf2.LeafOk := by leaf_ok

-- Two `vcgen_tac` runs: elaborate them one after the other, to keep the peak memory down.
set_option Elab.async false

/-- `truncdfsf2Spec` is not vacuous: a real call entry meets its `pre` and bound (proved). -/
theorem truncdfsf2Spec_feasible (p : Program) (e : Nat) : truncdfsf2Spec.Feasible p e :=
  feasible_of_entryState (cu := 1000) (callEntry_frameOk (entryState_callEntry p _ _)) (by decide_pc)

/-- Layer 1: the bytecode's result is the transcription `truncdfsf2Impl` of its input. -/
def truncdfsf2ImplSpec : Spec :=
  { truncdfsf2Spec with post := fun s s' => s'.regs 0 = truncdfsf2Impl (s.regs 1) }

set_option maxHeartbeats 2000000 in
/-- `__truncdfsf2` computes `truncdfsf2Impl r1` within 33 CUs, writing no memory. -/
theorem truncdfsf2_impl_local : Satisfies Generated.Code.truncdfsf2.prog 0 truncdfsf2ImplSpec := by
  vcgen_tac [truncdfsf2ImplSpec, truncdfsf2Spec, truncdfsf2Impl]

/-- `truncdfsf2_impl_local`, wherever a program holds the code. -/
theorem truncdfsf2_impl_at (p : Program) (e : Nat) (h : Contains p e Generated.Code.truncdfsf2) : Satisfies p e truncdfsf2ImplSpec :=
  truncdfsf2_impl_local.at_leaf truncdfsf2_leaf h (by pc_free)

/-- The semantics of `__truncdfsf2`, the same for every build: `truncdfsf2Spec` without its bound
(`Builtins/Correct.lean`). -/
def truncdfsf2Sem : SemSpec := truncdfsf2Spec.sem

/-- `__truncdfsf2` meets `truncdfsf2Spec`: layer 1 (`truncdfsf2_impl`) and layer 2. -/
theorem truncdfsf2_verified_at (p : Program) (e : Nat) (h : Contains p e Generated.Code.truncdfsf2) : Verified p e (truncdfsf2Sem.withBound truncdfsf2Spec.cuBound) :=
  show Verified p e truncdfsf2Spec from {
  sat := (truncdfsf2_impl_at p e h).mono (fun _ h => h)
    (fun s s' _ h => by
      simp only [truncdfsf2ImplSpec] at h
      simp only [truncdfsf2Spec]
      rw [h]
      exact truncdfsf2Impl_agrees _)
    (fun _ _ _ h => h) (fun _ _ => Nat.le_refl _)
  feasible := (truncdfsf2Spec_feasible p e)
  cuIndep := fun _ _ => rfl }

/-- Every build of `__truncdfsf2` must meet `truncdfsf2Sem`: this one does (within the harness bound). -/
theorem truncdfsf2_correct_at (p : Program) (e : Nat) (h : Contains p e Generated.Code.truncdfsf2) : Correct p e truncdfsf2Sem :=
  (truncdfsf2_verified_at p e h).correct

/-! ## No vacuity -/

/-- The subnormal `2^-150` (`0x3690000000000000`). -/
def truncdfsf2WitnessAt (e : Nat) : State :=
  argState e 33 0x3690000000000000#64 0 0 0

/-- On `truncdfsf2WitnessAt`'s input, the run takes exactly 33 CUs. -/
def truncdfsf2CuSpec : Spec :=
  { truncdfsf2Spec with
    pre := fun s => s.regs 1 = 0x3690000000000000#64 ∧ 33 ≤ s.cu
    post := fun s s' => s'.cu + 33 = s.cu }

set_option maxHeartbeats 2000000 in
theorem truncdfsf2_cu_worst_local : Satisfies Generated.Code.truncdfsf2.prog 0 truncdfsf2CuSpec := by
  vcgen_tac [truncdfsf2CuSpec, truncdfsf2Spec]

/-- `truncdfsf2_cu_worst_local`, wherever a program holds the code. -/
theorem truncdfsf2_cu_worst_at (p : Program) (e : Nat) (h : Contains p e Generated.Code.truncdfsf2) : Satisfies p e truncdfsf2CuSpec :=
  truncdfsf2_cu_worst_local.at_leaf truncdfsf2_leaf h (by pc_free)

/-- The result plus one. -/
def truncdfsf2PostPlusOne (s s' : State) : Prop :=
  s'.regs 0 = truncdfsf2Impl (s.regs 1) + 1

theorem truncdfsf2_not_wrong_post_at (p : Program) (e : Nat) (h : Contains p e Generated.Code.truncdfsf2) :
    ¬ Correct p e { truncdfsf2Sem with post := truncdfsf2PostPlusOne } :=
  have hp : truncdfsf2Sem.pre (truncdfsf2WitnessAt e) := (callEntry_frameOk (argState_callEntry p _ _ _ _ _ _))
  Correct.refute_post (sem := truncdfsf2Sem) (truncdfsf2_impl_at p e h) (fun _ _ => rfl) (truncdfsf2WitnessAt e)
    (fun _ => hp) (fun _ => hp) rfl (argState_frames _ _ _ _ _ _) fun _ s' h h' => by
      simp only [truncdfsf2ImplSpec, truncdfsf2PostPlusOne] at h h'
      rw [h] at h'
      simp at h'

theorem truncdfsf2_not_cu32_at (p : Program) (e : Nat) (h : Contains p e Generated.Code.truncdfsf2) :
    ¬ Satisfies p e { truncdfsf2Spec with cuBound := fun _ => 32 } :=
  (truncdfsf2_cu_worst_at p e h).refute_cu (truncdfsf2WitnessAt e) (callEntry_frameOk (argState_callEntry p _ _ _ _ _ _)) ⟨rfl, Nat.le_refl _⟩ rfl
    (argState_frames _ _ _ _ _ _) (by decide_pc) (by decide_pc) (fun _ h => h) (by decide_pc)

end Builtins.Float
