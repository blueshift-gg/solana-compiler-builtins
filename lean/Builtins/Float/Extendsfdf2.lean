import Sbpf.VcgenTac
import Builtins.Generated.Program
import Builtins.Generated.Entries
import Ieee754.Binary32
import Builtins.Float.Entry
import Builtins.Float.Extendsfdf2Math
import Builtins.NoVacuity
import Builtins.Float.Extendsfdf2.Spec
import Builtins.Correct

/-!
# `__extendsfdf2`: f32 to f64, exact (proved)

ABI: the f32 argument travels in `r1`, its bits in the low half. LLVM's callers zero-extend
it (a softened `float` libcall argument is `zeroext`: `r1 <<= 32; r1 >>= 32` before the
call, or an `ldxw`), but the spec assumes nothing about the high half, and the bytecode
reads only the low half (`r1 & 0x7fffffff`, and the sign moved up by `<< 32`). The
binary64 result comes back in `r0`.

Contract: `r0` is `Binary32.toBinary64` of the low half, the exact binary64 value (every
binary32 is one): `±0`, `±∞`, normals rebiased, subnormals normalized. A NaN gives a NaN
(`Binary64.AgreesNaN`); the bytecode keeps the payload, shifted into the binary64
fraction, and does not set the quiet bit (the host's conversion does).

The function is a leaf: no `call`/`callx` and no load or store, so its footprint is empty
and it needs no call-depth headroom.

The bytecode (42 slots, `e = extendsfdf2Entry`) is `src/float/extendsfdf2.rs`: a normal,
infinite or NaN input is `abs << 29` plus `(1023 - 127) << 52` (or `0x7000 << 48`, which
makes the exponent field 2047); a zero is the sign alone; a subnormal is normalized by a
branchy binary search (shifts by 12, 6, 3, 2 and 1 while the significand is below
`2^12`, `2^18`, `2^21`, `2^22`, `2^23`), each step one branch around a shift and an add
(`core::hint::cold_path` keeps LLVM from turning the steps into selects).

Proof, in two layers:

1. `extendsfdf2_impl`: the bytecode computes `extImpl (r1)`, the transcription of the bytecode in
   `Builtins/Float/Extendsfdf2Math.lean` (`vcgen_tac`).
2. `Extendsfdf2Math.lean`: `extImpl_agrees`, a pure statement about the reference models, with no
   reference to the bytecode.

`extendsfdf2_verified` combines them with `Satisfies.mono`.

No vacuity (semantic, `Sbpf/NoVacuity.lean`): `extendsfdf2_not_wrong_post` refutes the post with
the result plus one, and `extendsfdf2_cu_worst` shows that the smallest subnormal `0x00000001` (every normalization step) takes exactly 30 CUs (the
longest path), so `extendsfdf2_not_cu29` refutes the bound 29.
-/

namespace Builtins.Float

open Sbpf Ieee754

-- Two `vcgen_tac` runs: elaborate them one after the other, to keep the peak memory down.
set_option Elab.async false

/-- `extendsfdf2Spec` is not vacuous: a real call entry meets its `pre` and bound (proved). -/
theorem extendsfdf2Spec_feasible : extendsfdf2Spec.Feasible Generated.program extendsfdf2Entry :=
  feasible_of_entryState (cu := 1000) (callEntry_frameOk (entryState_callEntry Generated.program _ _)) (by decide)

/-- Layer 1: the bytecode's result is the transcription `extImpl` of its input. -/
def extendsfdf2ImplSpec : Spec :=
  { extendsfdf2Spec with post := fun s s' => s'.regs 0 = extImpl (s.regs 1) }

set_option maxHeartbeats 2000000 in
/-- `__extendsfdf2` computes `extImpl r1` within 30 CUs, writing no memory. -/
theorem extendsfdf2_impl : Satisfies Generated.program extendsfdf2Entry extendsfdf2ImplSpec := by
  vcgen_tac [extendsfdf2ImplSpec, extendsfdf2Spec, extendsfdf2Entry, extImpl, extSub2, extSub3, extSub4, extTail]

/-- The semantics of `__extendsfdf2`, the same for every build: `extendsfdf2Spec` without its bound
(`Builtins/Correct.lean`). -/
def extendsfdf2Sem : SemSpec := extendsfdf2Spec.sem

/-- `__extendsfdf2` meets `extendsfdf2Spec`: layer 1 (`extendsfdf2_impl`) and layer 2. -/
theorem extendsfdf2_verified : Verified Generated.program extendsfdf2Entry (extendsfdf2Sem.withBound extendsfdf2Spec.cuBound) :=
  show Verified Generated.program extendsfdf2Entry extendsfdf2Spec from {
  sat := extendsfdf2_impl.mono (fun _ h => h)
    (fun s s' _ h => by
      simp only [extendsfdf2ImplSpec] at h
      simp only [extendsfdf2Spec]
      rw [h]
      exact extImpl_agrees _)
    (fun _ _ _ h => h) (fun _ _ => Nat.le_refl _)
  feasible := extendsfdf2Spec_feasible
  cuIndep := fun _ _ => rfl }

/-- Every build of `__extendsfdf2` must meet `extendsfdf2Sem`: this one does (within the harness bound). -/
theorem extendsfdf2_correct : Correct Generated.program extendsfdf2Entry extendsfdf2Sem :=
  extendsfdf2_verified.correct

/-! ## No vacuity -/

/-- The smallest subnormal `0x00000001` (every normalization step). -/
def extendsfdf2Witness : State :=
  argState extendsfdf2Entry 30 0x0000000000000001#64 0 0 0

/-- On `extendsfdf2Witness`'s input, the run takes exactly 30 CUs. -/
def extendsfdf2CuSpec : Spec :=
  { extendsfdf2Spec with
    pre := fun s => s.regs 1 = 0x0000000000000001#64 ∧ 30 ≤ s.cu
    post := fun s s' => s'.cu + 30 = s.cu }

set_option maxHeartbeats 2000000 in
theorem extendsfdf2_cu_worst : Satisfies Generated.program extendsfdf2Entry extendsfdf2CuSpec := by
  vcgen_tac [extendsfdf2CuSpec, extendsfdf2Spec, extendsfdf2Entry]

/-- The result plus one. -/
def extendsfdf2PostPlusOne (s s' : State) : Prop :=
  s'.regs 0 = extImpl (s.regs 1) + 1

theorem extendsfdf2_not_wrong_post :
    ¬ Correct Generated.program extendsfdf2Entry { extendsfdf2Sem with post := extendsfdf2PostPlusOne } :=
  have hp : extendsfdf2Sem.pre extendsfdf2Witness := (callEntry_frameOk (argState_callEntry Generated.program _ _ _ _ _ _))
  Correct.refute_post (sem := extendsfdf2Sem) extendsfdf2_impl (fun _ _ => rfl) extendsfdf2Witness
    (fun _ => hp) (fun _ => hp) rfl (argState_frames _ _ _ _ _ _) fun _ s' h h' => by
      simp only [extendsfdf2ImplSpec, extendsfdf2PostPlusOne] at h h'
      rw [h] at h'
      simp at h'

theorem extendsfdf2_not_cu29 :
    ¬ Satisfies Generated.program extendsfdf2Entry { extendsfdf2Spec with cuBound := fun _ => 29 } :=
  extendsfdf2_cu_worst.refute_cu extendsfdf2Witness (callEntry_frameOk (argState_callEntry Generated.program _ _ _ _ _ _)) ⟨rfl, Nat.le_refl _⟩ rfl
    (argState_frames _ _ _ _ _ _) (by decide) (by decide) (fun _ h => h) (by decide)

end Builtins.Float
