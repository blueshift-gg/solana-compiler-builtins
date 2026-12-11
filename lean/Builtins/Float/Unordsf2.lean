import Sbpf.VcgenTac
import Builtins.Generated.Program
import Builtins.Generated.Entries
import Ieee754.Binary32
import Builtins.Float.Entry
import Builtins.Float.CmpSf
import Builtins.NoVacuity
import Builtins.Float.Unordsf2.Spec
import Builtins.Correct

/-!
# `__unordsf2`: f32 NaN test, `a` or `b` is NaN (proved)

ABI: an f32 argument travels in a 64-bit register, its bits in the low half. LLVM's callers
zero-extend it (`r1 <<= 32; r1 >>= 32` before the call, or an `ldxw`), but the spec assumes
nothing about the high half, and the bytecode reads only the low half (the masks with
`0x7fffffff` and the shifts left by 32). `a` is in `r1`, `b` in `r2`; the harness calls
the symbol through a `callx` with the payload's registers as they are (high halves set in
some scenarios), and the result comes back in `r0`.

Contract: `r0` is compiler-builtins' value, `unordResultSf` (`Builtins/Float/CmpSfSpec.lean`) of the low halves: `1` if either operand is NaN (`Binary32.unord`), else `0`. LLVM lowers `is_nan` (and the NaN arm of `clamp` and of float-to-signed-int `as`) to `__unordsf2(a, b) != 0` on all 64 bits; the spec states `≠ 0` iff `unord a b` for both the `i64` and the `i32` reading.

The function is a leaf: no `call`/`callx` and no load or store, so its footprint is empty
and it needs no call-depth headroom.

The bytecode (10 instructions) is `unord_f32` of `src/float/cmpsf.rs`: each operand's
bits below bit 31 are compared with `0x7f800000`, as `1`/`0`, and the two are or-ed
(`unordSfBits`). It has no loop; the ordered inputs run every instruction.

Proof, in two layers:

1. `unordsf2_impl`: the bytecode computes `unordSfBits (r1) (r2)`, the transcription of the Rust
   source in `Builtins/Float/CmpSf.lean` (`vcgen_tac`).
2. `CmpSf.lean`: `unordSfBits_eq_unordResultSf`, `unordResultSf_ne`, `lo32_unordResultSf_ne`, pure statements about the reference model, with no reference
   to the bytecode.

`unordsf2_verified` combines them with `Satisfies.mono`.

No vacuity (semantic, `Sbpf/NoVacuity.lean`): `unordsf2_not_wrong_post` refutes the post with
the result plus one (`a = b = +0`: ordered, so every instruction runs; the result is `0`). `unordsf2_cu_worst` shows that this input takes exactly 10
CUs (the longest path), so `unordsf2_not_cu9` refutes the bound 9.
-/

namespace Builtins.Float

open Sbpf Ieee754

/-- `unordsf2Spec` is not vacuous: a real call entry meets its `pre` and bound (proved). -/
theorem unordsf2Spec_feasible : unordsf2Spec.Feasible Generated.program unordsf2Entry :=
  feasible_of_entryState (cu := 1000) (callEntry_frameOk (entryState_callEntry Generated.program _ _)) (by decide)

/-- Layer 1: the bytecode's result is the transcription `unordSfBits` of its inputs. -/
def unordsf2ImplSpec : Spec :=
  { unordsf2Spec with post := fun s s' => s'.regs 0 = unordSfBits (s.regs 1) (s.regs 2) }

/-- `__unordsf2` computes `unordSfBits r1 r2` within 10 CUs, writing no memory. -/
theorem unordsf2_impl : Satisfies Generated.program unordsf2Entry unordsf2ImplSpec := by
  vcgen_tac [unordsf2ImplSpec, unordsf2Spec, unordsf2Entry, unordSfBits]

/-- The semantics of `__unordsf2`, the same for every build: `unordsf2Spec` without its bound
(`Builtins/Correct.lean`). -/
def unordsf2Sem : SemSpec := unordsf2Spec.sem

/-- `__unordsf2` meets `unordsf2Spec`: layer 1 (`unordsf2_impl`) and layer 2. -/
theorem unordsf2_verified : Verified Generated.program unordsf2Entry (unordsf2Sem.withBound unordsf2Spec.cuBound) :=
  show Verified Generated.program unordsf2Entry unordsf2Spec from {
  sat := unordsf2_impl.mono (fun _ h => h)
    (fun s s' _ h => by
      simp only [unordsf2ImplSpec] at h
      simp only [unordsf2Spec]
      rw [h, unordSfBits_eq_unordResultSf]
      exact ⟨rfl, unordResultSf_ne _ _, lo32_unordResultSf_ne _ _⟩)
    (fun _ _ _ h => h) (fun _ _ => Nat.le_refl _)
  feasible := unordsf2Spec_feasible
  cuIndep := fun _ _ => rfl }

/-- Every build of `__unordsf2` must meet `unordsf2Sem`: this one does (within the harness bound). -/
theorem unordsf2_correct : Correct Generated.program unordsf2Entry unordsf2Sem :=
  unordsf2_verified.correct

/-! ## No vacuity -/

/-- `a = b = +0`: ordered, so every instruction runs; the result is `0`. -/
def unordsf2Witness : State :=
  argState unordsf2Entry 10 0x0000000000000000#64 0x0000000000000000#64 0 0

/-- On `unordsf2Witness`'s inputs, the run takes exactly 10 CUs. -/
def unordsf2CuSpec : Spec :=
  { unordsf2Spec with
    pre := fun s => s.regs 1 = 0x0000000000000000#64 ∧ s.regs 2 = 0x0000000000000000#64 ∧
      10 ≤ s.cu
    post := fun s s' => s'.cu + 10 = s.cu }

theorem unordsf2_cu_worst : Satisfies Generated.program unordsf2Entry unordsf2CuSpec := by
  vcgen_tac [unordsf2CuSpec, unordsf2Spec, unordsf2Entry]

/-- The result plus one. -/
def unordsf2PostPlusOne (s s' : State) : Prop :=
  s'.regs 0 = unordSfBits (s.regs 1) (s.regs 2) + 1

theorem unordsf2_not_wrong_post :
    ¬ Correct Generated.program unordsf2Entry { unordsf2Sem with post := unordsf2PostPlusOne } :=
  have hp : unordsf2Sem.pre unordsf2Witness := (callEntry_frameOk (argState_callEntry Generated.program _ _ _ _ _ _))
  Correct.refute_post (sem := unordsf2Sem) unordsf2_impl (fun _ _ => rfl) unordsf2Witness
    (fun _ => hp) (fun _ => hp) rfl (argState_frames _ _ _ _ _ _) fun _ s' h h' => by
      simp only [unordsf2ImplSpec, unordsf2PostPlusOne] at h h'
      rw [h] at h'
      simp at h'

theorem unordsf2_not_cu9 :
    ¬ Satisfies Generated.program unordsf2Entry { unordsf2Spec with cuBound := fun _ => 9 } :=
  unordsf2_cu_worst.refute_cu unordsf2Witness (callEntry_frameOk (argState_callEntry Generated.program _ _ _ _ _ _)) ⟨rfl, rfl, Nat.le_refl _⟩ rfl
    (argState_frames _ _ _ _ _ _) (by decide) (by decide) (fun _ h => h) (by decide)

end Builtins.Float
