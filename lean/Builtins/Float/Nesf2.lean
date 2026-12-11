import Sbpf.VcgenTac
import Builtins.Generated.Program
import Builtins.Generated.Entries
import Ieee754.Binary32
import Builtins.Float.Entry
import Builtins.Float.CmpSf
import Builtins.NoVacuity
import Builtins.Float.Nesf2.Spec
import Builtins.Correct

/-!
# `__nesf2`: f32 comparison, `a ≠ b` (proved)

ABI: an f32 argument travels in a 64-bit register, its bits in the low half. LLVM's callers
zero-extend it (`r1 <<= 32; r1 >>= 32` before the call, or an `ldxw`), but the spec assumes
nothing about the high half, and the bytecode reads only the low half (the masks with
`0x7fffffff` and the shifts left by 32). `a` is in `r1`, `b` in `r2`; the harness calls
the symbol through a `callx` with the payload's registers as they are (high halves set in
some scenarios), and the result comes back in `r0`.

Contract: `r0` is compiler-builtins' value, `leResultSf` (`Builtins/Float/CmpSfSpec.lean`) of the low halves: `-1`, `0`, `1` (as a 64-bit value, sign-extended) for `a < b`, `a = b` (`-0 = +0`), `a > b`, and `1` if either operand is NaN. The spec states `≠ 0` iff `Binary32.eq a b` is false for both the `i64` and the `i32` reading.

The function is a leaf: no `call`/`callx` and no load or store, so its footprint is empty
and it needs no call-depth headroom.

The bytecode (26 instructions, `__lesf2`, `__ltsf2`, `__eqsf2` and `__nesf2`
byte-identical) is `cmp_f32_le` of `src/float/cmpsf.rs`, `__gesf2`'s algorithm with `1`
for unordered.

Proof, in two layers:

1. `nesf2_impl`: the bytecode computes `cmpSfLe (r1) (r2)`, the transcription of the Rust
   source in `Builtins/Float/CmpSf.lean` (`vcgen_tac`).
2. `CmpSf.lean`: `cmpSfLe_eq_leResultSf`, `leResultSf_ne`, `lo32_leResultSf_ne`, pure statements about the reference model, with no reference
   to the bytecode.

`nesf2_verified` combines them with `Satisfies.mono`.

No vacuity (semantic, `Sbpf/NoVacuity.lean`): `nesf2_not_wrong_post` refutes the post with
the result plus one (`a = b = -1.0` (`0xbf800000`): both negative and equal, the longest path; the result is `0`). `nesf2_cu_worst` shows that this input takes exactly 22
CUs (the longest path), so `nesf2_not_cu21` refutes the bound 21.
-/

namespace Builtins.Float

open Sbpf Ieee754

/-- `nesf2Spec` is not vacuous: a real call entry meets its `pre` and bound (proved). -/
theorem nesf2Spec_feasible : nesf2Spec.Feasible Generated.program nesf2Entry :=
  feasible_of_entryState (cu := 1000) (callEntry_frameOk (entryState_callEntry Generated.program _ _)) (by decide)

/-- Layer 1: the bytecode's result is the transcription `cmpSfLe` of its inputs. -/
def nesf2ImplSpec : Spec :=
  { nesf2Spec with post := fun s s' => s'.regs 0 = cmpSfLe (s.regs 1) (s.regs 2) }

/-- `__nesf2` computes `cmpSfLe r1 r2` within 22 CUs, writing no memory. -/
theorem nesf2_impl : Satisfies Generated.program nesf2Entry nesf2ImplSpec := by
  vcgen_tac [nesf2ImplSpec, nesf2Spec, nesf2Entry, cmpSfLe]

/-- The semantics of `__nesf2`, the same for every build: `nesf2Spec` without its bound
(`Builtins/Correct.lean`). -/
def nesf2Sem : SemSpec := nesf2Spec.sem

/-- `__nesf2` meets `nesf2Spec`: layer 1 (`nesf2_impl`) and layer 2. -/
theorem nesf2_verified : Verified Generated.program nesf2Entry (nesf2Sem.withBound nesf2Spec.cuBound) :=
  show Verified Generated.program nesf2Entry nesf2Spec from {
  sat := nesf2_impl.mono (fun _ h => h)
    (fun s s' _ h => by
      simp only [nesf2ImplSpec] at h
      simp only [nesf2Spec]
      rw [h, cmpSfLe_eq_leResultSf]
      exact ⟨rfl, leResultSf_ne _ _, lo32_leResultSf_ne _ _⟩)
    (fun _ _ _ h => h) (fun _ _ => Nat.le_refl _)
  feasible := nesf2Spec_feasible
  cuIndep := fun _ _ => rfl }

/-- Every build of `__nesf2` must meet `nesf2Sem`: this one does (within the harness bound). -/
theorem nesf2_correct : Correct Generated.program nesf2Entry nesf2Sem :=
  nesf2_verified.correct

/-! ## No vacuity -/

/-- `a = b = -1.0` (`0xbf800000`): both negative and equal, the longest path; the result is `0`. -/
def nesf2Witness : State :=
  argState nesf2Entry 22 0x00000000bf800000#64 0x00000000bf800000#64 0 0

/-- On `nesf2Witness`'s inputs, the run takes exactly 22 CUs. -/
def nesf2CuSpec : Spec :=
  { nesf2Spec with
    pre := fun s => s.regs 1 = 0x00000000bf800000#64 ∧ s.regs 2 = 0x00000000bf800000#64 ∧
      22 ≤ s.cu
    post := fun s s' => s'.cu + 22 = s.cu }

theorem nesf2_cu_worst : Satisfies Generated.program nesf2Entry nesf2CuSpec := by
  vcgen_tac [nesf2CuSpec, nesf2Spec, nesf2Entry]

/-- The result plus one. -/
def nesf2PostPlusOne (s s' : State) : Prop :=
  s'.regs 0 = cmpSfLe (s.regs 1) (s.regs 2) + 1

theorem nesf2_not_wrong_post :
    ¬ Correct Generated.program nesf2Entry { nesf2Sem with post := nesf2PostPlusOne } :=
  have hp : nesf2Sem.pre nesf2Witness := (callEntry_frameOk (argState_callEntry Generated.program _ _ _ _ _ _))
  Correct.refute_post (sem := nesf2Sem) nesf2_impl (fun _ _ => rfl) nesf2Witness
    (fun _ => hp) (fun _ => hp) rfl (argState_frames _ _ _ _ _ _) fun _ s' h h' => by
      simp only [nesf2ImplSpec, nesf2PostPlusOne] at h h'
      rw [h] at h'
      simp at h'

theorem nesf2_not_cu21 :
    ¬ Satisfies Generated.program nesf2Entry { nesf2Spec with cuBound := fun _ => 21 } :=
  nesf2_cu_worst.refute_cu nesf2Witness (callEntry_frameOk (argState_callEntry Generated.program _ _ _ _ _ _)) ⟨rfl, rfl, Nat.le_refl _⟩ rfl
    (argState_frames _ _ _ _ _ _) (by decide) (by decide) (fun _ h => h) (by decide)

end Builtins.Float
