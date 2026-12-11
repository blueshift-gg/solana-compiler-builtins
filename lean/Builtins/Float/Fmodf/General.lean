import Builtins.Float.Fmodf.Layer1
import Builtins.Float.Fmodf.Math
import Builtins.Float.Fmodf.Worst
import Builtins.Float.Entry
import Builtins.Witness
import Builtins.Correct

/-!
# `fmodf`: the f32 remainder (proved, for any program that holds its code)

ABI (the harness wrapper's call site, and `libcall-probe`'s callers of `%` on `f32`): the
f32 bit patterns of `x` and `y` in the low halves of `r1` and `r2` (the high halves may
hold anything), the result's in `r0`, zero-extended; the wrapper reaches it through `callx`.
`fmodf` is the libm symbol codegen calls for `%` on `f32`, `f32::rem_euclid` and
`f32::div_euclid` (`docs/libcalls.md`); source `src/float/fmodf.rs`.

The bytecode (`Builtins.Generated.Code.fmodf`, from slot `e` of a program that holds it): the NaN tests (`|x| ≥ ∞`, `y = ±0` or NaN; `e + 0..11`),
`|x| | sign` for `|x| < |y|` (`e + 19`, joining the final `or` at `e + 78`), else the
significands `mx`, `my` (`2^23 + f`, or the bits if subnormal) and the exponents less one
`ex`, `ey` (`0` for a subnormal; `e + 20..39`); the loop (`e + 42..45`) reduces
`r = (r << 40) mod my` while `d = ex - ey > 39`, then `r = (r << d) mod my` (`e + 46..47`).
A zero remainder returns `±0` with `x`'s sign; otherwise the halving steps by 16 or 8, 4, 2
and 1 (`e + 50..69`) count the shift `S` that brings `r` to `[2^23, 2^24)`, and the result
is `((ey - S) << 23) + (r << S)` (normal) or `r << ey` (subnormal, `S > ey`), with `x`'s
sign (`e + 70..79`). Every value stays below `2^32`.

Contract (`fmodfSpec`, `Fmodf/Spec.lean`): `r0 < 2^32`, and its low half `fmodfAgrees` with
`Binary32.fmod` of the low halves (`Ieee754/Binary32/Fmod.lean`): `x - trunc(x / y) · y`,
exact, with the sign of `x`, bit for bit, and a quiet NaN (`f32::NAN`) for a NaN operand,
`x = ±∞` or `y = ±0`. A leaf with no load or store.

Proof, in two layers:

1. `fmodf_impl_at` (`Fmodf/Layer1.lean`): the bytecode computes `fmodfImpl`
   (`Fmodf/Impl.lean`) within `fmodfCost` CUs, with cut points at the loop head and the
   tail (`Fmodf/Annot.lean`).
2. `fmodfImpl_agrees` (`Fmodf/Math.lean`): `fmodfImpl x y < 2^32` and its low half agrees
   with the model, for every pair of registers.

CU bound `fmodfCost x y` (`Fmodf/Spec.lean`): 36 (+2 per subnormal operand) + 4 per 40
bits of the exponent difference + `fmodfNormMax ey` (26 or 27); at most 88, which the
witness of `Fmodf/Worst.lean` uses. No vacuity: `fmodf_not_wrong_post` refutes the post
with the result plus one for every build; `fmodf_not_cu` refutes the bound minus one.

Every theorem here is about any program `p` that holds the code from a slot `e`
(`Contains p e Code.fmodf`): the proofs run on the code alone (`Code.fmodf.prog`, from slot 0)
and move to `p` (`Satisfies.at_leaf`, `runRet_at_leaf`). `Builtins/Float/Fmodf.lean` states them
for the harness at its entry.
-/

namespace Builtins.Float

open Sbpf Ieee754

theorem fmodfSpec_feasible (p : Program) (e : Nat) : fmodfSpec.Feasible p e :=
  feasible_of_entryState (cu := 1000)
    (callEntry_frameOk (entryState_callEntry p _ _)) (by decide_pc)

/-- The semantics of `fmodf`, the same for every build: `fmodfSpec` without its bound
(`Builtins/Correct.lean`). -/
def fmodfSem : SemSpec := fmodfSpec.sem

/-- `fmodf` meets `fmodfSpec`: `fmodf_impl_at` and `fmodfImpl_agrees`. -/
theorem fmodf_verified_at (p : Program) (e : Nat) (h : Contains p e Generated.Code.fmodf) :
    Verified p e (fmodfSem.withBound fmodfSpec.cuBound) :=
  show Verified p e fmodfSpec from {
  sat := (fmodf_impl_at p e h).mono (fun _ h => h)
    (fun s s' _ h => by
      simp only [fmodfImplSpec, fmodfSpec] at h ⊢; rw [h]; exact fmodfImpl_agrees _ _)
    (fun _ _ _ h => h) (fun _ _ => Nat.le_refl _)
  feasible := fmodfSpec_feasible p e
  cuIndep := fun _ _ => rfl }

/-- Every build of `fmodf` must meet `fmodfSem`: this one does (within the harness bound). -/
theorem fmodf_correct_at (p : Program) (e : Nat) (h : Contains p e Generated.Code.fmodf) :
    Correct p e fmodfSem :=
  (fmodf_verified_at p e h).correct

/-! ## No vacuity -/

/-- The result plus one. -/
def fmodfPostPlusOne (s s' : State) : Prop :=
  f32Arg (s'.regs 0) = Binary32.fmod (f32Arg (s.regs 1)) (f32Arg (s.regs 2)) + 1

/-- `7.0 % 3.0 = 1.0` (`f32`): the post with the result plus one is refuted for every build. -/
theorem fmodf_not_wrong_post_at (p : Program) (e : Nat) (h : Contains p e Generated.Code.fmodf) :
    ¬ Correct p e { fmodfSem with post := fmodfPostPlusOne } :=
  have hp : fmodfSpec.pre (argState e 1000 0x40e00000#64 0x40400000#64 0 0) :=
    (callEntry_frameOk (argState_callEntry p _ _ _ _ _ _))
  have hv : Binary32.fmod 0x40e00000#32 0x40400000#32 = 0x3f800000#32 := by decide +kernel
  Correct.refute_post (sp := fmodfSpec) (fmodf_verified_at p e h).sat (fmodf_verified_at p e h).cuIndep
    (argState e 1000 0x40e00000#64 0x40400000#64 0 0)
    (fun _ => hp) (fun _ => hp) rfl (argState_frames _ _ _ _ _ _) fun k s' h h' => by
      have h1 : f32Arg (({ argState e 1000 0x40e00000#64 0x40400000#64 0 0 with
        cu := k } : State).regs 1) = 0x40e00000#32 := rfl
      have h2 : f32Arg (({ argState e 1000 0x40e00000#64 0x40400000#64 0 0 with
        cu := k } : State).regs 2) = 0x40400000#32 := rfl
      simp only [fmodfSpec, fmodfPostPlusOne, h1, h2, hv, fmodfAgrees] at h h'
      rw [ite_eq_right_of_eq_false _ _ (eq_false (by decide))] at h
      rw [h.2] at h'
      exact absurd h' (by decide)

/-- The bound minus one fails on the costliest input. -/
theorem fmodf_not_cu_at (p : Program) (e : Nat) (h : Contains p e Generated.Code.fmodf) :
    ¬ Satisfies p e
      { fmodfSpec with cuBound := fun s => fmodfCost (s.regs 1) (s.regs 2) - 1 } :=
  Satisfies.refute_fault (fmodfWitnessAt e 87)
    (callEntry_frameOk (argState_callEntry p _ _ _ _ _ _)) rfl
    (argState_frames _ _ _ _ _ _) (by decide_pc) (fmodf_faults_at p e h)

end Builtins.Float
