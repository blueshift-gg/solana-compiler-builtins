import Builtins.Float.Fmod.Layer1
import Builtins.Float.Fmod.Math
import Builtins.Float.Fmod.Worst
import Builtins.Float.Entry
import Builtins.Witness
import Builtins.Correct

/-!
# `fmod`: the f64 remainder (proved, for any program that holds its code)

ABI (the harness wrapper's call site): `x`'s bit pattern in `r1`, `y`'s in `r2`, the
result's in `r0`; the wrapper reaches it through `callx`. `fmod` is the libm symbol codegen
calls for `%` on `f64`, `f64::rem_euclid` and `f64::div_euclid` (`docs/libcalls.md`);
source `src/float/fmod.rs`.

The bytecode (`Builtins.Generated.Code.fmod`, from slot `e` of a program that holds it): the NaN tests (`|x| ≥ ∞`, `y = ±0` or NaN; `e + 0..16`), `x`
for `|x| < |y|` (`e + 18`), `(|x| mod |y|) | sign` for two subnormals (`e + 25`, out of line
at `e + 116`), else the significands `mx = 2^52 + f`, `my` (`2^52 + f`, or `y`'s bits if
subnormal), `ey` (`y`'s biased exponent less one, `0` if subnormal) and the exponent
difference `d = E - 1 - ey` (`e + 26..47`); the first loop (`e + 49..66`) reduces
`r = (r << 11) mod my` eight times per round while `d > 87`, the second (`e + 69..72`) once
per step while `d > 10`, then `r = (r << d) mod my` (`e + 73..74`). A zero remainder returns
`±0` with `x`'s sign (`e + 75`); otherwise six halving steps (`e + 76..106`) count the shift
`S` that brings `r` to `[2^52, 2^53)`, and the result is `((ey - S) << 52) + (r << S)` (a
normal number) or `r << ey` (a subnormal one, `S > ey`), with `x`'s sign (`e + 107..115`).

Contract (`fmodSpec`, `Fmod/Spec.lean`): `AgreesQNaN (fmod x y) r0`: the model's
`x - trunc(x / y) · y`, exact, with the sign of `x` (`Ieee754/Binary64/Fmod.lean`), bit for
bit, and a quiet NaN (`f64::NAN`) for a NaN operand, `x = ±∞` or `y = ±0`. The function is
a leaf with no load or store: empty footprint, no call-depth headroom needed.

Proof, in two layers:

1. `fmod_impl_at` (`Fmod/Layer1.lean`, the tail's obligation in `Fmod/Tail.lean`): the bytecode
   computes `fmodImpl` (`Fmod/Impl.lean`) within `fmodCost` CUs, with cut points at the two
   loop heads and the tail, whose invariants say that the rest of the transcription on the
   live registers is the result (`Fmod/Annot.lean`).
2. `fmodImpl_agrees` (`Fmod/Math.lean`): `AgreesQNaN (fmod x y) (fmodImpl x y)` for every
   `x`, `y`: `fmodReduce_toNat` (the loops compute `mx · 2^d mod my`), `fmodNorm_spec` (the
   halving steps normalize), `fmodTail_eq` (the packing is the model's exact rounding).

CU bound `fmodCost x y` (`Fmod/Spec.lean`): 43 (+2 for a subnormal `y`) + 18 per round of
88 bits of `d` + 4 per 11 bits left + `fmodNormMax ey` (at most 33); at most 499 (a
costliest input: `program-test`'s `worst_cu`). No vacuity: `fmod_not_wrong_post` refutes the
post with the result plus one for every build; `fmod_not_cu` refutes the bound minus one by
a kernel run of an input that costs exactly the bound (`Fmod/Worst.lean`).

Every theorem here is about any program `p` that holds the code from a slot `e`
(`Contains p e Code.fmod`): the proofs run on the code alone (`Code.fmod.prog`, from slot 0) and
move to `p` (`Satisfies.at_leaf`, `runRet_at_leaf`). `Builtins/Float/Fmod.lean` states them for
the harness at its entry.
-/

namespace Builtins.Float

open Sbpf Ieee754.Binary64

theorem fmodSpec_feasible (p : Program) (e : Nat) : fmodSpec.Feasible p e :=
  feasible_of_entryState (cu := 1000)
    (callEntry_frameOk (entryState_callEntry p _ _)) (by decide_pc)

/-- The semantics of `fmod`, the same for every build: `fmodSpec` without its bound
(`Builtins/Correct.lean`). -/
def fmodSem : SemSpec := fmodSpec.sem

/-- `fmod` meets `fmodSpec`: `fmod_impl_at` and `fmodImpl_agrees`. -/
theorem fmod_verified_at (p : Program) (e : Nat) (h : Contains p e Generated.Code.fmod) :
    Verified p e (fmodSem.withBound fmodSpec.cuBound) :=
  show Verified p e fmodSpec from {
  sat := (fmod_impl_at p e h).mono (fun _ h => h)
    (fun s s' _ h => by
      simp only [fmodImplSpec, fmodSpec] at h ⊢; rw [h]; exact fmodImpl_agrees _ _)
    (fun _ _ _ h => h) (fun _ _ => Nat.le_refl _)
  feasible := fmodSpec_feasible p e
  cuIndep := fun _ _ => rfl }

/-- Every build of `fmod` must meet `fmodSem`: this one does (within the harness bound). -/
theorem fmod_correct_at (p : Program) (e : Nat) (h : Contains p e Generated.Code.fmod) :
    Correct p e fmodSem :=
  (fmod_verified_at p e h).correct

/-! ## No vacuity -/

/-- The result plus one. -/
def fmodPostPlusOne (s s' : State) : Prop := s'.regs 0 = fmod (s.regs 1) (s.regs 2) + 1

/-- `7.0 % 3.0 = 1.0` (decided): the post with the result plus one is refuted for every build. -/
theorem fmod_not_wrong_post_at (p : Program) (e : Nat) (h : Contains p e Generated.Code.fmod) :
    ¬ Correct p e { fmodSem with post := fmodPostPlusOne } :=
  have hp : fmodSpec.pre (argState e 1000 0x401c000000000000#64 0x4008000000000000#64 0 0) :=
    (callEntry_frameOk (argState_callEntry p _ _ _ _ _ _))
  Correct.refute_post (sp := fmodSpec) (fmod_verified_at p e h).sat
    (fmod_verified_at p e h).cuIndep
    (argState e 1000 0x401c000000000000#64 0x4008000000000000#64 0 0)
    (fun _ => hp) (fun _ => hp) rfl (argState_frames _ _ _ _ _ _) fun _ s' h h' => by
      simp only [fmodSpec, fmodPostPlusOne, AgreesQNaN] at h h'
      rw [ite_eq_right_of_eq_false _ _ (eq_false (by decide_pc))] at h
      rw [h] at h'
      exact absurd h' (by decide_pc)

/-- The bound minus one fails on an input that costs exactly the bound. -/
theorem fmod_not_cu_at (p : Program) (e : Nat) (h : Contains p e Generated.Code.fmod) :
    ¬ Satisfies p e
      { fmodSpec with cuBound := fun s => fmodCost (s.regs 1) (s.regs 2) - 1 } :=
  Satisfies.refute_fault (fmodWitnessAt e 75)
    (callEntry_frameOk (argState_callEntry p _ _ _ _ _ _)) rfl
    (argState_frames _ _ _ _ _ _) (by decide_pc) (fmod_faults_at p e h)

end Builtins.Float
