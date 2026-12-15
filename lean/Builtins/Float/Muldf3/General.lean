import Sbpf.Triple
import Ieee754.Binary64
import Builtins.Float.Entry
import Builtins.Float.Muldf3.Layer1
import Builtins.Float.Muldf3.Math
import Builtins.Float.Muldf3.Worst
import Builtins.Witness
import Builtins.Float.Muldf3.Spec
import Builtins.Correct

/-!
# `__muldf3`: f64 multiplication (proved, for any program that holds its code)

ABI (the harness wrapper's call site, `llvm-objdump` of
`program-test/target/bpfel-unknown-none/release/libprogram_test.so`): `a` and `b` are
passed as their IEEE-754 bit patterns, `a` in `r1` and `b` in `r2`
(`ldxdw r1, [r10 - 0x20]; ldxdw r2, [r10 - 0x18]` right before the `call` at slot
2598), and the result comes back in `r0` (stored with `stxdw [r10 - 0x10], r0` right
after the call).

Contract: `r0` is `a · b` rounded to nearest, ties to even (`Binary64.mul`), bit for bit
including the sign of zero; where the IEEE result is NaN, any NaN.

The function is a leaf: no `call`/`callx` and no load or store, so its footprint is
empty and it needs no call-depth headroom.

Proof, in two layers:

1. `Muldf3.muldf3_impl_at` (`Builtins/Float/Muldf3/Layer1.lean`, with the annotation in
   `Muldf3/Annot.lean` and the obligations in `Muldf3/{Entry,Norm,Join}.lean`): the
   bytecode returns `muldf3Impl (r1) (r2)`, the transcription of `src/float/muldf3.rs` in
   `Muldf3/Impl.lean`, within 195 CUs (the variants are split by whether both operands
   are subnormal, `Muldf3/Annot.lean`).
2. `Muldf3.muldf3Impl_agrees` (`Muldf3/Math.lean`): `AgreesNaN (mul a b) (muldf3Impl a b)`
   for all `a`, `b`, a pure statement about the reference model. The special operands are
   bit-pattern facts (`Muldf3/{Bits,Front}.lean`); on finite nonzero operands the
   normalization (`Muldf3/Bits.lean`: `M = m·2^u ∈ [2^52, 2^53)`), the 128-bit product in
   32-bit limbs (`Muldf3/Wide.lean`), its one-bit normalization (`Muldf3/Core.lean`) and
   the rounding and packing (`Muldf3/Pack.lean`: overflow, normal results, and subnormal
   results with the shifted-out sticky bit) give the model's `roundExact (ma·mb) (ea + eb)`.

`muldf3_verified_at` combines them with `Satisfies.mono`.

Every theorem here is about any program `p` that holds the code from a slot `e`
(`Contains p e Code.muldf3`): the proofs run on the code alone (`Code.muldf3.prog`, from slot
0) and move to `p` (`Satisfies.at_leaf`, `runRet_at_leaf`). `Builtins/Float/Muldf3.lean`
states them for the harness at its entry.

No vacuity (semantic, `Sbpf/NoVacuity.lean`): `muldf3_not_wrong_post` refutes the
post with the result plus one (on `0x1 · 0x1`, the smallest subnormal squared, result
`+0`). The bound 195 is **tight**: it is the cost of the worst feasible path (proved by
`muldf3_impl`), and `Muldf3.Worst.faults_at` runs `a = b = 0x0000000000000001` in the
kernel: given 194 CUs it runs out, so `muldf3_not_cu194` refutes every bound below 195. The longest
syntactic path (221 CUs) is not feasible (`Builtins/Float/Muldf3/Worst.lean`).
-/

namespace Builtins.Float

open Sbpf Ieee754.Binary64

/-- `muldf3Spec` is not vacuous: a real call entry meets its `pre` and bound (proved). -/
theorem muldf3Spec_feasible (p : Program) (e : Nat) : muldf3Spec.Feasible p e :=
  feasible_of_entryState (cu := 1000) (callEntry_frameOk (entryState_callEntry p _ _)) (by decide_pc)

/-- The semantics of `__muldf3`, the same for every build: `muldf3Spec` without its bound
(`Builtins/Correct.lean`). -/
def muldf3Sem : SemSpec := muldf3Spec.sem

/-- `__muldf3` meets `muldf3Spec`. -/
theorem muldf3_verified_at (p : Program) (e : Nat) (h : Contains p e Generated.Code.muldf3) :
    Verified p e (muldf3Sem.withBound muldf3Spec.cuBound) :=
  show Verified p e muldf3Spec from {
  sat := (Muldf3.muldf3_impl_at p e h).mono (fun _ _ => trivial)
    (fun s s' _ h => by
      show AgreesNaN (mul (s.regs 1) (s.regs 2)) (s'.regs 0)
      rw [show s'.regs 0 = Muldf3.muldf3Impl (s.regs 1) (s.regs 2) from h]
      exact Muldf3.muldf3Impl_agrees _ _)
    (fun _ _ _ h => h) (fun _ _ => Nat.le_refl _)
  feasible := muldf3Spec_feasible p e
  cuIndep := fun _ _ => rfl }

/-- Every build of `__muldf3` must meet `muldf3Sem`: this one does (within the harness bound). -/
theorem muldf3_correct_at (p : Program) (e : Nat) (h : Contains p e Generated.Code.muldf3) :
    Correct p e muldf3Sem :=
  (muldf3_verified_at p e h).correct

/-! ## No vacuity -/

/-- The result plus one. -/
def muldf3PostPlusOne (s s' : State) : Prop :=
  s'.regs 0 = mul (s.regs 1) (s.regs 2) + 1

/-- A result that agrees with `e` and is not a NaN is `e`. -/
theorem agreesNaN_eq {e r : BitVec 64} (h : AgreesNaN e r) (hr : isNaN r = false) : r = e := by
  unfold AgreesNaN at h
  split at h
  · rw [hr] at h; exact absurd h (by decide)
  · exact h

/-- `0x1 · 0x1` is `+0` (through the transcription, which agrees with the model: evaluating
the model's `mul` on these operands directly is too costly for `decide`). -/
theorem mul_witness {a b : BitVec 64} (ha : a = 0x1#64) (hb : b = 0x1#64) :
    mul a b = 0x0#64 := by
  have hi : Muldf3.muldf3Impl a b = 0x0#64 := by
    rw [ha, hb]; exact (by decide : Muldf3.muldf3Impl 0x1#64 0x1#64 = 0x0#64)
  have h := agreesNaN_eq (Muldf3.muldf3Impl_agrees a b) (by rw [hi]; decide)
  rw [hi] at h; exact h.symm

-- (the linter walks the proof term and would evaluate the model's `mul`)
set_option linter.constructorNameAsVariable false in
/-- The post with the result plus one fails on `0x1 · 0x1` (result `+0`, so `+1` is the
subnormal `0x1`, not a NaN). -/
theorem muldf3_not_wrong_post_at (p : Program) (e : Nat) (h : Contains p e Generated.Code.muldf3) :
    ¬ Correct p e { muldf3Sem with post := muldf3PostPlusOne } :=
  have hp : muldf3Spec.pre (Muldf3.Worst.witnessAt e 195) := (callEntry_frameOk (argState_callEntry p _ _ _ _ _ _))
  Correct.refute_post (sp := muldf3Spec) (muldf3_verified_at p e h).sat
    (muldf3_verified_at p e h).cuIndep (Muldf3.Worst.witnessAt e 195)
    (fun _ => hp) (fun _ => hp) rfl (argState_frames _ _ _ _ _ _) fun _ s' h h' => by
      have hv := mul_witness (a := (Muldf3.Worst.witnessAt e 195).regs 1)
        (b := (Muldf3.Worst.witnessAt e 195).regs 2) rfl rfl
      -- (`dsimp`, not a type ascription: unifying the posts would unfold `mul`)
      dsimp only [muldf3Spec, muldf3PostPlusOne] at h h'
      rw [hv] at h h'
      rw [h'] at h
      revert h; decide

/-- No spec bound below 195 holds: the worst feasible input runs out of
194 CUs, so the spec's bound is tight. -/
theorem muldf3_not_cu194_at (p : Program) (e : Nat) (h : Contains p e Generated.Code.muldf3) :
    ¬ Satisfies p e { muldf3Spec with cuBound := fun _ => 194 } :=
  Satisfies.refute_fault (Muldf3.Worst.witnessAt e 194)
    (callEntry_frameOk (argState_callEntry p _ _ _ _ _ _)) rfl (argState_frames _ _ _ _ _ _)
    (Nat.le_refl _) (Muldf3.Worst.faults_at p e h)

end Builtins.Float
