import Sbpf.Triple
import Builtins.Generated.Program
import Builtins.Generated.Entries
import Ieee754.Binary64
import Builtins.Float.Entry
import Builtins.Float.Adddf3.Swap
import Builtins.Float.Adddf3.Spec
import Builtins.Float.FdimMath
import Builtins.NoVacuity
import Sbpf.VcgenTac
import Builtins.Float.Fdim.Spec
import Builtins.Float.Fdim.Worst
import Builtins.Correct

/-!
# `fdim`: f64 positive difference (proved)

ABI (the harness wrapper's call site, `llvm-objdump` of
`program-test/target/bpfel-unknown-none/release/libprogram_test.so`): `a` and `b` are
passed as their IEEE-754 bit patterns, `a` in `r1` and `b` in `r2`, through a `callx`
(the harness calls the symbol through a black-boxed pointer), and the result comes back
in `r0`. Rust's deprecated `f64::abs_sub` calls `fdim` in the IR (upstream `libm`'s
otherwise).

Contract: `r0` is `fdim a b` (`Ieee754/Binary64/MinMax.lean`): `a - b` rounded to
nearest, ties to even (`Binary64.sub`) if `a > b`, `+0` if `a ≤ b`, bit for bit; where an
operand is NaN, a quiet NaN (the bytecode returns `f64::NAN`).

`fdim` tests each operand for NaN (returning `f64::NAN`), then compares the bit patterns
(signed, as `src/float/minmax.rs` does), and either returns `+0` or calls `__adddf3`
with `b`'s sign flipped (`lddw`, `xor64`, `call`, `exit`, as `__subdf3` does, without
`__subdf3`'s own call level). So it writes no memory of its own, but its `pre` gives
what the nested call needs (`Sbpf/Triple.lean`, "Composition"): one more frame below the
depth limit, and an `r10` that does not wrap when the frame is pushed.

Proof, in two layers:

1. `fdim_impl`: the bytecode computes `fdimImpl r1 r2` (`Builtins/Float/FdimMath.lean`),
   `vcgen_tac` with the nested call summarized by `Adddf3.adddf3_impl_swap`
   (`Builtins/Float/Adddf3/Swap.lean`): `__adddf3` returns `adddf3Impl a (b ^ SIGN_BIT)`
   within 236 CUs, or 234 when it swaps its operands. The path to the call where both
   operands are negative (`a <s b <s 0`) costs 2 CUs more than the other one, and there
   `|a| < |b|`, so `__adddf3` swaps (`fdim_swaps`): both paths come to `251`.
2. `fdimImpl_agrees`, `fdimImpl_quiet` (`Builtins/Float/FdimMath.lean`):
   `AgreesNaN (fdim a b) (fdimImpl a b)`, and `fdimImpl a b` is a quiet NaN if `a` or `b`
   is NaN.

`fdim_verified` combines them with `Satisfies.mono`.

No vacuity (semantic, `Sbpf/NoVacuity.lean`): `fdim_not_wrong_post` refutes the post with
the result plus one (on `fdim(3.5, 2.0) = 1.5`). The bound 252 is tight: `a =
0x0008000000000001`, `b = 0x0004000000000000` (both subnormal, `__subdf3`'s worst input),
given 251 CUs, runs out before it returns (`Fdim.Worst.faults`, run in the kernel,
`Builtins/Float/Fdim/Worst.lean`), so `fdim_not_cu250` refutes every bound below 252. (The
longest syntactic path, 268, is not feasible.)
-/

namespace Builtins.Float

open Sbpf Ieee754.Binary64

#guard (Generated.entry "fdim").isSome

/-- `fdimSpec` is not vacuous: a real call entry meets its `pre` and bound (proved). -/
theorem fdimSpec_feasible : fdimSpec.Feasible Generated.program fdimEntry :=
  feasible_of_entryState (cu := 1000) ⟨by decide, by decide, (callEntry_frameOk (entryState_callEntry Generated.program _ _))⟩ (by decide)

/-- The transcription spec of `fdim`: `r0 = fdimImpl r1 r2`. -/
def fdimImplSpec : Spec :=
  { fdimSpec with post := fun s s' => s'.regs 0 = fdimImpl (s.regs 1) (s.regs 2) }

/-- On the path where both operands are negative (`a <s b <s 0`), `__adddf3(a, b ^ SIGN_BIT)`
swaps its operands: `|a| < |b|`. -/
theorem fdim_swaps {a b : BitVec 64} (h1 : b.sle a = false) (h2 : b.slt 0#64 = true) :
    a &&& 0x7fffffffffffffff#64 < (b ^^^ 0x8000000000000000#64) &&& 0x7fffffffffffffff#64 := by
  have := a.isLt
  have := b.isLt
  rw [sle_sval] at h1
  rw [slt_sval] at h2
  simp only [sval, BitVec.toNat_ofNat, Nat.zero_mod, decide_eq_true_eq] at h1 h2
  rw [BitVec.lt_def, toNat_and_abs, toNat_and_abs, BitVec.toNat_xor, Nat.xor_mod_two_pow]
  simp only [BitVec.toNat_ofNat, Nat.reducePow, Nat.reduceMod, Nat.xor_zero]
  by_cases ha : 2 ^ 63 ≤ a.toNat <;> by_cases hb : 2 ^ 63 ≤ b.toNat <;>
    simp only [ha, hb, ite_true, ite_false] at h1 h2 <;> simp at h1 h2 <;> omega

/-- The nested call (slot `21`) summarized by `__adddf3`'s transcription spec with the
swapped operands' bound (`Adddf3.adddf3_impl_swap`). -/
def fdimAnnot : Annot Generated.program where
  calls j := if j = fdimEntry + 21 then
    some ⟨adddf3Entry, Adddf3.adddf3SwapSpec, Adddf3.adddf3_impl_swap⟩ else none

theorem fdim_impl : Satisfies Generated.program fdimEntry fdimImplSpec := by
  vcgen_unfold (a := fdimAnnot) [fdimImplSpec, fdimSpec, fdimAnnot, fdimEntry,
    adddf3Entry, Adddf3.adddf3SwapSpec, Adddf3.adddf3ImplSpec, Adddf3.swaps, Adddf3.absMask, fdimImpl, fdimTest, nanShl]
  all_goals vcgen_split
  all_goals vcgen_destruct
  all_goals vcgen_canon
  all_goals first
    | vcgen_solve
    | (exfalso; apply ‹¬ _ < _›; apply fdim_swaps <;> assumption)

/-- The semantics of `fdim`, the same for every build: `fdimSpec` without its bound
(`Builtins/Correct.lean`). -/
def fdimSem : SemSpec := fdimSpec.sem

/-- `fdim` meets `fdimSpec`. -/
theorem fdim_verified : Verified Generated.program fdimEntry (fdimSem.withBound fdimSpec.cuBound) :=
  show Verified Generated.program fdimEntry fdimSpec from {
  sat := fdim_impl.mono (fun _ h => h)
    (fun s s' _ h => by
      show AgreesNaN (fdim (s.regs 1) (s.regs 2)) (s'.regs 0) ∧ _
      rw [show s'.regs 0 = fdimImpl (s.regs 1) (s.regs 2) from h]
      exact ⟨fdimImpl_agrees _ _, fdimImpl_quiet _ _⟩)
    (fun _ _ _ h => h) (fun _ _ => Nat.le_refl _)
  feasible := fdimSpec_feasible
  cuIndep := fun _ _ => rfl }

/-- Every build of `fdim` must meet `fdimSem`: this one does (within the harness bound). -/
theorem fdim_correct : Correct Generated.program fdimEntry fdimSem :=
  fdim_verified.correct

/-! ## No vacuity -/

/-- `fdim(3.5, 2.0) = 1.5` (`0x400c000000000000`, `0x4000000000000000`, `0x3ff8000000000000`). -/
def fdimWitness : State :=
  argState fdimEntry 251 0x400c000000000000#64 0x4000000000000000#64 0 0

/-- The result plus one. -/
def fdimPostPlusOne (s s' : State) : Prop :=
  s'.regs 0 = fdim (s.regs 1) (s.regs 2) + 1

/-- The post with the result plus one fails on `fdim(3.5, 2.0)` (the result is not a NaN). -/
theorem fdim_not_wrong_post :
    ¬ Correct Generated.program fdimEntry { fdimSem with post := fdimPostPlusOne } :=
  have hp : fdimSpec.pre fdimWitness := ⟨by decide, by decide, (callEntry_frameOk (argState_callEntry Generated.program _ _ _ _ _ _))⟩
  Correct.refute_post (sp := fdimSpec) fdim_verified.sat fdim_verified.cuIndep fdimWitness
    (fun _ => hp) (fun _ => hp) rfl (argState_frames _ _ _ _ _ _) fun _ s' h h' => by
      dsimp only [fdimSpec, fdimPostPlusOne] at h h'
      have e1 : fdimWitness.regs 1 = 0x400c000000000000#64 := rfl
      have e2 : fdimWitness.regs 2 = 0x4000000000000000#64 := rfl
      have hv : fdim 0x400c000000000000#64 0x4000000000000000#64 = 0x3ff8000000000000#64 := by
        decide +kernel
      rw [e1, e2, hv] at h h'
      have h1 := h.1
      rw [h'] at h1
      revert h1; decide

/-- No spec bound below 251 holds: the worst feasible input runs out of 250 CUs, so the
spec's bound is tight. -/
theorem fdim_not_cu250 :
    ¬ Satisfies Generated.program fdimEntry { fdimSpec with cuBound := fun _ => 250 } :=
  Satisfies.refute_fault (Fdim.Worst.witness 250) ⟨by decide, by decide, (callEntry_frameOk (argState_callEntry Generated.program _ _ _ _ _ _))⟩ rfl
    (argState_frames _ _ _ _ _ _) (Nat.le_refl _) Fdim.Worst.faults

end Builtins.Float
