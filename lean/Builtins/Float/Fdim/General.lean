import Sbpf.Triple
import Ieee754.Binary64
import Builtins.Float.Entry
import Builtins.Float.Adddf3.Swap
import Builtins.Float.Adddf3.Spec
import Builtins.Float.FdimMath
import Builtins.Witness
import Sbpf.VcgenTac
import Builtins.Float.Fdim.Spec
import Builtins.Float.Fdim.Worst
import Builtins.Correct

/-!
# `fdim`: f64 positive difference (proved, for any program that holds its code and its callee's)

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

1. `fdim_impl_local`: the bytecode computes `fdimImpl r1 r2` (`Builtins/Float/FdimMath.lean`),
   `vcgen_tac` in the local program `fdimQ` (`Fdim/Local.lean`: `fdim`'s code, then
   `__adddf3`'s) with the nested call summarized by `Adddf3.adddf3_impl_swap_at` there
   (`Builtins/Float/Adddf3/Swap.lean`): `__adddf3` returns `adddf3Impl a (b ^ SIGN_BIT)`
   within 236 CUs, or 234 when it swaps its operands. The path to the call where both
   operands are negative (`a <s b <s 0`) costs 2 CUs more than the other one, and there
   `|a| < |b|`, so `__adddf3` swaps (`fdim_swaps`): both paths come to `251`.
2. `fdimImpl_agrees`, `fdimImpl_quiet` (`Builtins/Float/FdimMath.lean`):
   `AgreesNaN (fdim a b) (fdimImpl a b)`, and `fdimImpl a b` is a quiet NaN if `a` or `b`
   is NaN.

`fdim_verified_at` combines them with `Satisfies.mono`.

Every theorem here is about any program `p` that holds `fdim`'s code at a slot `e` and
`__adddf3`'s at a slot `e'`, with the call at `e + 21` reaching `e'` (`CallsTo`): the local
program's run moves there by `Satisfies.reloc` (`fdim_link`). `Builtins/Float/Fdim.lean`
states them for the harness at its entry.

No vacuity (semantic, `Sbpf/NoVacuity.lean`): `fdim_not_wrong_post_at` refutes the post with
the result plus one (on `fdim(3.5, 2.0) = 1.5`). The bound 252 is tight: `a =
0x0008000000000001`, `b = 0x0004000000000000` (both subnormal, `__subdf3`'s worst input),
given 251 CUs, runs out before it returns (`Fdim.Worst.faults_at`, run in the kernel,
`Builtins/Float/Fdim/Worst.lean`), so `fdim_not_cu250_at` refutes every bound below 252. (The
longest syntactic path, 268, is not feasible.)
-/

namespace Builtins.Float

open Sbpf Ieee754.Binary64

/-- `fdimSpec` is not vacuous: a real call entry meets its `pre` and bound (proved). -/
theorem fdimSpec_feasible (p : Program) (e : Nat) : fdimSpec.Feasible p e :=
  feasible_of_entryState (cu := 1000) ⟨by decide_pc, by decide_pc,
    (callEntry_frameOk (entryState_callEntry p _ _))⟩ (by decide_pc)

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
swapped operands' bound (`Adddf3.adddf3_impl_swap_at`), which the local program holds after
`fdim` (slot 23). -/
def fdimAnnot : Annot fdimQ where
  calls j := if j = 21 then
    some ⟨Generated.Code.fdim.len, Adddf3.adddf3SwapSpec,
      Adddf3.adddf3_impl_swap_at _ _ fdimQ_adddf3⟩ else none

/-- `fdim` computes `fdimImpl r1 r2` within 251 CUs (the local program). -/
theorem fdim_impl_local : Satisfies fdimQ 0 fdimImplSpec := by
  vcgen_unfold (a := fdimAnnot) [fdimImplSpec, fdimSpec, fdimAnnot, Generated.Code.fdim,
    Adddf3.adddf3SwapSpec, Adddf3.adddf3ImplSpec, Adddf3.swaps, Adddf3.absMask, fdimImpl, fdimTest, nanShl]
  all_goals vcgen_split
  all_goals vcgen_destruct
  all_goals vcgen_canon
  all_goals first
    | vcgen_solve
    | (exfalso; apply ‹¬ _ < _›; apply fdim_swaps <;> assumption)

/-- `fdim` computes `fdimImpl r1 r2` within 251 CUs, in any program that holds its code at `e`
and `__adddf3`'s at `e'`, the call at `e + 21` reaching `e'`. -/
theorem fdim_impl_at (p : Program) (e e' : Nat) (h : Contains p e Generated.Code.fdim)
    (hc : CallsTo p (e + 21) e') (ha : Contains p e' Generated.Code.adddf3) :
    Satisfies p e fdimImplSpec :=
  Satisfies.reloc (x := (⟨0, Generated.Code.fdim.len⟩, e)) (fdim_link h hc ha)
    (by simp [calleePieces]) (by pc_free) fdim_impl_local

/-- The semantics of `fdim`, the same for every build: `fdimSpec` without its bound
(`Builtins/Correct.lean`). -/
def fdimSem : SemSpec := fdimSpec.sem

/-- `fdim` meets `fdimSpec`. -/
theorem fdim_verified_at (p : Program) (e e' : Nat) (h : Contains p e Generated.Code.fdim)
    (hc : CallsTo p (e + 21) e') (ha : Contains p e' Generated.Code.adddf3) :
    Verified p e (fdimSem.withBound fdimSpec.cuBound) :=
  show Verified p e fdimSpec from {
  sat := (fdim_impl_at p e e' h hc ha).mono (fun _ h => h)
    (fun s s' _ h => by
      show AgreesNaN (fdim (s.regs 1) (s.regs 2)) (s'.regs 0) ∧ _
      rw [show s'.regs 0 = fdimImpl (s.regs 1) (s.regs 2) from h]
      exact ⟨fdimImpl_agrees _ _, fdimImpl_quiet _ _⟩)
    (fun _ _ _ h => h) (fun _ _ => Nat.le_refl _)
  feasible := fdimSpec_feasible p e
  cuIndep := fun _ _ => rfl }

/-- Every build of `fdim` must meet `fdimSem`: this one does (within the harness bound). -/
theorem fdim_correct_at (p : Program) (e e' : Nat) (h : Contains p e Generated.Code.fdim)
    (hc : CallsTo p (e + 21) e') (ha : Contains p e' Generated.Code.adddf3) :
    Correct p e fdimSem :=
  (fdim_verified_at p e e' h hc ha).correct

/-! ## No vacuity -/

/-- `fdim(3.5, 2.0) = 1.5` (`0x400c000000000000`, `0x4000000000000000`, `0x3ff8000000000000`),
at slot `e`. -/
def fdimWitnessAt (e : Nat) : State :=
  argState e 251 0x400c000000000000#64 0x4000000000000000#64 0 0

/-- The result plus one. -/
def fdimPostPlusOne (s s' : State) : Prop :=
  s'.regs 0 = fdim (s.regs 1) (s.regs 2) + 1

/-- The post with the result plus one fails on `fdim(3.5, 2.0)` (the result is not a NaN). -/
theorem fdim_not_wrong_post_at (p : Program) (e e' : Nat) (h : Contains p e Generated.Code.fdim)
    (hc : CallsTo p (e + 21) e') (ha : Contains p e' Generated.Code.adddf3) :
    ¬ Correct p e { fdimSem with post := fdimPostPlusOne } :=
  have hp : fdimSpec.pre (fdimWitnessAt e) := ⟨by decide_pc, by decide_pc,
    (callEntry_frameOk (argState_callEntry p _ _ _ _ _ _))⟩
  Correct.refute_post (sp := fdimSpec) (fdim_verified_at p e e' h hc ha).sat
    (fdim_verified_at p e e' h hc ha).cuIndep (fdimWitnessAt e)
    (fun _ => hp) (fun _ => hp) rfl (argState_frames _ _ _ _ _ _) fun _ s' h h' => by
      dsimp only [fdimSpec, fdimPostPlusOne] at h h'
      have e1 : (fdimWitnessAt e).regs 1 = 0x400c000000000000#64 := rfl
      have e2 : (fdimWitnessAt e).regs 2 = 0x4000000000000000#64 := rfl
      have hv : fdim 0x400c000000000000#64 0x4000000000000000#64 = 0x3ff8000000000000#64 := by
        decide +kernel
      rw [e1, e2, hv] at h h'
      have h1 := h.1
      rw [h'] at h1
      revert h1; decide

/-- No spec bound below 251 holds: the worst feasible input runs out of 250 CUs, so the
spec's bound is tight. -/
theorem fdim_not_cu250_at (p : Program) (e e' : Nat) (h : Contains p e Generated.Code.fdim)
    (hc : CallsTo p (e + 21) e') (ha : Contains p e' Generated.Code.adddf3) :
    ¬ Satisfies p e { fdimSpec with cuBound := fun _ => 250 } :=
  Satisfies.refute_fault (Fdim.Worst.witnessAt e 250) ⟨by decide_pc, by decide_pc,
    (callEntry_frameOk (argState_callEntry p _ _ _ _ _ _))⟩ rfl
    (argState_frames _ _ _ _ _ _) (Nat.le_refl _) (Fdim.Worst.faults_at p e e' h hc ha)

end Builtins.Float
