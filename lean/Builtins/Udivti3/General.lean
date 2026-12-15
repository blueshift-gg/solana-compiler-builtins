import Builtins.Udivti3.Entry
import Builtins.Udivti3.Q33
import Builtins.Udivti3.D64
import Builtins.Udivti3.Q64
import Builtins.Udivti3.Worst
import Builtins.Correct

/-!
# `__udivti3`: u128 division (proved, for any program that holds its code)

`udivti3_verified_at`: the shipped bytecode of `__udivti3` meets `Udivti3.spec`, wherever a
program holds it. The spec, the invariants and the annotation `Udivti3.ann`, and how the proof
goes, are in `Builtins/Udivti3/Annot.lean`. Each of its obligations is a theorem of its own
(`vc_entry`, `vc_k` for the cut point `e + k`) in `Builtins/Udivti3/{Entry,Q33,D64,Q64}.lean`,
about the code alone (`Code.udivti3.prog`, from slot 0), assembled here by `vcgen_sound_split`
(`satisfies_local`): so that no module needs more than about 3 GB to build (one theorem for
all of them took 16 GB). `satisfies_at` moves it to any program that holds the code
(`Satisfies.at_leaf`); `Builtins/Udivti3.lean` states it for the harness at its entry.

## The bound's tightness, by a concrete run

`Udivti3.spec`'s bound (244) is the worst feasible case: the variants of
`Builtins/Udivti3/Annot.lean` charge only the paths an input can take (the longest
syntactic path, 283, combines loop iterations no input does). The input below, given
243 CUs, runs out of them before it returns (`Udivti3.Worst.faults_at` in
`Builtins/Udivti3/Worst.lean`: the kernel runs the model on it), so `udivti3_not_cu_243_at`
refutes the bound minus one (`Satisfies.refute_fault`): the bound is tight.

The input is on the 64-bit quotient path with `clz(d_hi) = 33`, two corrections in each
`divlu_norm` digit loop, and a final correction that finds `r_hi = d_hi` and `r_lo ≥ d_lo`
(its costliest exit). It was found by a search biased by that analysis (`n/2 = q1·v1 + R`
with `q1`, `v1` chosen for two corrections per digit). It is the `proved_worst_udiv` scenario of
`program-test/src/builtins/udivti3.rs`.

Also: `udivti3_not_wrong_post_at` refutes the spec with the quotient plus one.
-/

open Sbpf Builtins.Udivmod128

namespace Builtins.Udivti3

/-- `__udivti3` meets `spec` (the code alone, from slot 0). -/
theorem satisfies_local : Satisfies Builtins.Generated.Code.udivti3.prog e₀ spec :=
  vcgen_sound_split (by simp only [Sbpf.CutsAnnotated, ann]; decide) @vc_entry
    ⟨@vc_35, @vc_65, @vc_89, @vc_101, @vc_130, @vc_154, @vc_173, @vc_178, @vc_220, @vc_231,
      @vc_283, @vc_302, @vc_332, @vc_346, @vc_367, @vc_374, @vc_389, @vc_406, @vc_424,
      @vc_450, @vc_458, @vc_473, @vc_486, @vc_499, @vc_544, @vc_555⟩

/-- `__udivti3` meets `spec`, wherever a program holds the code. -/
theorem satisfies_at (p : Program) (e : Nat) (h : Contains p e Builtins.Generated.Code.udivti3) :
    Satisfies p e spec :=
  satisfies_local.at_leaf udivti3_leaf h (by pc_free)

end Builtins.Udivti3

namespace Builtins

/-- The semantics of `__udivti3`, the same for every build: `Udivti3.spec` without its bound
(`Builtins/Correct.lean`). -/
def udivti3Sem : SemSpec := Udivti3.spec.sem

open Builtins.Udivti3 in
/-- `__udivti3` meets its spec, non-vacuously, wherever a program holds the code. -/
theorem udivti3_verified_at (p : Program) (e : Nat)
    (h : Contains p e Builtins.Generated.Code.udivti3) :
    Verified p e (udivti3Sem.withBound Udivti3.spec.cuBound) :=
  ⟨Udivti3.satisfies_at p e h,
   Float.feasible_of_entryState (cu := 244)
     ⟨⟨48, rfl⟩, by decide_pc, by decide_pc⟩ (Nat.le_refl _),
   fun _ _ => rfl⟩

/-- Every build of `__udivti3` must meet `udivti3Sem`: this one does (within the harness
bound), wherever a program holds the code. -/
theorem udivti3_correct_at (p : Program) (e : Nat)
    (h : Contains p e Builtins.Generated.Code.udivti3) : Correct p e udivti3Sem :=
  (udivti3_verified_at p e h).correct

/-- The defined behaviour on a zero divisor: quotient 0. -/
theorem udivti3_div_zero (n : BitVec 128) : n / 0#128 = 0#128 := BitVec.udiv_zero

open Builtins.Udivti3.Worst

/-- The bound minus one fails: the worst-case input runs out of 243 CUs. -/
theorem udivti3_not_cu_243_at (p : Program) (e : Nat)
    (h : Contains p e Builtins.Generated.Code.udivti3) :
    ¬ Satisfies p e { Udivti3.spec with cuBound := fun _ => 243 } :=
  Satisfies.refute_fault (witnessAt e 243) ⟨⟨48, rfl⟩, by decide_pc, by decide_pc⟩ rfl
    (argState_frames _ _ _ _ _ _) (Nat.le_refl _) (faults_at p e h)

/-- The bound of the earlier, weaker check: a bound of 240 fails too. -/
theorem udivti3_not_cu_240_at (p : Program) (e : Nat)
    (h : Contains p e Builtins.Generated.Code.udivti3) :
    ¬ Satisfies p e { Udivti3.spec with cuBound := fun _ => 240 } := fun h' =>
  udivti3_not_cu_243_at p e h (h'.mono (fun _ h => h) (fun _ _ _ h => h) (fun _ _ _ h => h)
    (fun _ _ => (by decide : 240 ≤ 243)))

/-- The quotient plus one. -/
def udivti3PostPlusOne (s s' : State) : Prop :=
  s'.regs 2 ++ s'.regs 0 = (s.regs 2 ++ s.regs 1) / (s.regs 4 ++ s.regs 3) + 1#128

theorem udivti3_not_wrong_post_at (p : Program) (e : Nat)
    (h : Contains p e Builtins.Generated.Code.udivti3) :
    ¬ Correct p e { udivti3Sem with post := udivti3PostPlusOne } :=
  have hp : DivPre (witnessAt e 244) := ⟨⟨48, rfl⟩, by decide_pc, by decide_pc⟩
  Correct.refute_post (sp := Udivti3.spec) (udivti3_verified_at p e h).sat
    (udivti3_verified_at p e h).cuIndep (witnessAt e 244)
    (fun _ => hp) (fun _ => hp) rfl (argState_frames _ _ _ _ _ _) fun _ s' h h' => by
      simp only [Udivti3.spec, udivti3PostPlusOne] at h h'
      rw [h] at h'
      simp at h'

end Builtins
