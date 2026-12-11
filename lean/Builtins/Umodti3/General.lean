import Builtins.Umodti3.Entry
import Builtins.Umodti3.Q33
import Builtins.Umodti3.D64
import Builtins.Umodti3.Q64
import Builtins.Umodti3.Worst
import Builtins.Correct

/-!
# `__umodti3`: u128 remainder (proved, for any program that holds its code)

`umodti3_verified_at`: the shipped bytecode of `__umodti3` meets `Umodti3.spec`, wherever a
program holds it. The spec, the invariants and the annotation `Umodti3.ann`, and how the proof
goes, are in `Builtins/Umodti3/Annot.lean`. Each of its obligations is a theorem of its own
(`vc_entry`, `vc_k` for the cut point `e + k`) in `Builtins/Umodti3/{Entry,Q33,D64,Q64}.lean`,
about the code alone (`Code.umodti3.prog`, from slot 0), assembled here by `vcgen_sound_split`
(`satisfies_local`): so that no module needs more than about 3 GB to build (one theorem for
all of them took 16 GB). `satisfies_at` moves it to any program that holds the code
(`Satisfies.at_leaf`); `Builtins/Umodti3.lean` states it for the harness at its entry.

## The bound's tightness, by a concrete run

`Umodti3.spec`'s bound (253) is the worst feasible case: the variants of
`Builtins/Umodti3/Annot.lean` charge only the paths an input can take (the longest
syntactic path, 287, combines loop iterations no input does). The input below, given
252 CUs, runs out of them before it returns (`Umodti3.Worst.faults_at` in
`Builtins/Umodti3/Worst.lean`: the kernel runs the model on it), so `umodti3_not_cu_252_at`
refutes the bound minus one (`Satisfies.refute_fault`): the bound is tight.

The input is on the 64-bit quotient path with `clz(d_hi) = 33`, two corrections in each
`divlu_norm` digit loop, and a final correction that finds `r_hi = d_hi` and `r_lo ≥ d_lo`
(its costliest exit). It was found by a search biased by that analysis (`n/2 = q1·v1 + R`
with `q1`, `v1` chosen for two corrections per digit). It is the `proved_worst_umod` scenario of
`program-test/src/builtins/umodti3.rs`.

Also: `umodti3_not_wrong_post_at` refutes the spec with the remainder plus one.
-/

open Sbpf Builtins.Udivmod128

namespace Builtins.Umodti3

/-- `__umodti3` meets `spec` (the code alone, from slot 0). -/
theorem satisfies_local : Satisfies Builtins.Generated.Code.umodti3.prog e₀ spec :=
  vcgen_sound_split (by simp only [Sbpf.CutsAnnotated, ann]; decide) @vc_entry
    ⟨@vc_37, @vc_67, @vc_93, @vc_105, @vc_134, @vc_158, @vc_178, @vc_183, @vc_223, @vc_236,
      @vc_270, @vc_289, @vc_314, @vc_329, @vc_352, @vc_359, @vc_374, @vc_394, @vc_412,
      @vc_438, @vc_446, @vc_460, @vc_476, @vc_488, @vc_528, @vc_550⟩

/-- `__umodti3` meets `spec`, wherever a program holds the code. -/
theorem satisfies_at (p : Program) (e : Nat) (h : Contains p e Builtins.Generated.Code.umodti3) :
    Satisfies p e spec :=
  satisfies_local.at_leaf umodti3_leaf h (by pc_free)

end Builtins.Umodti3

namespace Builtins

/-- The semantics of `__umodti3`, the same for every build: `Umodti3.spec` without its bound
(`Builtins/Correct.lean`). -/
def umodti3Sem : SemSpec := Umodti3.spec.sem

open Builtins.Umodti3 in
/-- `__umodti3` meets its spec, non-vacuously, wherever a program holds the code. -/
theorem umodti3_verified_at (p : Program) (e : Nat)
    (h : Contains p e Builtins.Generated.Code.umodti3) :
    Verified p e (umodti3Sem.withBound Umodti3.spec.cuBound) :=
  ⟨Umodti3.satisfies_at p e h,
   Float.feasible_of_entryState (cu := 253)
     ⟨⟨48, rfl⟩, by decide_pc, by decide_pc⟩ (Nat.le_refl _),
   fun _ _ => rfl⟩

/-- Every build of `__umodti3` must meet `umodti3Sem`: this one does (within the harness
bound), wherever a program holds the code. -/
theorem umodti3_correct_at (p : Program) (e : Nat)
    (h : Contains p e Builtins.Generated.Code.umodti3) : Correct p e umodti3Sem :=
  (umodti3_verified_at p e h).correct

/-- The defined behaviour on a zero divisor: remainder `n`. -/
theorem umodti3_mod_zero (n : BitVec 128) : n % 0#128 = n := BitVec.umod_zero

open Builtins.Umodti3.Worst

/-- The bound minus one fails: the worst-case input runs out of 252 CUs. -/
theorem umodti3_not_cu_252_at (p : Program) (e : Nat)
    (h : Contains p e Builtins.Generated.Code.umodti3) :
    ¬ Satisfies p e { Umodti3.spec with cuBound := fun _ => 252 } :=
  Satisfies.refute_fault (witnessAt e 252) ⟨⟨48, rfl⟩, by decide_pc, by decide_pc⟩ rfl
    (argState_frames _ _ _ _ _ _) (Nat.le_refl _) (faults_at p e h)

/-- The bound of the earlier, weaker check: a bound of 246 fails too. -/
theorem umodti3_not_cu_246_at (p : Program) (e : Nat)
    (h : Contains p e Builtins.Generated.Code.umodti3) :
    ¬ Satisfies p e { Umodti3.spec with cuBound := fun _ => 246 } := fun h' =>
  umodti3_not_cu_252_at p e h (h'.mono (fun _ h => h) (fun _ _ _ h => h) (fun _ _ _ h => h)
    (fun _ _ => (by decide : 246 ≤ 252)))

/-- The remainder plus one. -/
def umodti3PostPlusOne (s s' : State) : Prop :=
  s'.regs 2 ++ s'.regs 0 = (s.regs 2 ++ s.regs 1) % (s.regs 4 ++ s.regs 3) + 1#128

theorem umodti3_not_wrong_post_at (p : Program) (e : Nat)
    (h : Contains p e Builtins.Generated.Code.umodti3) :
    ¬ Correct p e { umodti3Sem with post := umodti3PostPlusOne } :=
  have hp : DivPre (witnessAt e 253) := ⟨⟨48, rfl⟩, by decide_pc, by decide_pc⟩
  Correct.refute_post (sp := Umodti3.spec) (umodti3_verified_at p e h).sat
    (umodti3_verified_at p e h).cuIndep (witnessAt e 253)
    (fun _ => hp) (fun _ => hp) rfl (argState_frames _ _ _ _ _ _) fun _ s' h h' => by
      simp only [Umodti3.spec, umodti3PostPlusOne] at h h'
      rw [h] at h'
      simp at h'

end Builtins
