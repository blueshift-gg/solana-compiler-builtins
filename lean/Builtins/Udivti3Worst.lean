import Builtins.Udivti3
import Builtins.Udivti3.Worst
import Builtins.NoVacuity

/-!
# `__udivti3`: the bound's tightness, by a concrete run

`Udivti3.spec`'s bound (244) is the worst feasible case: the variants of
`Builtins/Udivti3/Annot.lean` charge only the paths an input can take (the longest
syntactic path, 283, combines loop iterations no input does). The input below, given
243 CUs, runs out of them before it returns (`Udivti3.Worst.faults` in
`Builtins/Udivti3/Worst.lean`: the kernel runs the model on it), so `udivti3_not_cu_243`
refutes the bound minus one (`Satisfies.refute_fault`): the bound is tight.

The input is on the 64-bit quotient path with `clz(d_hi) = 33`, two corrections in each
`divlu_norm` digit loop, and a final correction that finds `r_hi = d_hi` and `r_lo ≥ d_lo`
(its costliest exit). It was found by a search biased by that analysis (`n/2 = q1·v1 + R`
with `q1`, `v1` chosen for two corrections per digit). It is the `proved_worst_udiv` scenario of
`program-test/src/builtins/udivti3.rs`.

Also: `udivti3_not_wrong_post` refutes the spec with the quotient plus one.
-/

open Sbpf Builtins.Udivmod128

namespace Builtins

open Builtins.Udivti3.Worst

/-- The bound minus one fails: the worst-case input runs out of 243 CUs. -/
theorem udivti3_not_cu_243 :
    ¬ Satisfies Builtins.Generated.program ((Builtins.Generated.entry "udivti3").getD 0)
      { Udivti3.spec with cuBound := fun _ => 243 } :=
  Satisfies.refute_fault (witness 243) ⟨⟨48, rfl⟩, by decide, by decide⟩ rfl
    (argState_frames _ _ _ _ _ _) (Nat.le_refl _) faults

/-- The bound of the earlier, weaker check (kept so that `proved.txt` loses no theorem):
a bound of 240 fails too. -/
theorem udivti3_not_cu_240 :
    ¬ Satisfies Builtins.Generated.program ((Builtins.Generated.entry "udivti3").getD 0)
      { Udivti3.spec with cuBound := fun _ => 240 } := fun h =>
  udivti3_not_cu_243 (h.mono (fun _ h => h) (fun _ _ _ h => h) (fun _ _ _ h => h)
    (fun _ _ => (by decide : 240 ≤ 243)))

/-- The quotient plus one. -/
def udivti3PostPlusOne (s s' : State) : Prop :=
  s'.regs 2 ++ s'.regs 0 = (s.regs 2 ++ s.regs 1) / (s.regs 4 ++ s.regs 3) + 1#128

theorem udivti3_not_wrong_post :
    ¬ Correct Builtins.Generated.program ((Builtins.Generated.entry "udivti3").getD 0)
      { udivti3Sem with post := udivti3PostPlusOne } :=
  have hp : DivPre (witness 244) := ⟨⟨48, rfl⟩, by decide, by decide⟩
  Correct.refute_post (sp := Udivti3.spec) udivti3_verified.sat udivti3_verified.cuIndep (witness 244)
    (fun _ => hp) (fun _ => hp) rfl (argState_frames _ _ _ _ _ _) fun _ s' h h' => by
      simp only [Udivti3.spec, udivti3PostPlusOne] at h h'
      rw [h] at h'
      simp at h'

end Builtins
