import Builtins.Umodti3
import Builtins.Umodti3.Worst
import Builtins.NoVacuity

/-!
# `__umodti3`: the bound's tightness, by a concrete run

`Umodti3.spec`'s bound (253) is the worst feasible case: the variants of
`Builtins/Umodti3/Annot.lean` charge only the paths an input can take (the longest
syntactic path, 287, combines loop iterations no input does). The input below, given
252 CUs, runs out of them before it returns (`Umodti3.Worst.faults` in
`Builtins/Umodti3/Worst.lean`: the kernel runs the model on it), so `umodti3_not_cu_252`
refutes the bound minus one (`Satisfies.refute_fault`): the bound is tight.

The input is on the 64-bit quotient path with `clz(d_hi) = 33`, two corrections in each
`divlu_norm` digit loop, and a final correction that finds `r_hi = d_hi` and `r_lo ≥ d_lo`
(its costliest exit). It was found by a search biased by that analysis (`n/2 = q1·v1 + R`
with `q1`, `v1` chosen for two corrections per digit). It is the `proved_worst_umod` scenario of
`program-test/src/builtins/udivti3.rs`.

Also: `umodti3_not_wrong_post` refutes the spec with the remainder plus one.
-/

open Sbpf Builtins.Udivmod128

namespace Builtins

open Builtins.Umodti3.Worst

/-- The bound minus one fails: the worst-case input runs out of 252 CUs. -/
theorem umodti3_not_cu_252 :
    ¬ Satisfies Builtins.Generated.program ((Builtins.Generated.entry "umodti3").getD 0)
      { Umodti3.spec with cuBound := fun _ => 252 } :=
  Satisfies.refute_fault (witness 252) ⟨⟨48, rfl⟩, by decide, by decide⟩ rfl
    (argState_frames _ _ _ _ _ _) (Nat.le_refl _) faults

/-- The bound of the earlier, weaker check (kept so that `proved.txt` loses no theorem):
a bound of 246 fails too. -/
theorem umodti3_not_cu_246 :
    ¬ Satisfies Builtins.Generated.program ((Builtins.Generated.entry "umodti3").getD 0)
      { Umodti3.spec with cuBound := fun _ => 246 } := fun h =>
  umodti3_not_cu_252 (h.mono (fun _ h => h) (fun _ _ _ h => h) (fun _ _ _ h => h)
    (fun _ _ => (by decide : 246 ≤ 252)))

/-- The remainder plus one. -/
def umodti3PostPlusOne (s s' : State) : Prop :=
  s'.regs 2 ++ s'.regs 0 = (s.regs 2 ++ s.regs 1) % (s.regs 4 ++ s.regs 3) + 1#128

theorem umodti3_not_wrong_post :
    ¬ Correct Builtins.Generated.program ((Builtins.Generated.entry "umodti3").getD 0)
      { umodti3Sem with post := umodti3PostPlusOne } :=
  have hp : DivPre (witness 253) := ⟨⟨48, rfl⟩, by decide, by decide⟩
  Correct.refute_post (sp := Umodti3.spec) umodti3_verified.sat umodti3_verified.cuIndep (witness 253)
    (fun _ => hp) (fun _ => hp) rfl (argState_frames _ _ _ _ _ _) fun _ s' h h' => by
      simp only [Umodti3.spec, umodti3PostPlusOne] at h h'
      rw [h] at h'
      simp at h'

end Builtins
