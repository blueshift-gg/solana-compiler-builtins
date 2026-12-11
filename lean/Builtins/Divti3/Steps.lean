import Builtins.Witness
import Builtins.RunSplit

/-!
# Concrete runs through a `call`: the steps before it

`stepsT q k s`, `k` steps of the program `q` read through its text's view, and
`runDepth_prefix`: a run whose first `k` steps continue in its frames continues from
`stepsT q k s`. The costliest-input runs of `__divti3` and `__modti3`
(`Builtins/Divti3/Worst.lean`, `Builtins/Modti3/Worst.lean`) take the steps before their `call`
this way. This module imports no code, so it rebuilds with neither.
-/

open Sbpf

namespace Builtins.Divti3.Worst

section Steps

variable (q : Program) [TextView q.text]

/-- One step, through the text's view. -/
abbrev stepT (s : State) : Step :=
  stepV q (TextView.size q.text) (TextView.byte q.text) s

/-- `k` steps from `s`, through the text's view. -/
def stepsT : Nat → State → State
  | 0, s => s
  | k + 1, s => (stepT q (stepsT k s)).nextD (stepsT k s)

/-- The step continues. -/
def isNextB : Step → Bool
  | .next _ => true
  | _ => false

theorem step_of_isNext {s : State} (h : isNextB (stepT q s) = true) :
    step q s = .next ((stepT q s).nextD s) := by
  rw [step_eq_stepV]
  show stepT q s = _
  cases h' : stepT q s with
  | next t => rfl
  | _ => simp [h', isNextB] at h

/-- The first `k` steps from `s` continue and stay in the run's frames (`d`): the run
continues from `stepsT k s`. -/
theorem runDepth_prefix (s : State) (d : Nat) :
    ∀ k n, (∀ i < k, isNextB (stepT q (stepsT q i s)) = true ∧
        d ≤ (stepsT q (i + 1) s).frames.length) →
      runDepth q d (n + k) s = runDepth q d n (stepsT q k s)
  | 0, n, _ => rfl
  | k + 1, n, h => by
    rw [show n + (k + 1) = (n + 1) + k by omega,
      runDepth_prefix s d k (n + 1) (fun i hi => h i (by omega))]
    have ⟨h1, h2⟩ := h k (by omega)
    exact runDepth_step (s' := stepsT q (k + 1) s) (step_of_isNext q h1) (by omega)

/-- `n` steps from `s` at depth 1, through the text's view. -/
abbrev runT (n : Nat) (s : State) : Step :=
  runDepthV q (TextView.size q.text) (TextView.byte q.text) 1 n s

end Steps

end Builtins.Divti3.Worst
