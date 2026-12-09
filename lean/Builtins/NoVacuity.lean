import Sbpf.NoVacuity
import Builtins.Float.Entry
import Builtins.Generated.Program

/-!
# No-vacuity helpers for the builtins

The generic checks (`Satisfies.refute`, `refute_post`, `refute_cu`, `refute_fault`,
`runDepthV`) are in `Sbpf.NoVacuity` (sbpf-lean). Here: `argState`, a concrete call
entry with the arguments in `r1..r4`, for the builtins' no-vacuity theorems, and the
`TextView` of the bytecode, with which `runDepth_eq_runDepthV` lets `decide +kernel` run
the model on such an entry (the CU-tightness refutations, `Satisfies.refute_fault`).
-/

namespace Builtins

open Sbpf

/-- The text read a few bytes at a time (`runDepth_eq_runDepthV`). -/
instance : TextView Builtins.Generated.program.text := TextView.ofChunks _ _ _

/-- One step of `runDepth` that stays inside the run's frames: the run continues from
`s'`. Splits a kernel run at an internal `call`, which `step_call` takes (its
`inProgram` reads the size of the whole text, which the kernel cannot evaluate cheaply). -/
theorem runDepth_step {p : Program} {d n : Nat} {s s' : State} (h : step p s = .next s')
    (hd : ¬ s'.frames.length < d) : runDepth p d (n + 1) s = runDepth p d n s' := by
  simp only [runDepth, h, hd, if_false]

/-- `inProgram` from the text's size, given as a lemma (`size_ofChunks`): the kernel cannot
evaluate the size of the generated text. -/
theorem inProgram_of_le {p : Program} {t n : Nat} (h : p.text.size = n) (hl : (t + 1) * 8 ≤ n) :
    inProgram p t = true := by
  simp [inProgram, h, hl]

/-- The state of a step that continues (`s` otherwise). -/
def _root_.Sbpf.Step.nextD (s : State) : Step → State
  | .next t => t
  | _ => s

/-- `Float.entryState pc cu` (one frame, `r10` at its base, the v3 regions, memory zero)
with the arguments `r1..r4`: a concrete call entry for the no-vacuity checks. -/
def argState (pc cu : Nat) (r1 r2 r3 r4 : BitVec 64) : State :=
  { Float.entryState pc cu with
    regs := fun r =>
      if r.val = 1 then r1 else if r.val = 2 then r2 else if r.val = 3 then r3
      else if r.val = 4 then r4 else (Float.entryState pc cu).regs r }

theorem argState_frames (pc cu : Nat) (r1 r2 r3 r4 : BitVec 64) :
    (argState pc cu r1 r2 r3 r4).frames ≠ [] := by
  simp [argState, Float.entryState]

theorem argState_callEntry (p : Program) (pc cu : Nat) (r1 r2 r3 r4 : BitVec 64) :
    CallEntry p (argState pc cu r1 r2 r3 r4) :=
  ⟨by simp [argState, Float.entryState], by simp [argState, Float.entryState, maxCallDepth], rfl,
    48, by simp [ValidInputLen], rfl⟩

end Builtins
