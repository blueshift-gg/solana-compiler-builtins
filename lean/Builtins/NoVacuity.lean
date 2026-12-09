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
