import Sbpf.NoVacuity
import Builtins.Float.Entry

/-!
# No-vacuity helpers for the builtins

The generic checks (`Satisfies.refute`, `refute_post`, `refute_cu`, `refute_fault`,
`runDepthV`) are in `Sbpf.NoVacuity` (sbpf-lean). Here: `argState`, a concrete call
entry with the arguments in `r1..r4`, for the builtins' no-vacuity theorems.
-/

namespace Builtins

open Sbpf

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
