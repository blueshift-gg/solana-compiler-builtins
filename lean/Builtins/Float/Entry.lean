import Sbpf.Triple

/-!
# A call-entry state for the float specs' feasibility proofs

`entryState pc cu` is a state right after a call from depth 0 into slot `pc`: one
frame, `r10` at its base, the v3 regions with a 48-byte input, `cu` compute units,
every other register and all memory zero. It is a `CallEntry` of any program, so a
spec whose `pre` holds there and whose bound is at most `cu` is `Feasible`.
-/

namespace Builtins.Float

open Sbpf

def entryState (pc cu : Nat) : State :=
  { regs := fun r => if r.val = 10 then mmStackStart + BitVec.ofNat 64 (2 * stackFrameSize) else 0,
    pc, mem := fun _ => 0,
    frames := [{ retPc := 0, savedRegs := fun _ => 0, savedFp := mmStackStart + 4096 }], cu,
    regions := v3Regions 48 }

theorem entryState_callEntry (p : Program) (pc cu : Nat) : CallEntry p (entryState pc cu) :=
  ⟨by simp [entryState], by simp [entryState, maxCallDepth], rfl,
    48, by simp [ValidInputLen], rfl⟩

/-- A spec is feasible at `pc` if `entryState pc cu` meets its `pre` and bound. -/
theorem feasible_of_entryState {p : Program} {pc cu : Nat} {sp : Spec}
    (hpre : sp.pre (entryState pc cu)) (hcu : sp.cuBound (entryState pc cu) ≤ cu) :
    sp.Feasible p pc :=
  ⟨entryState pc cu, entryState_callEntry p pc cu, rfl, hpre, hcu⟩

end Builtins.Float
