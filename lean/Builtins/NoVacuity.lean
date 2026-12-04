import Sbpf.Triple
import Builtins.Float.Entry

/-!
# Semantic no-vacuity checks

A `Satisfies` proof only means something if the spec could have failed. The checks in
the builtin files are theorems of the form `¬ Satisfies p entry wrongSpec`, proved from
the semantics (not from a tactic failing): `wrongSpec` is the shipped spec with a
perturbed post (the result plus one, a wrong byte) or a CU bound one below a cost the
bytecode really reaches.

All of them go through `Satisfies.refute`. Given a proof of `Satisfies p entry sp`, a
concrete entry state `s` that meets both specs' hypotheses, and a proof that no return
state meets `sp`'s conclusion and `sp'`'s at once, `sp'` fails: the run from `s` is
deterministic (`runDepth_det`), so both specs would describe the same return state.

For the "bound minus one" checks, `sp` is an exact-cost spec: its post states the CUs
the run uses (`s'.cu + cost s = s.cu`). Those are proved like the shipped specs (by
`vcgen_tac`, which tracks the meter exactly along each path).
-/

namespace Sbpf

/-- Refute `sp'` with a run that `sp` describes: from an entry state `s` that meets
both specs' hypotheses, `sp`'s conclusion about the (unique) return state contradicts
`sp'`'s. -/
theorem Satisfies.refute {p : Program} {entry : Nat} {sp sp' : Spec}
    (h : Satisfies p entry sp) (s : State) (hpre : sp.pre s) (hpre' : sp'.pre s)
    (hpc : s.pc = entry) (hfr : s.frames ≠ []) (hcu : sp.cuBound s ≤ s.cu)
    (hcu' : sp'.cuBound s ≤ s.cu)
    (hc : ∀ s', sp.post s s' → s.cu - s'.cu ≤ sp.cuBound s →
      sp'.post s s' → s.cu - s'.cu ≤ sp'.cuBound s → False) :
    ¬ Satisfies p entry sp' := by
  intro h'
  obtain ⟨n, s1, hr1, hp1, -, hb1⟩ := h s hpre hpc hfr hcu
  obtain ⟨m, s2, hr2, hp2, -, hb2⟩ := h' s hpre' hpc hfr hcu'
  have := runDepth_det hr1 trivial hr2 trivial
  simp only [Step.exit.injEq] at this
  subst this
  exact hc s1 hp1 hb1 hp2 hb2

/-- A wrong post: no return state meets both posts. -/
theorem Satisfies.refute_post {p : Program} {entry : Nat} {sp : Spec}
    {post' : State → State → Prop} (h : Satisfies p entry sp) (s : State) (hpre : sp.pre s)
    (hpc : s.pc = entry) (hfr : s.frames ≠ []) (hcu : sp.cuBound s ≤ s.cu)
    (hc : ∀ s', sp.post s s' → post' s s' → False) :
    ¬ Satisfies p entry { sp with post := post' } :=
  h.refute s hpre hpre hpc hfr hcu hcu fun s' hp _ hp' _ => hc s' hp hp'

/-- A CU bound below the cost: `hex` says the run from `s` uses exactly `c` CUs. -/
theorem Satisfies.refute_cu {p : Program} {entry : Nat} {sp sx : Spec} {c : Nat}
    {bound' : State → Nat} (hex : Satisfies p entry sx) (s : State) (hpre : sp.pre s)
    (hpx : sx.pre s) (hpc : s.pc = entry) (hfr : s.frames ≠ []) (hcu : sx.cuBound s ≤ s.cu)
    (hcu' : bound' s ≤ s.cu) (hpost : ∀ s', sx.post s s' → s'.cu + c = s.cu)
    (hlt : bound' s < c) :
    ¬ Satisfies p entry { sp with cuBound := bound' } :=
  hex.refute s hpx hpre hpc hfr hcu hcu' fun s' hp _ _ hb => by
    have := hpost s' hp
    simp only at hb
    omega

end Sbpf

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
