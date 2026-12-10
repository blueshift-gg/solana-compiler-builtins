import Sbpf.Triple
import Sbpf.NoVacuity

/-!
# Build-independent specs: `SemSpec` and `Correct`

A `Spec` (`Sbpf/Triple.lean`) carries a CU bound, and a builtin's bound is the exact cost of
one compilation, the harness build's (`program-test`). Another program built against this
crate gets its own copy of a libcall, compiled in another context (other inlining, other
register allocation, other spills), whose cost differs. So a `Spec` with the harness bound
says nothing about that copy, even when the copy computes the right result.

The semantics of a libcall is the rest of the spec: what it assumes, what it returns, what
it may write. `SemSpec` is that part, and `Correct p entry sp` says the function at `entry`
of `p` meets it and returns, within *some* CU bound:

```
Correct p entry sp := ∃ cb, Verified p entry (sp.withBound cb)
```

* Termination is part of correctness: a libcall that never returns is wrong. A bound that
  exists, read from the entry state and not from the meter (`Verified.cuIndep`), is how
  `Satisfies` expresses it: from every entry state that meets `pre` and holds at least
  `cb s` CUs, the run returns within `cb s`.
* `Verified` keeps `Feasible`: some call entry meets `pre`, so `Correct` is never vacuous.
* The bound is any function of the entry state. A huge `cb` is allowed: whether a build is
  cheap enough is a separate question, which the harness bound (each builtin's
  `X_verified`, tight by its `*_not_cu*` theorems) and the CU gates answer for the
  canonical build.

Each builtin `X` then has (see CONTRIBUTING.md, "Specs"):

* `xSem : SemSpec`, its semantics (the `pre`, `post` and `writes` of its spec);
* `X_verified : Verified Generated.program e (xSem.withBound bound)`: the harness build
  meets the semantics within the tight bound;
* `X_correct : Correct Generated.program e xSem`, from `X_verified` (`Verified.correct`):
  the statement every build of `X` must meet, whatever it costs.

The no-vacuity checks of the post refute `Correct` (`Correct.refute_post`): no build, at
any bound, meets the post with the result plus one. They need the harness proof only for
the run it describes.

## Uniform preconditions

What a `SemSpec` may assume about its caller must hold at every call, not only at the
harness's. Two clauses cover the state a compiled function relies on:

* `FrameOk`: the v3 region table, and `r10` inside the stack region, at least one frame
  above its start (every call entry meets it, `callEntry_frameOk`). A build that spills a
  register to its frame needs it.
* `OffScratch s a n`: the range `[a, a + n)` misses the stack scratch (`stackScratch`, the
  callee's own frame `[r10 - stackFrameSize, r10)` and the unused frames above it), which a
  callee may overwrite freely (`AbiOk`). A caller's live data is never there: its own frame
  ends where the callee's begins. A build that spills to its frame, or calls a helper whose
  frame lies above, reads its own stores back from there, not the caller's bytes.

This file is independent of the builtins (it uses only `Sbpf`), so it can move to sbpf-lean.
-/

namespace Sbpf

/-- A spec without a CU bound: the semantics of a function. -/
structure SemSpec where
  /-- Precondition on the entry state. -/
  pre : State → Prop
  /-- Postcondition: entry state, return state. -/
  post : State → State → Prop
  /-- Memory footprint, besides the stack scratch (see `Spec.writes`). -/
  writes : State → BitVec 64 → Prop

/-- The spec with bound `b`. -/
def SemSpec.withBound (sp : SemSpec) (b : State → Nat) : Spec :=
  { pre := sp.pre, post := sp.post, writes := sp.writes, cuBound := b }

/-- The semantics of a spec: the spec without its bound. -/
def Spec.sem (sp : Spec) : SemSpec := { pre := sp.pre, post := sp.post, writes := sp.writes }

theorem Spec.sem_withBound (sp : Spec) : sp.sem.withBound sp.cuBound = sp := rfl

/-- The function at slot `entry` of `p` meets `sp` and returns within some CU bound that
does not read the meter, and `sp.pre` admits a call entry (see the module doc). -/
def Correct (p : Program) (entry : Nat) (sp : SemSpec) : Prop :=
  ∃ cb : State → Nat, Verified p entry (sp.withBound cb)

/-- A proof at a bound is a proof of the semantics. -/
theorem Verified.correct {p : Program} {entry : Nat} {sp : SemSpec} {b : State → Nat}
    (h : Verified p entry (sp.withBound b)) : Correct p entry sp :=
  ⟨b, h⟩

/-- The semantics, as a `Satisfies` at the bound `Correct` provides (for callers, with
`Satisfies.call`). -/
theorem Correct.sat {p : Program} {entry : Nat} {sp : SemSpec} (h : Correct p entry sp) :
    ∃ cb : State → Nat, (sp.withBound cb).CuIndep ∧ Satisfies p entry (sp.withBound cb) :=
  let ⟨cb, hv⟩ := h
  ⟨cb, hv.cuIndep, hv.sat⟩

/-- Refute the semantics `sem` with a run that `sp` describes (`sp`'s bound does not read
the meter): from an entry state `s` that meets both preconditions at every meter value `k`,
`sp`'s post of the (unique) return state contradicts `sem`'s. Whatever bound `Correct`
picks, the run from `s` with enough CUs (`k` at least both bounds) returns in a state both
posts describe. -/
theorem Correct.refute {p : Program} {entry : Nat} {sp : Spec} {sem : SemSpec}
    (h : Satisfies p entry sp) (hci : sp.CuIndep) (s : State)
    (hpre : ∀ k, sp.pre { s with cu := k }) (hpre' : ∀ k, sem.pre { s with cu := k })
    (hpc : s.pc = entry) (hfr : s.frames ≠ [])
    (hc : ∀ k s', sp.post { s with cu := k } s' → sem.post { s with cu := k } s' → False) :
    ¬ Correct p entry sem := by
  rintro ⟨cb, hv⟩
  have h1 := hci s (sp.cuBound s + cb s)
  have h2 := hv.cuIndep s (sp.cuBound s + cb s)
  refine h.refute (sp' := sem.withBound cb) { s with cu := sp.cuBound s + cb s }
    (hpre _) (hpre' _) hpc hfr ?_ ?_ (fun s' hp _ hp' _ => hc _ s' hp hp') hv.sat
  · show sp.cuBound _ ≤ sp.cuBound s + cb s
    omega
  · show (sem.withBound cb).cuBound _ ≤ sp.cuBound s + cb s
    rw [h2]
    show cb s ≤ _
    omega

/-- A wrong post: no build, at any bound, returns in a state that meets both posts. `sem`
is usually `sp.sem` (then `hpre'` is `hpre`). -/
theorem Correct.refute_post {p : Program} {entry : Nat} {sp : Spec} {sem : SemSpec}
    {post' : State → State → Prop} (h : Satisfies p entry sp) (hci : sp.CuIndep) (s : State)
    (hpre : ∀ k, sp.pre { s with cu := k }) (hpre' : ∀ k, sem.pre { s with cu := k })
    (hpc : s.pc = entry) (hfr : s.frames ≠ [])
    (hc : ∀ k s', sp.post { s with cu := k } s' → post' { s with cu := k } s' → False) :
    ¬ Correct p entry { sem with post := post' } :=
  Correct.refute h hci s hpre hpre' hpc hfr hc

/-! ## Uniform preconditions -/

/-- The v3 region table (any input length), and `r10` inside the stack region at least one
frame above its start: what a compiled function may assume about its frame. -/
def FrameOk (s : State) : Prop :=
  (∃ n, s.regions = v3Regions n) ∧ mmStackStart.toNat + stackFrameSize ≤ (s.regs 10).toNat ∧
    (s.regs 10).toNat ≤ stackEnd

/-- `FrameOk` excludes no caller: every call entry meets it. -/
theorem callEntry_frameOk {p : Program} {s : State} (h : CallEntry p s) : FrameOk s := by
  obtain ⟨hne, hlt, hr10, n, -, hreg⟩ := h
  have h1 : 0 < s.frames.length := List.length_pos_iff.mpr hne
  have hm : mmStackStart.toNat = 0x200000000 := rfl
  simp only [maxCallDepth] at hlt
  have h10 : (s.regs 10).toNat = 0x200000000 + 4096 * (s.frames.length + 1) := by
    rw [hr10, BitVec.toNat_add, hm, BitVec.toNat_ofNat, stackFrameSize]
    omega
  refine ⟨⟨n, hreg⟩, ?_, ?_⟩ <;> simp only [hm, stackFrameSize, stackEnd, maxCallDepth] <;> omega

/-- `[a, a + n)` misses the stack scratch `[r10 - stackFrameSize, stackEnd)`: the callee's own
frame and the unused frames above it (`offScratch_not_scratch`). -/
def OffScratch (s : State) (a : BitVec 64) (n : Nat) : Prop :=
  n = 0 ∨ a.toNat + n ≤ (s.regs 10).toNat - stackFrameSize ∨ stackEnd ≤ a.toNat

/-- No byte of an `OffScratch` range that does not wrap is stack scratch. -/
theorem offScratch_not_scratch {s : State} {a : BitVec 64} {n k : Nat} (h : OffScratch s a n)
    (hw : a.toNat + n ≤ 2 ^ 64) (hk : k < n) : ¬ stackScratch s (a + BitVec.ofNat 64 k) := by
  have hk' : (a + BitVec.ofNat 64 k).toNat = a.toNat + k := by
    rw [BitVec.toNat_add, BitVec.toNat_ofNat]; omega
  unfold stackScratch
  rw [hk']
  unfold OffScratch at h
  omega

/-- A caller's buffer meets `OffScratch`: a range below the caller's `r10` (its frame and
everything under it) or outside the stack region, at the callee's entry
(`r10 = caller's r10 + stackFrameSize`, `CallEntry`). -/
theorem offScratch_of_caller {s : State} {a : BitVec 64} {n : Nat} {r : Nat}
    (hr : (s.regs 10).toNat = r + stackFrameSize)
    (h : a.toNat + n ≤ r ∨ stackEnd ≤ a.toNat) : OffScratch s a n := by
  unfold OffScratch; omega

end Sbpf
