import Builtins.Mem.Bcmp.General
import Builtins.Example.Program
import Builtins.Witness

/-!
# Why the harness bound is per build, and why the pre keeps inputs off the callee's frame

The copy of `memcmp`'s body at slot 123 of `Builtins.Example.program` (see
`Example/Annot.lean`) meets the harness's semantics (`Example/Memcmp.lean`), but:

* not the harness bound: at `n = 0` it uses 10 CUs, the harness bound is
  `memcmpCost 0 = 8`; given 8 CUs it runs out (`memcmp_cu_false`, `bcmp_cu_false`, by
  `refute_fault`). So each build has its own bound, and the harness's (`X_verified`) is a
  statement about the harness build only.
* not a pre that admits inputs in the callee's own frame: `memcmp(r10 - 16, heap, 1)` on zero
  memory must return 0; the copy first spills `r1` to `[r10 - 16, r10 - 8)`, then compares
  the spilled pointer's low byte (`0xf0`) with 0 and returns 240 (`spillAlias_returns`). A
  pre without `OffScratch` (`memcmpSemNoScratch`, which kept the harness's
  `[r10 - 4, r10)` slot out only) is false for this copy (`memcmp_noScratch_false`), and
  `memcmpSem`'s pre excludes that input (`spillAlias_not_pre`).

The runs are in the kernel (`runDepth_eq_runDepthV`, `decide +kernel`).
-/

namespace Builtins.Example

open Sbpf Builtins.Mem

instance : TextView Builtins.Example.program.text := TextView.ofChunks _ _ _

/-- The run returns, in a state `f` accepts. -/
def _root_.Sbpf.Step.exitAnd (f : State → Bool) : Step → Bool
  | .exit s' => f s'
  | _ => false

/-- A spec whose hypotheses admit a run that returns in a state its post rejects is
false. -/
theorem refute_exit {p : Program} {entry : Nat} {sp : Spec} (s : State)
    (hpre : sp.pre s) (hpc : s.pc = entry) (hfr : s.frames ≠ []) (hcu : sp.cuBound s ≤ s.cu)
    {n : Nat} {f : State → Bool} (hr : (runRet p n s).exitAnd f = true)
    (hbad : ∀ s', f s' = true → ¬ sp.post s s') :
    ¬ Satisfies p entry sp := by
  intro h
  obtain ⟨m, s', hr', hpo, -⟩ := h s hpre hpc hfr hcu
  cases hrs : runRet p n s with
  | exit t =>
    have := runDepth_det hrs trivial hr' trivial
    simp only [Step.exit.injEq] at this
    subst this
    rw [hrs] at hr
    exact hbad _ hr hpo
  | _ => rw [hrs] at hr; simp [Step.exitAnd] at hr

/-- `memcmp(heap, heap + 16, 0)` with `cu` CUs. -/
abbrev zeroLen (cu : Nat) : State := memEntry 123 cu 0x300000000 0x300000010 0 0

theorem zeroLen_faults : (runRet Builtins.Example.program 20 (zeroLen 8)).isFault = true := by
  rw [runRet, runDepth_eq_runDepthV]; decide +kernel

/-- `memcmp(r10 - 16, heap, 1)` on zero memory (`r10 = 0x200002000`). -/
abbrev spillAlias : State := memEntry 123 100 0x200001ff0 0x300000000 1 0

theorem spillAlias_returns :
    (runRet Builtins.Example.program 100 spillAlias).exitAnd
      (fun s' => (s'.regs 0).setWidth 32 == 240#32) = true := by
  rw [runRet, runDepth_eq_runDepthV]; decide +kernel

/-- The harness bound fails on this copy. -/
theorem memcmp_cu_false :
    ¬ Satisfies Builtins.Example.program 123 (memcmpSem.withBound memcmpSpec.cuBound) :=
  Satisfies.refute_fault (zeroLen 8) (by mem_feasible [memcmpSem, Spec.sem, SemSpec.withBound, memcmpSpec, V3]) rfl
    (by simp [memEntry]) (by mem_feasible [Spec.sem, SemSpec.withBound, memcmpSpec, memcmpCost]) zeroLen_faults

/-- The harness bound fails on this copy, as `bcmp`. -/
theorem bcmp_cu_false :
    ¬ Satisfies Builtins.Example.program 123 (bcmpSem.withBound bcmpSpec.cuBound) :=
  Satisfies.refute_fault (zeroLen 8)
    (by mem_feasible [bcmpSem, Spec.sem, SemSpec.withBound, bcmpSpec, memcmpSpec, V3]) rfl
    (by simp [memEntry])
    (by mem_feasible [Spec.sem, SemSpec.withBound, bcmpSpec, memcmpSpec, memcmpCost])
    zeroLen_faults

/-- `memcmpSem` without `OffScratch`: the inputs are readable, `r10` is a frame, and
nothing keeps them off the callee's frame. -/
def memcmpSemNoScratch : SemSpec where
  pre s := V3 s ∧ Readable s (s.regs 1) (s.regs 3).toNat ∧ Readable s (s.regs 2) (s.regs 3).toNat ∧
    StackOk s
  post := memcmpSem.post
  writes := memcmpSem.writes

/-- Without `OffScratch` the post fails on this copy (here at the bound 100, which the input
meets). -/
theorem memcmp_noScratch_false :
    ¬ Satisfies Builtins.Example.program 123 (memcmpSemNoScratch.withBound fun _ => 100) :=
  refute_exit spillAlias (by mem_feasible [memcmpSemNoScratch, memcmpSem, Spec.sem, memcmpSpec,
      SemSpec.withBound, V3]) rfl (by simp [memEntry]) (Nat.le_refl _) spillAlias_returns
    fun s' hf hpo => by
      have h0 : memcmpResult spillAlias.mem (spillAlias.regs 1) (spillAlias.regs 2)
          (spillAlias.regs 3).toNat = 0 :=
        (memcmpResult_eq_zero_iff _ _ _ _).2 fun _ _ => rfl
      simp only [memcmpSemNoScratch, memcmpSem, Spec.sem, memcmpSpec, SemSpec.withBound] at hpo
      rw [h0] at hpo
      simp only [beq_iff_eq] at hf
      rw [hf] at hpo
      exact absurd hpo (by decide)

/-- `memcmpSem`'s pre excludes that input: `r1 = r10 - 16` is in the callee's frame. -/
theorem spillAlias_not_pre : ¬ memcmpSem.pre spillAlias := fun h => by
  have h1 : OffScratch spillAlias (spillAlias.regs 1) (spillAlias.regs 3).toNat := h.2.2.2.2.1
  simp [offScratch_def, memEntry, regsOf_1, regsOf_3, regsOf_10, mmStackStart, stackFrameSize] at h1

end Builtins.Example
