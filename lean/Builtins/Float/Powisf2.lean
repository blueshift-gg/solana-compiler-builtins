import Builtins.Float.Powisf2.General
import Builtins.Float.Mulsf3
import Builtins.Float.Divsf3
import Builtins.Generated.Entries
import Builtins.LinkHarness

/-!
# `__powisf2` in the harness

The link of `__powisf2`'s proofs (`Builtins/Float/Powisf2/General.lean` and the exact cost
`Powisf2/Exact.lean`, about any program that holds its code, `__mulsf3`'s and `__divsf3`'s) to
the harness program: its entry (`Generated/Entries.lean`), that the harness holds the code
there (`powisf2_contains`) and its calls reach `__mulsf3`'s and `__divsf3`'s entries
(`powisf2_calls_mulsf3`, `powisf2_calls_divsf3`; `mulsf3_contains` and `divsf3_contains` in
`Builtins/Float/{Mulsf3,Divsf3}.lean`), and each theorem at that entry.
-/

namespace Builtins.Float

open Sbpf Ieee754

/-- The entry slot of `__powisf2` in the harness program (`Generated/Entries.lean`). -/
def powisf2Entry : Nat := (Generated.entry "powisf2").getD 0

-- The extraction found the entry (otherwise `powisf2Entry` would be the `getD` default).
#guard (Generated.entry "powisf2").isSome

/-- The harness holds the code of `__powisf2` at its entry. -/
theorem powisf2_contains : Contains Generated.program powisf2Entry Generated.Code.powisf2 :=
  contains_of_chunks _ rfl (by decide) (by decide +kernel)

/-- Its calls at slots 16, 25, 33, 47, 57 and 65 reach `__mulsf3`'s entry. -/
theorem powisf2_calls_mulsf3 :
    ∀ k ∈ powisf2MulSites, CallsTo Generated.program (powisf2Entry + k) mulsf3Entry := by
  simp only [powisf2MulSites, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp,
    forall_eq]
  exact ⟨callsTo_of_view _ _ _ (by decide +kernel), callsTo_of_view _ _ _ (by decide +kernel),
    callsTo_of_view _ _ _ (by decide +kernel), callsTo_of_view _ _ _ (by decide +kernel),
    callsTo_of_view _ _ _ (by decide +kernel), callsTo_of_view _ _ _ (by decide +kernel)⟩

/-- Its call at slot 69 reaches `__divsf3`'s entry. -/
theorem powisf2_calls_divsf3 : CallsTo Generated.program (powisf2Entry + 69) divsf3Entry :=
  callsTo_of_view _ _ _ (by decide +kernel)

/-- `__powisf2` computes `powisf2Impl` and uses exactly `powisf2CostOf a b` CUs. -/
theorem Powisf2.powisf2_cu_exact :
    Satisfies Builtins.Generated.program ((Builtins.Generated.entry "powisf2").getD 0)
      Powisf2.powisf2ExactSpec :=
  Powisf2.powisf2_cu_exact_at _ _ _ _ powisf2_contains mulsf3_contains divsf3_contains
    powisf2_calls_mulsf3 powisf2_calls_divsf3

/-- `__powisf2` meets `powisf2Spec`: `powisf2_cu_exact` gives the result and the cost, the
entry's `cuBound ≤ cu` its `pre`. -/
theorem powisf2_verified :
    Verified Generated.program powisf2Entry (powisf2Sem.withBound powisf2Spec.cuBound) :=
  powisf2_verified_at _ _ _ _ powisf2_contains mulsf3_contains divsf3_contains
    powisf2_calls_mulsf3 powisf2_calls_divsf3

/-- Every build of `__powisf2` must meet `powisf2Sem`: this one does (within the harness
bound). -/
theorem powisf2_correct : Correct Generated.program powisf2Entry powisf2Sem :=
  powisf2_verified.correct

/-- The post with the result plus one fails on `powi(1.5, 0)` (the result is not a NaN). -/
theorem powisf2_not_wrong_post :
    ¬ Correct Generated.program powisf2Entry { powisf2Sem with post := powisf2PostPlusOne } :=
  powisf2_not_wrong_post_at _ _ _ _ powisf2_contains mulsf3_contains divsf3_contains
    powisf2_calls_mulsf3 powisf2_calls_divsf3

/-- The bound at `a = 1.5`, `b = 1`: 24 (the entry and parity test, 14; the return of `a`,
zero-extended, 10). -/
theorem powisf2Cost_one : powisf2Spec.cuBound
    (argState powisf2Entry 0 0x3fc00000#64 1#64 0 0) = 24 :=
  powisf2Cost_oneAt _

/-- With 23 CUs the input `a = 1.5`, `b = 1` runs out before it returns (no call on its
path). -/
theorem powisf2_faults :
    (runRet Generated.program 300 (argState powisf2Entry 23 0x3fc00000#64 1#64 0 0)).isFault =
      true :=
  powisf2_faults_at _ _ _ _ powisf2_contains mulsf3_contains divsf3_contains
    powisf2_calls_mulsf3 powisf2_calls_divsf3

/-- The bound is reached: one CU less fails on `a = 1.5`, `b = 1`. (Every input uses exactly
its bound, `Powisf2.powisf2_cu_exact`.) -/
theorem powisf2_not_cu :
    ¬ Satisfies Generated.program powisf2Entry
      { powisf2Spec with cuBound := fun s => powisf2Spec.cuBound s - 1 } :=
  powisf2_not_cu_at _ _ _ _ powisf2_contains mulsf3_contains divsf3_contains
    powisf2_calls_mulsf3 powisf2_calls_divsf3

end Builtins.Float
