import Builtins.Float.Powidf2.General
import Builtins.Float.Muldf3
import Builtins.Float.Divdf3
import Builtins.Generated.Entries
import Builtins.LinkHarness

/-!
# `__powidf2` in the harness

The link of `__powidf2`'s proofs (`Builtins/Float/Powidf2/General.lean` and the exact cost,
`Powidf2/Exact.lean`, about any program that holds its code and its callees') to the harness
program: its entry (`Generated/Entries.lean`), that the harness holds the code there
(`powidf2_contains`) and its calls reach `__muldf3`'s and `__divdf3`'s entries
(`powidf2_calls_mul`, `powidf2_calls_div`; `muldf3_contains`, `divdf3_contains` in
`Builtins/Float/{Muldf3,Divdf3}.lean`), and each theorem at that entry.
-/

namespace Builtins.Float

open Sbpf Ieee754.Binary64

/-- The entry slot of `__powidf2` in the harness program (`Generated/Entries.lean`). -/
def powidf2Entry : Nat := (Generated.entry "powidf2").getD 0

-- The extraction found the entry (otherwise `powidf2Entry` would be the `getD` default).
#guard (Generated.entry "powidf2").isSome

/-- The harness holds the code of `__powidf2` at its entry. -/
theorem powidf2_contains : Contains Generated.program powidf2Entry Generated.Code.powidf2 :=
  contains_of_chunks _ rfl (by decide) (by decide +kernel)

/-- Its calls at slots 21, 39, 46, 58, 81 and 88 reach `__muldf3`'s entry. -/
theorem powidf2_calls_mul :
    ∀ k ∈ powidf2MulSites, CallsTo Generated.program (powidf2Entry + k) muldf3Entry := by
  simp only [powidf2MulSites, List.mem_cons, List.not_mem_nil, or_false]
  rintro k (rfl | rfl | rfl | rfl | rfl | rfl) <;> exact callsTo_of_view _ _ _ (by decide +kernel)

/-- Its call at slot 75 reaches `__divdf3`'s entry. -/
theorem powidf2_calls_div : CallsTo Generated.program (powidf2Entry + 75) divdf3Entry :=
  callsTo_of_view _ _ _ (by decide +kernel)

/-- `__powidf2` computes `powidf2Impl` and uses exactly `powidf2CostOf a b` CUs. -/
theorem Powidf2.powidf2_cu_exact :
    Satisfies Builtins.Generated.program ((Builtins.Generated.entry "powidf2").getD 0)
      Powidf2.powidf2ExactSpec :=
  Powidf2.powidf2_cu_exact_at _ _ _ _ powidf2_contains muldf3_contains divdf3_contains
    powidf2_calls_mul powidf2_calls_div

/-- `__powidf2` meets `powidf2Spec`. -/
theorem powidf2_verified :
    Verified Generated.program powidf2Entry (powidf2Sem.withBound powidf2Spec.cuBound) :=
  powidf2_verified_at _ _ _ _ powidf2_contains muldf3_contains divdf3_contains
    powidf2_calls_mul powidf2_calls_div

/-- Every build of `__powidf2` must meet `powidf2Sem`: this one does (within the harness
bound). -/
theorem powidf2_correct : Correct Generated.program powidf2Entry powidf2Sem :=
  powidf2_verified.correct

/-- The post with the result plus one fails on `powi(1.5, 0)` (the result is not a NaN). -/
theorem powidf2_not_wrong_post :
    ¬ Correct Generated.program powidf2Entry { powidf2Sem with post := powidf2PostPlusOne } :=
  powidf2_not_wrong_post_at _ _ _ _ powidf2_contains muldf3_contains divdf3_contains
    powidf2_calls_mul powidf2_calls_div

/-- The bound is reached: one CU less fails on `a = 0x1`, `b = 2`, which runs out of 225 CUs
(`Powidf2.Worst.faults`). -/
theorem powidf2_not_cu :
    ¬ Satisfies Generated.program powidf2Entry
      { powidf2Spec with cuBound := fun s => powidf2Spec.cuBound s - 1 } :=
  powidf2_not_cu_at _ _ _ _ powidf2_contains muldf3_contains divdf3_contains
    powidf2_calls_mul powidf2_calls_div

/-- The input `a = 0x1`, `b = 2` as a concrete call entry at the harness entry with `cu` CUs. -/
def Powidf2.Worst.witness (cu : Nat) : State := Powidf2.Worst.witnessAt powidf2Entry cu

/-- With 225 CUs the input runs out before it returns (`Powidf2/Worst.lean`). -/
theorem Powidf2.Worst.faults :
    (runRet Builtins.Generated.program 300 (Powidf2.Worst.witness 225)).isFault = true :=
  Powidf2.Worst.faults_at _ _ _ _ powidf2_contains muldf3_contains divdf3_contains
    powidf2_calls_mul powidf2_calls_div

end Builtins.Float
