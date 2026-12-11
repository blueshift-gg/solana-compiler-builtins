import Builtins.Float.Mulsf3.General
import Builtins.Float.Mulsf3.Exact
import Builtins.Generated.Entries
import Builtins.LinkHarness

/-!
# `__mulsf3` in the harness

The link of `__mulsf3`'s proofs (`Builtins/Float/Mulsf3/General.lean`, the layer 1
`Mulsf3/Layer1.lean` and the exact cost `Mulsf3/Exact.lean`, about any program that holds its
code) to the harness program: its entry (`Generated/Entries.lean`), that the harness holds the
code there (`mulsf3_contains`, decided on the bytes), and each theorem at that entry.
-/

namespace Builtins.Float

open Sbpf Ieee754

/-- The entry slot of `__mulsf3` in the harness program (`Generated/Entries.lean`). -/
def mulsf3Entry : Nat := (Generated.entry "mulsf3").getD 0

-- The extraction found the entry (otherwise `mulsf3Entry` would be the `getD` default).
#guard (Generated.entry "mulsf3").isSome

/-- The harness holds the code of `__mulsf3` at its entry. -/
theorem mulsf3_contains : Contains Generated.program mulsf3Entry Generated.Code.mulsf3 :=
  contains_of_chunks _ rfl (by decide) (by decide +kernel)

/-- `__mulsf3` computes `mulsf3Impl` of its operands, within 89 CUs. -/
theorem mulsf3_impl : Satisfies Generated.program mulsf3Entry mulsf3ImplSpec :=
  mulsf3_impl_at _ _ mulsf3_contains

/-- The bytecode of `__mulsf3` computes `mulsf3Impl (r1) (r2)` in `r0` and uses exactly
`mulsf3CostOf (r1) (r2)` CUs. -/
theorem Mulsf3.mulsf3_cu_exact : Satisfies Generated.program mulsf3Entry Mulsf3.mulsf3ExactSpec :=
  Mulsf3.mulsf3_cu_exact_at _ _ mulsf3_contains

/-- `__mulsf3` meets `mulsf3Spec`: layer 1 (`mulsf3_impl`) and layer 2 (`mulsf3Impl_agrees`). -/
theorem mulsf3_verified :
    Verified Generated.program mulsf3Entry (mulsf3Sem.withBound mulsf3Spec.cuBound) :=
  mulsf3_verified_at _ _ mulsf3_contains

/-- Every build of `__mulsf3` must meet `mulsf3Sem`: this one does (within the harness bound). -/
theorem mulsf3_correct : Correct Generated.program mulsf3Entry mulsf3Sem :=
  mulsf3_verified.correct

theorem mulsf3_not_wrong_post :
    ¬ Correct Generated.program mulsf3Entry { mulsf3Sem with post := mulsf3PostPlusOne } :=
  mulsf3_not_wrong_post_at _ _ mulsf3_contains

/-- With 88 CUs the worst input `1.5 · 2^-149` runs out before it returns. -/
theorem mulsf3_faults :
    (runRet Generated.program 300 (argState mulsf3Entry 88 0x3fc00000#64 0x1#64 0 0)).isFault =
      true :=
  mulsf3_faults_at _ _ mulsf3_contains

/-- No spec bound below 89 holds: the worst feasible input runs out of 88 CUs, so the
spec's bound is exact. -/
theorem mulsf3_not_cu88 :
    ¬ Satisfies Generated.program mulsf3Entry { mulsf3Spec with cuBound := fun _ => 88 } :=
  mulsf3_not_cu88_at _ _ mulsf3_contains

end Builtins.Float
