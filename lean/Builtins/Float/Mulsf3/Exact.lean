import Builtins.Float.Mulsf3.ExactEntry
import Builtins.Float.Mulsf3.Exact40

/-!
# `__mulsf3`: the exact cost of every input (proved)

`mulsf3_cu_exact_local` (anywhere a program holds the code: `mulsf3_cu_exact_at`): the
bytecode of `__mulsf3` returns `mulsf3Impl a b` in `r0`, writes no
memory, and uses exactly `mulsf3CostOf a b` CUs (`Builtins/Float/Mulsf3/Cost.lean`), from an
entry with at least that many. The annotation (`Builtins/Float/Mulsf3/ExactAnnot.lean`) has
`mulsf3_impl`'s cut points, each invariant with the CU clause
`s.cu = s0.cu - cost + rest` (`rest` the cost of the invariant's stage on the live
registers), and the variant `MsRem`, the CUs left minus `s0.cu - cost`.

Each obligation executes its paths with `mulsf_exec`, the CU clause among its lemmas, and
closes the result goals as `mulsf3_impl` does (`Builtins/Float/Mulsf3/{Entry,Norm}.lean`),
with the CU facts cleared first (`mulsf_clear_cu`: the kernel would unfold the cost
functions in a proof that mentions them), and the CU goals by unfolding the stage's cost
(its `_def` lemma) along the path's tests and `mulsf_cu_omega`. The entry unfolds
`mulsf3CostOf` in its `pre` and goals alike.
-/

namespace Builtins.Float.Mulsf3

open Sbpf
set_option linter.unusedSimpArgs false
set_option Elab.async false

set_option maxRecDepth 200000 in
set_option maxHeartbeats 2000000 in
theorem mulsfx_vc_99 : CutVC Generated.Code.mulsf3.prog 0 mulsf3ExactSpec
    (mulsf3AnnX 0) (0 + 99) := by
  simp only [CutVC]
  intro s0 hpre _ s hinv
  mulsfx_inv hinv MsI99
  simp only [mulsf3ExactSpec] at hpre
  have hI := hinv.1.1
  have hm := hinv.1.2
  have hcu := mulsf3_cu_of hpre hinv.2
  clear hinv
  mulsf_exec [mulsf3AnnX, MsRem, MsI117, MsCuEq, mulsf3ExactSpec, ← hI, hcu]
  all_goals try simp only [Builtins.Udivmod128.cuv_eq]
  mulsfx_cu [mulsfFrom99, mulsfNorm, mulsfStep, mulsfFrom99Cost_def, mulsfNormCost_def,
    mulsfNorm8Cost_def, mulsfNorm4Cost_def, mulsfNorm2Cost_def, mulsfNorm1Cost_def]

set_option maxRecDepth 200000 in
set_option maxHeartbeats 2000000 in
theorem mulsfx_vc_117 : CutVC Generated.Code.mulsf3.prog 0 mulsf3ExactSpec
    (mulsf3AnnX 0) (0 + 117) := by
  simp only [CutVC]
  intro s0 hpre _ s hinv
  mulsfx_inv hinv MsI117
  simp only [mulsf3ExactSpec] at hpre
  have hI := hinv.1
  have hcu := mulsf3_cu_of hpre hinv.2
  clear hinv
  mulsf_exec [mulsf3AnnX, MsRem, MsCuEq, mulsf3ExactSpec, ← hI, hcu]
  all_goals try simp only [Builtins.Udivmod128.cuv_eq]
  mulsfx_cu [mulsfFrom117, mulsfFin, mulsfSubHT, mulsfSub, mulsfRnd, mulsfFrom117Cost_def,
    mulsfSubHTCost_def, mulsfStickyCost_def]

/-- The slot after the last `goto`: its invariant is `False`. -/
theorem mulsfx_vc_161 : CutVC Generated.Code.mulsf3.prog 0 mulsf3ExactSpec
    (mulsf3AnnX 0) (0 + 161) := by
  simp only [CutVC]
  intro s0 _ _ s hinv
  mulsfx_inv hinv MsI117

set_option maxRecDepth 100000 in
/-- The bytecode of `__mulsf3` computes `mulsf3Impl (r1) (r2)` in `r0` and uses exactly
`mulsf3CostOf (r1) (r2)` CUs (its code alone, from slot 0). -/
theorem mulsf3_cu_exact_local : Satisfies Generated.Code.mulsf3.prog 0 mulsf3ExactSpec :=
  vcgen_sound_split
    (by simp only [Sbpf.CutsAnnotated, mulsf3AnnX]; decide)
    @mulsfx_vc_entry ⟨@mulsfx_vc_40, @mulsfx_vc_99, @mulsfx_vc_117, @mulsfx_vc_161⟩

/-- `mulsf3_cu_exact_local`, wherever a program holds the code. -/
theorem mulsf3_cu_exact_at (p : Program) (e : Nat) (h : Contains p e Generated.Code.mulsf3) :
    Satisfies p e mulsf3ExactSpec :=
  mulsf3_cu_exact_local.at_leaf mulsf3_leaf h (by pc_free)

end Builtins.Float.Mulsf3

namespace Builtins.Float.Mulsf3

/-- The cost function on `__mulsf3`'s worst input, `1.5 · 2^-149` (89 CUs, `mulsf3_not_cu88`),
and on `1.5 · 2` (a normal product, 39 CUs). -/
example : mulsf3CostOf 0x3fc00000#64 0x1#64 = 89 := by decide +kernel
example : mulsf3CostOf 0x3fc00000#64 0x40000000#64 = 39 := by decide +kernel

end Builtins.Float.Mulsf3
