import Builtins.Float.Mulsf3.ExactAnnot

/-!
# `__mulsf3`, exact cost: the obligation of `e + 40`

The obligation of `e + 40` of `mulsf3AnnX` (`Builtins/Float/Mulsf3/ExactAnnot.lean`), in a
module of its own to keep the peak memory down (the entry's is in
`Builtins/Float/Mulsf3/ExactEntry.lean`); the others and `mulsf3_cu_exact` are in
`Builtins/Float/Mulsf3/Exact.lean`, which describes the proof.
-/

namespace Builtins.Float.Mulsf3

open Sbpf
set_option linter.unusedSimpArgs false
set_option Elab.async false

set_option maxRecDepth 200000 in
set_option maxHeartbeats 2000000 in
theorem mulsfx_vc_40 : CutVC Generated.program mulsf3Entry mulsf3ExactSpec
    (mulsf3AnnX mulsf3Entry) (mulsf3Entry + 40) := by
  simp only [CutVC, mulsf3Entry, Sbpf.reduceClosedGetD]
  intro s0 hpre _ s hinv
  mulsfx_inv hinv MsI40
  simp only [mulsf3ExactSpec] at hpre
  have hI := hinv.1.1
  have hE := hinv.1.2
  have hcu := mulsf3_cu_of hpre hinv.2
  clear hinv
  mulsf_exec [mulsf3AnnX, MsRem, MsI99, MsCuEq, mulsf3ExactSpec, ← hI, hcu]
  all_goals try simp only [Builtins.Udivmod128.cuv_eq]
  mulsfx_cu [mulsfSpecial, mulsfSubn, mulsfSpecialCost_def]

end Builtins.Float.Mulsf3
