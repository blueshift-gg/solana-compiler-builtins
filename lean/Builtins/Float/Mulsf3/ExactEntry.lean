import Builtins.Float.Mulsf3.ExactAnnot

/-!
# `__mulsf3`, exact cost: the obligation of the entry

The entry obligation of `mulsf3AnnX` (`Builtins/Float/Mulsf3/ExactAnnot.lean`), in a module of
its own to keep the peak memory down (`e + 40`'s is in `Builtins/Float/Mulsf3/Exact40.lean`);
the others and `mulsf3_cu_exact` are in `Builtins/Float/Mulsf3/Exact.lean`, which describes
the proof.
-/

namespace Builtins.Float.Mulsf3

open Sbpf
set_option linter.unusedSimpArgs false
set_option Elab.async false

set_option maxRecDepth 200000 in
set_option maxHeartbeats 2000000 in
theorem mulsfx_vc_entry :
    EntryVC Generated.program mulsf3Entry mulsf3ExactSpec (mulsf3AnnX mulsf3Entry) := by
  simp only [EntryVC, mulsf3Entry, Sbpf.reduceClosedGetD]
  intro s0 hpre _
  simp only [mulsf3ExactSpec] at hpre ⊢
  mulsf_exec [mulsf3AnnX, MsRem, MsI40, MsCuEq]
  all_goals try simp only [Builtins.Udivmod128.cuv_eq]
  all_goals vcgen_split
  all_goals vcgen_destruct
  all_goals vcgen_canon
  all_goals try (simp only [mulsfE1, BitVec.lt_def, BitVec.le_def, ne_eq, BitVec.toNat_eq,
    mulsf_toNat_exp, mulsf_toNat_abs, mulsf_toNat_frac, mulsf_toNat_field, Sbpf.toNat_add',
    BitVec.toNat_shiftLeft, Nat.shiftLeft_eq, BitVec.toNat_ofNat] at *; omega)
  all_goals (try simp only [← BitVec.not_lt] at *)
  all_goals mulsf_eqtrue
  all_goals try (simp [mulsf3Impl, mulsfHot, mulsfFin, mulsfHotHT, mulsfSub, mulsfRnd, Sbpf.and_mask8, *]; done)
  all_goals simp only [mulsf3CostOf_def, mulsfHotFinCost_def, mulsfHotHTCost_def, mulsfStickyCost_def, Sbpf.and_mask8] at hpre ⊢
  all_goals simp only [*, ite_true, ite_false, ite_not, Bool.false_eq_true, not_false_eq_true] at hpre ⊢
  all_goals mulsf_cu_omega

end Builtins.Float.Mulsf3
