import Builtins.Float.Divsf3.ExactAnnot

/-! # `__divsf3`, layer 1: the cold path

The obligation of `e + 29` of `Divsf3.ann` (`Builtins/Float/Divsf3/Annot.lean`), assembled
in `Builtins/Float/Divsf3/Layer1.lean`, in a module of its own to keep the peak memory down:
from the fields of the entry (`I29`), the special operands (the exits and `e + 45`) and
`e + 81`. The invariant's register equations rewrite the registers to the entry's fields
before the execution (`divsf_exec_goal`, `Builtins/Float/Divsf3/ExactAnnot.lean`), so that the
paths and their closers are the entry's of a single cut-less obligation. -/

open Sbpf Builtins.Udivmod128
set_option linter.unusedSimpArgs false

namespace Builtins.Float.Divsf3

set_option maxHeartbeats 1000000
set_option Elab.async false

theorem vc_29 : CutVC Builtins.Generated.program e₀ divsf3ImplSpec (ann e₀) (e₀ + 29) := by
  simp only [CutVC, Sbpf.reduceClosedGetD]
  intro s0 _ _ s hinv
  simp only [Sbpf.Annot.invAt, ann, Nat.add_left_cancel_iff, Nat.reduceEqDiff, ite_true,
    ite_false, Option.elim, I29, Sbpf.cutState, Sbpf.reduceFinValLit, reduceIte, ex, sig,
    sgn] at hinv
  have h1 := hinv.1
  have h2 := hinv.2.1
  have h3 := hinv.2.2.1
  have h4 := hinv.2.2.2.1
  have h5 := hinv.2.2.2.2.1
  have hc := hinv.2.2.2.2.2
  clear hinv
  divsf_exec_goal [divsf3ImplSpec, ann, I45, I81, h1, h2, h3, h4, h5]
  all_goals vcgen_split
  all_goals vcgen_destruct
  all_goals vcgen_canon
  all_goals have fa := fields (s0.regs 1)
  all_goals have fb := fields (s0.regs 2)
  -- the variants
  all_goals try (
    simp only [V29, V81]
    repeat' split
    all_goals first
      | omega
      | (exfalso; simp only [SubA, SubB] at *; bv_omega))
  -- the magnitudes
  all_goals try (simp only [ex, sig]; done)
  all_goals try (bv_omega; done)
  -- the results
  all_goals (unfold divsf3Impl cold special tail17 ex sig sgn; simp only)
  all_goals (repeat' split)
  all_goals first
    | (with_reducible rfl)
    | (exfalso; simp_all; done)
    | (exfalso; bv_omega; done)
    | (simp only [← BitVec.shiftLeft_add]; done)

end Builtins.Float.Divsf3
