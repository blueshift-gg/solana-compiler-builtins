import Builtins.Float.Divdf3.Annot

/-! # `__divdf3`, layer 1: the special cases and the normalization

Obligations of `Divdf3.ann` (`Builtins/Float/Divdf3/Annot.lean`), one theorem each,
assembled in `Builtins/Float/Divdf3/Layer1.lean`: the entry (the NaN / infinity / zero
returns, and `e + 50`), the normalization of `a` (`e + 50`, `e + 105`) and of `b`
(`e + 113`, `e + 160`). The variant inequalities are split on `SubA`, `SubB` and closed by
`v_close` (`Builtins/Float/Divdf3/Annot.lean`). -/

open Sbpf Builtins.Udivmod128
set_option linter.unusedSimpArgs false

namespace Builtins.Float.Divdf3

-- Each obligation needs at most 250k heartbeats (Lean 4.36); the cap leaves 4x headroom,
-- so that a toolchain or tactic regression fails fast instead of hanging. One proof at a
-- time (no parallel elaboration), to bound the memory.
set_option maxHeartbeats 1000000
set_option Elab.async false

-- entry: the early returns, or `e + 50`
theorem vc_entry : EntryVC Builtins.Generated.Code.divdf3.prog e₀ divdf3ImplSpec (ann e₀) := by
  dv_run_entry [divdf3ImplSpec, ann, I50, Keep]
  all_goals try v_close
  all_goals simp_all [divdf3Impl, specialCase, sign, infRep, signBit, absMask, quietBit, qnanRep,
    ← BitVec.not_le]
  all_goals v_close

-- cut point e + 50: `a`'s exponent field, then `e + 113` (normal) or `e + 105` (subnormal)
theorem vc_50 : CutVC Builtins.Generated.Code.divdf3.prog e₀ divdf3ImplSpec (ann e₀) (e₀ + 50) := by
  dv_run [divdf3ImplSpec, ann, I50, I105, I113, Keep]
  all_goals try v_close
  norm_close (s0.regs 1)

-- cut point e + 105: `a` subnormal, after its `clz64`
theorem vc_105 : CutVC Builtins.Generated.Code.divdf3.prog e₀ divdf3ImplSpec (ann e₀) (e₀ + 105) := by
  dv_run [divdf3ImplSpec, ann, I105, I113, Keep]
  all_goals try v_close
  sub_close (s0.regs 1)

-- cut point e + 113: `b`'s exponent field, then `e + 168` (normal) or `e + 160` (subnormal)
theorem vc_113 : CutVC Builtins.Generated.Code.divdf3.prog e₀ divdf3ImplSpec (ann e₀) (e₀ + 113) := by
  vc_goal [divdf3ImplSpec, ann]
  vcgen_exec [divdf3ImplSpec, ann, I113, I160, I168, Keep]
  all_goals vsplit
  all_goals vcgen_destruct
  all_goals vcgen_canon
  all_goals try dsolve
  -- the variant first: `regs_subst_rev` would rewrite away the path's `r5 = 0`
  all_goals try v_close
  all_goals regs_subst_rev
  all_goals try dsolve
  norm_close (s0.regs 2)

-- cut point e + 160: `b` subnormal, after its `clz64`
theorem vc_160 : CutVC Builtins.Generated.Code.divdf3.prog e₀ divdf3ImplSpec (ann e₀) (e₀ + 160) := by
  dv_run [divdf3ImplSpec, ann, I160, I168, Keep]
  all_goals try v_close
  sub_close (s0.regs 2)

end Builtins.Float.Divdf3
