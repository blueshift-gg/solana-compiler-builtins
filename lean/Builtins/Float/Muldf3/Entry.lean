import Builtins.Float.Muldf3.Annot

/-! # `__muldf3`, layer 1: the entry and the special-case block

The entry obligation (to the join `e + 26` or the special-case block `e + 77`) and the
obligation of `e + 77` (to the special-case `exit`s, the join, or a `leading_zeros`
at `e + 167`/`e + 224`); see `Builtins/Float/Muldf3/Annot.lean`. Each obligation is two theorems,
`_bs` (both operands zero or subnormal, `bothSub`) and `_nbs` (otherwise), for the split
variants. -/

namespace Builtins.Float.Muldf3

open Sbpf

-- Each obligation elaborates in a few seconds (Lean 4.36); the heartbeat caps leave ample
-- headroom, so that a toolchain or tactic regression fails fast instead of hanging.

set_option maxRecDepth 200000 in
set_option maxHeartbeats 1000000 in
/-- The entry obligation, two subnormal (or zero) operands: both exponent fields are `0` (`expOf_eq_zero_of_abs_lt`), so the entry takes the special-case branch at `e + 21` (20 CUs to `e + 77`). -/
theorem vc_entry_bs : EntryVCIf Builtins.Generated.program e₀ muldf3ImplSpec (ann e₀) bothSub := by
  simp only [EntryVCIf, Sbpf.reduceClosedGetD]
  intro s0 _ _ hQ
  have hEa := expOf_eq_zero_of_abs_lt hQ.1
  have hEb := expOf_eq_zero_of_abs_lt hQ.2
  have hEa' : s0.regs 1 >>> 52 &&& 0x7ff#64 = 0#64 := hEa
  have hEb' : s0.regs 2 >>> 52 &&& 0x7ff#64 = 0#64 := hEb
  mul_exec [ann, I26, I77, var2, muldf3Impl, muldf3Front, expOf, signOf, expSpecial,
    sum_elim_ite, hQ, hEa, hEb, hEa', hEb']
  mul_finish

set_option maxRecDepth 200000 in
set_option maxHeartbeats 1000000 in
/-- The entry obligation, otherwise. -/
theorem vc_entry_nbs : EntryVCIf Builtins.Generated.program e₀ muldf3ImplSpec (ann e₀)
    (fun s0 => ¬ bothSub s0) := by
  simp only [EntryVCIf, Sbpf.reduceClosedGetD]
  intro s0 _ _ hQ
  mul_exec [ann, I26, I77, var2, muldf3Impl, muldf3Front, expOf, signOf, expSpecial,
    sum_elim_ite, hQ]
  mul_finish
set_option maxRecDepth 200000 in
set_option maxHeartbeats 1000000 in
/-- The obligation of the cut point `e + 77`, two subnormal (or zero) operands. -/
theorem vc_77_bs : CutVCIf Builtins.Generated.program e₀ muldf3ImplSpec (ann e₀) (e₀ + 77)
    (fun s0 _ => bothSub s0) := by
  simp only [Sbpf.CutVCIf, Sbpf.reduceClosedGetD]
  intro s0 _ _ s hinv hQ
  mul_inv hinv I77
  have h0 := hinv.1
  have h2 := hinv.2.1
  have h1 := hinv.2.2.1
  have h6 := hinv.2.2.2.1
  have h3 := hinv.2.2.2.2.1
  have h5 := hinv.2.2.2.2.2.1
  have h4 := hinv.2.2.2.2.2.2.1
  have hs := hinv.2.2.2.2.2.2.2
  clear hinv
  have hA : s0.regs 1 &&& 0x7fffffffffffffff#64 < 0x10000000000000#64 := hQ.1
  have hB : s0.regs 2 &&& 0x7fffffffffffffff#64 < 0x10000000000000#64 := hQ.2
  have hEa := expOf_eq_zero_of_abs_lt hA
  have hEb := expOf_eq_zero_of_abs_lt hB
  mul_exec [ann, h0, h2, h1, h6, h3, h5, h4, hs, I26, I167, I224, var2, subA, subB,
    muldf3Impl, muldf3Front, normB, sum_elim_ite, hQ, hEa, hEb]
  all_goals clear h0 h2 h1 h6 h3 h5 h4
  mul_finish

set_option maxRecDepth 200000 in
set_option maxHeartbeats 1000000 in
/-- The obligation of the cut point `e + 77`, otherwise. -/
theorem vc_77_nbs : CutVCIf Builtins.Generated.program e₀ muldf3ImplSpec (ann e₀) (e₀ + 77)
    (fun s0 _ => ¬ bothSub s0) := by
  simp only [Sbpf.CutVCIf, Sbpf.reduceClosedGetD]
  intro s0 _ _ s hinv hQ
  mul_inv hinv I77
  have h0 := hinv.1
  have h2 := hinv.2.1
  have h1 := hinv.2.2.1
  have h6 := hinv.2.2.2.1
  have h3 := hinv.2.2.2.2.1
  have h5 := hinv.2.2.2.2.2.1
  have h4 := hinv.2.2.2.2.2.2.1
  have hs := hinv.2.2.2.2.2.2.2
  clear hinv
  mul_exec [ann, h0, h2, h1, h6, h3, h5, h4, hs, I26, I167, I224, var2, subA, subB,
    muldf3Impl, muldf3Front, normB, sum_elim_ite, hQ]
  all_goals clear h0 h2 h1 h6 h3 h5 h4
  mul_finish
end Builtins.Float.Muldf3
