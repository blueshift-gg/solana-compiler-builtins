import Builtins.Float.Muldf3.Annot

/-! # `__muldf3`, layer 1: the product and the rounding

The obligations of the join `e + 26` (the limb product and the one-bit normalization, to the
join `e + 95` or the overflow `exit`) and of `e + 95` (overflow, the subnormal shift and
rounding, to the `exit`); see `Builtins/Float/Muldf3/Annot.lean`. Each obligation is two
theorems, `_bs` (both operands zero or subnormal, `bothSub`) and `_nbs` (otherwise), for the
split variants. -/

namespace Builtins.Float.Muldf3

open Sbpf

-- Each obligation elaborates in a few seconds (Lean 4.36); the heartbeat caps leave ample
-- headroom, so that a toolchain or tactic regression fails fast instead of hanging.

set_option maxRecDepth 200000 in
set_option maxHeartbeats 1000000 in
/-- The obligation of the cut point `e + 26`, two subnormal operands: the exponent reaching `e + 95` is in `[-2048, -948]`. -/
theorem vc_26_bs : CutVCIf Builtins.Generated.program e₀ muldf3ImplSpec (ann e₀) (e₀ + 26)
    (fun s0 _ => bothSub s0) := by
  simp only [Sbpf.CutVCIf, Sbpf.reduceClosedGetD]
  intro s0 _ _ s hinv hQ
  mul_inv hinv I26
  have hf := hinv.2 hQ
  replace hinv := hinv.1
  have h6 := hf.1
  have h3 := hf.2.1
  replace hf := hf.2.2
  mul_exec [ann, hinv, hQ, h6, h3, var2, I95, muldf3Core, wideMul, muldf3Round]
  all_goals clear hinv

  mul_finish

set_option maxRecDepth 200000 in
set_option maxHeartbeats 1000000 in
/-- The obligation of the cut point `e + 26`, otherwise. -/
theorem vc_26_nbs : CutVCIf Builtins.Generated.program e₀ muldf3ImplSpec (ann e₀) (e₀ + 26)
    (fun s0 _ => ¬ bothSub s0) := by
  simp only [Sbpf.CutVCIf, Sbpf.reduceClosedGetD]
  intro s0 _ _ s hinv hQ
  mul_inv hinv I26
  replace hinv := hinv.1
  mul_exec [ann, hinv, hQ, var2, I95, muldf3Core, wideMul, muldf3Round]
  all_goals clear hinv
  mul_finish
set_option maxRecDepth 200000 in
set_option maxHeartbeats 1000000 in
/-- The obligation of the cut point `e + 95`, two subnormal operands: only the flush to `±0` is reachable (`flush_of`). -/
theorem vc_95_bs : CutVCIf Builtins.Generated.program e₀ muldf3ImplSpec (ann e₀) (e₀ + 95)
    (fun s0 _ => bothSub s0) := by
  simp only [Sbpf.CutVCIf, Sbpf.reduceClosedGetD]
  intro s0 _ _ s hinv hQ
  mul_inv hinv I95
  have hf := hinv.2
  replace hinv := hinv.1
  have hf := flush_of (hf hQ)
  mul_exec [ann, hinv, hQ, hf.1, hf.2, var2, muldf3RoundFinite, muldf3Pack]
  all_goals clear hinv
  mul_finish

set_option maxRecDepth 200000 in
set_option maxHeartbeats 1000000 in
/-- The obligation of the cut point `e + 95`, otherwise. -/
theorem vc_95_nbs : CutVCIf Builtins.Generated.program e₀ muldf3ImplSpec (ann e₀) (e₀ + 95)
    (fun s0 _ => ¬ bothSub s0) := by
  simp only [Sbpf.CutVCIf, Sbpf.reduceClosedGetD]
  intro s0 _ _ s hinv hQ
  mul_inv hinv I95
  replace hinv := hinv.1
  mul_exec [ann, hinv, hQ, var2, muldf3RoundFinite, muldf3Pack]
  all_goals clear hinv
  mul_finish
end Builtins.Float.Muldf3
