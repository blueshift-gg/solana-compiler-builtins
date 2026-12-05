import Builtins.Float.Muldf3.Annot

/-! # `__muldf3`, layer 1: the two `leading_zeros`

The obligations of the cut points before and after each inline `leading_zeros` (`e + 167`,
`e + 214` for `a`; `e + 224`, `e + 269` for `b`; `Builtins/Float/Muldf3/Annot.lean`). The
SWAR code is matched against `clz64` here. Each obligation is two theorems, `_bs` (both
operands zero or subnormal, `bothSub`) and `_nbs` (otherwise), for the split variants. -/

namespace Builtins.Float.Muldf3

open Sbpf

-- Each obligation elaborates in a few seconds (Lean 4.36); the heartbeat caps leave ample
-- headroom, so that a toolchain or tactic regression fails fast instead of hanging.

set_option maxRecDepth 200000 in
set_option maxHeartbeats 1000000 in
/-- The obligation of the cut point `e + 167` (`a`'s `leading_zeros`), two subnormal operands. -/
theorem vc_167_bs : CutVCIf Builtins.Generated.program e₀ muldf3ImplSpec (ann e₀) (e₀ + 167)
    (fun s0 _ => bothSub s0) := by
  simp only [Sbpf.CutVCIf, Sbpf.reduceClosedGetD]
  intro s0 _ _ s hinv hQ
  mul_inv hinv I167
  have h8 := hinv.2.1
  have hA := hinv.2.2.1
  have h2 := hinv.2.2.2.1
  have hf := hinv.2.2.2.2 hQ
  replace hinv := hinv.1
  have h6 := hf.1
  have h3 := hf.2
  mul_exec [ann, hinv, h8, hA, h2, h6, h3, hQ, var2, I214, normSig, normShift, clz64, smear64, popcount64]
  all_goals clear hinv h8
  mul_finish

set_option maxRecDepth 200000 in
set_option maxHeartbeats 1000000 in
/-- The obligation of the cut point `e + 167`, otherwise. -/
theorem vc_167_nbs : CutVCIf Builtins.Generated.program e₀ muldf3ImplSpec (ann e₀) (e₀ + 167)
    (fun s0 _ => ¬ bothSub s0) := by
  simp only [Sbpf.CutVCIf, Sbpf.reduceClosedGetD]
  intro s0 _ _ s hinv hQ
  mul_inv hinv I167
  have h8 := hinv.2.1
  have hA := hinv.2.2.1
  have h2 := hinv.2.2.2.1
  replace hinv := hinv.1
  mul_exec [ann, hinv, h8, hA, h2, hQ, var2, I214, normSig, normShift, clz64, smear64, popcount64]
  all_goals clear hinv h8
  mul_finish

set_option maxRecDepth 200000 in
set_option maxHeartbeats 1000000 in
/-- The obligation of the cut point `e + 214`, two subnormal operands. -/
theorem vc_214_bs : CutVCIf Builtins.Generated.program e₀ muldf3ImplSpec (ann e₀) (e₀ + 214)
    (fun s0 _ => bothSub s0) := by
  simp only [Sbpf.CutVCIf, Sbpf.reduceClosedGetD]
  intro s0 _ _ s hinv hQ
  mul_inv hinv I214
  have h8 := hinv.2.1
  have hA := hinv.2.2.1
  have h2 := hinv.2.2.2.1
  have hf := hinv.2.2.2.2 hQ
  replace hinv := hinv.1
  have h6 := hf.1
  have h3 := hf.2.1
  replace hf := hf.2.2
  have hB : s0.regs 2 &&& 0x7fffffffffffffff#64 < 0x10000000000000#64 := hQ.2
  mul_exec [ann, hinv, h8, hA, h2, h6, h3, hB, hQ, var2, I26, I224, normB, normShift]
  all_goals clear hinv h8
  mul_finish

set_option maxRecDepth 200000 in
set_option maxHeartbeats 1000000 in
/-- The obligation of the cut point `e + 214`, otherwise: `a` is subnormal (the invariant), so `b` is not, and the path to `b`'s `leading_zeros` is not taken. -/
theorem vc_214_nbs : CutVCIf Builtins.Generated.program e₀ muldf3ImplSpec (ann e₀) (e₀ + 214)
    (fun s0 _ => ¬ bothSub s0) := by
  simp only [Sbpf.CutVCIf, Sbpf.reduceClosedGetD]
  intro s0 _ _ s hinv hQ
  mul_inv hinv I214
  have h8 := hinv.2.1
  have hA := hinv.2.2.1
  have h2 := hinv.2.2.2.1
  replace hinv := hinv.1
  have hB : ¬ s0.regs 2 &&& 0x7fffffffffffffff#64 < 0x10000000000000#64 := fun h => hQ ⟨hA, h⟩
  mul_exec [ann, hinv, h8, hA, h2, hB, hQ, var2, I26, I224, normB, normShift]
  all_goals clear hinv h8
  mul_finish

set_option maxRecDepth 200000 in
set_option maxHeartbeats 1000000 in
/-- The obligation of the cut point `e + 224` (`b`'s `leading_zeros`), two subnormal operands. -/
theorem vc_224_bs : CutVCIf Builtins.Generated.program e₀ muldf3ImplSpec (ann e₀) (e₀ + 224)
    (fun s0 _ => bothSub s0) := by
  simp only [Sbpf.CutVCIf, Sbpf.reduceClosedGetD]
  intro s0 _ _ s hinv hQ
  mul_inv hinv I224
  have hf := hinv.2 hQ
  replace hinv := hinv.1
  have h6 := hf.1
  have h3 := hf.2.1
  replace hf := hf.2.2
  mul_exec [ann, hinv, h6, h3, hQ, var2, I269, normSig, normShift, clz64, smear64, popcount64]
  all_goals clear hinv
  mul_finish

set_option maxRecDepth 200000 in
set_option maxHeartbeats 1000000 in
/-- The obligation of the cut point `e + 224`, otherwise. -/
theorem vc_224_nbs : CutVCIf Builtins.Generated.program e₀ muldf3ImplSpec (ann e₀) (e₀ + 224)
    (fun s0 _ => ¬ bothSub s0) := by
  simp only [Sbpf.CutVCIf, Sbpf.reduceClosedGetD]
  intro s0 _ _ s hinv hQ
  mul_inv hinv I224
  replace hinv := hinv.1
  mul_exec [ann, hinv, hQ, var2, I269, normSig, normShift, clz64, smear64, popcount64]
  all_goals clear hinv
  mul_finish

set_option maxRecDepth 200000 in
set_option maxHeartbeats 1000000 in
/-- The obligation of the cut point `e + 269`, two subnormal operands. -/
theorem vc_269_bs : CutVCIf Builtins.Generated.program e₀ muldf3ImplSpec (ann e₀) (e₀ + 269)
    (fun s0 _ => bothSub s0) := by
  simp only [Sbpf.CutVCIf, Sbpf.reduceClosedGetD]
  intro s0 _ _ s hinv hQ
  mul_inv hinv I269
  have hf := hinv.2 hQ
  replace hinv := hinv.1
  have h6 := hf.1
  have h3 := hf.2.1
  have h7 := hf.2.2.1
  have h0 := hf.2.2.2
  mul_exec [ann, hinv, h6, h3, hQ, var2, I26, normShift]
  all_goals clear hinv
  mul_finish

set_option maxRecDepth 200000 in
set_option maxHeartbeats 1000000 in
/-- The obligation of the cut point `e + 269`, otherwise. -/
theorem vc_269_nbs : CutVCIf Builtins.Generated.program e₀ muldf3ImplSpec (ann e₀) (e₀ + 269)
    (fun s0 _ => ¬ bothSub s0) := by
  simp only [Sbpf.CutVCIf, Sbpf.reduceClosedGetD]
  intro s0 _ _ s hinv hQ
  mul_inv hinv I269
  replace hinv := hinv.1
  mul_exec [ann, hinv, hQ, var2, I26, normShift]
  all_goals clear hinv
  mul_finish
end Builtins.Float.Muldf3
