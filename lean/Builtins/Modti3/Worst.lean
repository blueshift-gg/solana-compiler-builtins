import Builtins.Divti3.Steps
import Builtins.Modti3.Local

/-!
# `__modti3`: the costliest input, run concretely

`a = i128::MIN` (`-2^127`: negative with a zero low half, the costliest negation),
`b = -0x40242031_ec2ca713651d06ec`, negative with a nonzero low half, and a negative
remainder with a nonzero low half. `__umodti3` takes its 64-bit quotient path on the
magnitudes with `clz(d_hi) = 33` (which needs `n_hi ≥ 2^63`, so of the magnitudes only
`2^127`), one correction in its first digit loop, two in the second, and the costliest
final correction: 250 CUs (`Umodti3.T37` there). The wrapper's path costs 21. The run costs
271 CUs, the spec's bound.

`faults_local` shows that, given 270 CUs, it runs out before it returns, so
`modti3_not_cu270_at` (in `Builtins/Modti3/General.lean`) refutes every bound below 271
(`Satisfies.refute_fault`). The run is on the local program `modti3Q`
(`Builtins/Modti3/Local.lean`), split at the `call`, and 120 steps into the callee, as for
`__divti3` (`Builtins/Divti3/Worst.lean`; `runDepth_prefix` from `Builtins/Divti3/Steps.lean`); `faults_at` moves it
to any program that holds the two codes (`runRet_reloc`).
-/

open Sbpf Builtins.Divti3.Worst

namespace Builtins.Modti3.Worst

/-- The input as a concrete call entry at slot `e` with `cu` CUs. -/
def witnessAt (e cu : Nat) : State :=
  argState e cu
    0x0000000000000000#64 0x8000000000000000#64 0x13d358ec9ae2f914#64 0xffffffffbfdbdfce#64

/-- The steps before the `call` (`a < 0` with a zero low half, `b < 0` with a nonzero one). -/
abbrev pre : Nat := 13

/-- At the `call`. -/
def sc : State := stepsT modti3Q pre (witnessAt 0 270)

/-- The `call` at `sc`. -/
def callInsn : Insn × Nat :=
  (decodeV (TextView.size modti3Q.text) (TextView.byte modti3Q.text) sc.pc).getD default

section Call

set_option maxRecDepth 100000

theorem prefix_ok : ∀ i < pre, isNextB (stepT modti3Q (stepsT modti3Q i (witnessAt 0 270))) = true ∧
    1 ≤ (stepsT modti3Q (i + 1) (witnessAt 0 270)).frames.length := by
  decide +kernel

theorem call_dec : decode modti3Q.text sc.pc = some (callInsn.1, callInsn.2) := by
  rw [TextView.decode_eq]; rfl

theorem call_le : (((sc.pc : Int) + 1 + callInsn.1.imm.toInt).toNat + 1) * 8 ≤
    8 * Code.localLen Builtins.Generated.Code.modti3 [Builtins.Generated.Code.umodti3] := by
  decide +kernel

theorem call_in : inProgram modti3Q ((sc.pc : Int) + 1 + callInsn.1.imm.toInt).toNat = true :=
  inProgram_of_le (size_ofChunks _ _ _) call_le

theorem call_cu : sc.cu ≠ 0 := by decide +kernel
theorem call_opc : callInsn.1.opc = 0x85 := by decide +kernel
theorem call_src : callInsn.1.src = 1 := by decide +kernel
theorem call_t : (0 : Int) ≤ (sc.pc : Int) + 1 + callInsn.1.imm.toInt := by decide +kernel
theorem call_depth : sc.frames.length + 1 ≠ maxCallDepth := by decide +kernel

theorem step_call' : step modti3Q sc =
    .next (enterState sc ((sc.pc : Int) + 1 + callInsn.1.imm.toInt).toNat) :=
  step_call call_cu call_dec call_opc call_src call_t call_in call_depth

end Call

/-- The callee's entry, after the `call`. -/
def sEnter : State := enterState sc ((sc.pc : Int) + 1 + callInsn.1.imm.toInt).toNat

/-- The state 120 steps into the callee, where the kernel run is split
(`Builtins/RunSplit.lean`). -/
def mid : State := (runT modti3Q 120 sEnter).nextD sEnter

/-- `mid`'s registers, `pc`, CUs, regions, frames and the callee's stack frame, literally. -/
def pin : RunSplit.Pin where
  regs := fun r => [0xd8594e26#64, 0x0#64, 0x0#64, 0x6befb9ee91323f94#64, 0x40242031#64, 0x4bdda9d6#64, 0xffffffff#64, 0x7fb7e84e#64, 0x80484063#64, 0x8000000000000000#64, 0x200003000#64].getD r.val 0
  pc := 465
  cu := 136
  regions := (witnessAt 0 270).regions
  frames := [⟨15, fun i => [0x8000000000000000#64, 0x0#64, 0x0#64, 0x0#64].getD i.val 0, 0x200002000#64⟩, ⟨0, fun i => [0x0#64, 0x0#64, 0x0#64, 0x0#64].getD i.val 0, 0x200001000#64⟩]
  memLo := 0x200002fc0#64
  bytes := [0x0#8, 0x0#8, 0x0#8, 0x0#8, 0x0#8, 0x0#8, 0x0#8, 0x0#8, 0x0#8, 0x0#8, 0x0#8, 0x0#8, 0x0#8, 0x0#8, 0x0#8, 0x0#8, 0x0#8, 0x0#8, 0x0#8, 0x0#8, 0x0#8, 0x0#8, 0x0#8, 0x40#8, 0x26#8, 0x4e#8, 0x59#8, 0xd8#8, 0x63#8, 0x40#8, 0x48#8, 0x80#8, 0x21#8, 0x0#8, 0x0#8, 0x0#8, 0x0#8, 0x0#8, 0x0#8, 0x0#8, 0x0#8, 0x0#8, 0x0#8, 0x0#8, 0x0#8, 0x0#8, 0x0#8, 0x0#8, 0x26#8, 0x4e#8, 0x59#8, 0xd8#8, 0x0#8, 0x0#8, 0x0#8, 0x0#8, 0xec#8, 0x6#8, 0x1d#8, 0x65#8, 0x13#8, 0xa7#8, 0x2c#8, 0xec#8]

set_option maxRecDepth 100000 in
theorem first_half : RunSplit.isNext (runT modti3Q 120 sEnter) = true ∧ pin.Holds mid := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem second_half : (runT modti3Q 166 (pin.apply mid)).faultOf = some .cuExceeded := by
  decide +kernel

/-- With 270 CUs the input runs out before it returns (the local program). -/
theorem faults_local : (runRet modti3Q 300 (witnessAt 0 270)).faultOf = some .cuExceeded := by
  have h1 : runDepth modti3Q 1 120 sEnter = .next mid := by
    rw [runDepth_eq_runDepthV]; exact RunSplit.eq_next sEnter first_half.1
  rw [runRet, show (witnessAt 0 270).frames.length = 1 from rfl,
    show 300 = (286 + 1) + pre from rfl, runDepth_prefix _ _ _ pre _ prefix_ok,
    show stepsT modti3Q pre (witnessAt 0 270) = sc from rfl,
    runDepth_step (n := 286) step_call' (by decide +kernel),
    show enterState sc ((sc.pc : Int) + 1 + callInsn.1.imm.toInt).toNat = sEnter from rfl,
    show 286 = 120 + 166 from rfl, RunSplit.runDepth_add 120 h1,
    ← RunSplit.Pin.apply_eq first_half.2, runDepth_eq_runDepthV]
  exact second_half

/-- With 270 CUs the input runs out before it returns, in any program that holds the two
codes. -/
theorem faults_at (p : Program) (e e' : Nat) (h : Contains p e Builtins.Generated.Code.modti3)
    (hc : CallsTo p (e + 14) e') (ha : Contains p e' Builtins.Generated.Code.umodti3) :
    (runRet p 300 (witnessAt e 270)).isFault = true := by
  have := runRet_reloc (x := (⟨0, Builtins.Generated.Code.modti3.len⟩, e)) (modti3_link h hc ha)
    (by simp [calleePieces]) (s := witnessAt 0 270) rfl (argState_frames _ _ _ _ _ _)
    (Step.eq_fault faults_local) trivial
  rw [show witnessAt e 270 = { witnessAt 0 270 with pc := e } from rfl, this]
  rfl

end Builtins.Modti3.Worst
