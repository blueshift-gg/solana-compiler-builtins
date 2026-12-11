import Builtins.Witness
import Builtins.Float.Fdimf.Local

/-!
# `fdimf`: the worst-case input, run concretely

`fdimfSpec`'s bound, 105, is `__addsf3`'s tight 87 plus the 18 instructions of `fdimf` on
the path where `a > b` and `a` is nonnegative (the NaN tests, the shifts, the sign test,
`r0 = 0`, the comparison, `xor64`, `call`, `exit`). Its worst input is `__subsf3`'s
(`Builtins/Float/Subsf3/Worst.lean`): `a = 0x01000000`, `b = 0x00ffffff` (`a > b`, and
`__addsf3(a, -b)` is `__addsf3`'s worst case). `faults_local` shows that, given 104 CUs, it runs
out of them before it returns, so `fdimf_not_cu104` (in `Builtins/Float/Fdimf.lean`)
refutes every bound below 105 (`Satisfies.refute_fault`).

As in `Fdim/Worst.lean`, the kernel runs the model on it (`runDepth_eq_runDepthV`,
`decide +kernel`), in the local program `fdimfQ` (`Fdimf/Local.lean`: `fdimf`'s code, then
`__addsf3`'s), but not through the `call`, whose `inProgram` check reads the size of
the text: the 16 instructions before it by evaluation (`step_eq_stepV`), the `call`
by `step_call` with its `inProgram` from `size_ofChunks` (`inProgram_of_le`), then the rest
(`__addsf3` and the `exit`) in the kernel. `faults_at` moves the run to any program that holds
the two codes (`runRet_reloc`).
-/

open Sbpf

namespace Builtins.Float.Fdimf.Worst

/-- The worst-case input as a concrete call entry at slot `e` with `cu` CUs. -/
def witnessAt (e cu : Nat) : State :=
  argState e cu 0x01000000#64 0x00ffffff#64 0 0

/-- One step, through the text's view. -/
abbrev stepT (s : State) : Step :=
  stepV fdimfQ (TextView.size fdimfQ.text) (TextView.byte fdimfQ.text) s

/-- The state after `k` steps from `witnessAt 0 104`. -/
def sAt : Nat → State
  | 0 => witnessAt 0 104
  | k + 1 => (stepT (sAt k)).nextD (sAt k)

set_option maxRecDepth 100000 in
theorem step0 : step fdimfQ (sAt 0) = .next (sAt 1) := by
  rw [step_eq_stepV]; rfl

set_option maxRecDepth 100000 in
theorem step1 : step fdimfQ (sAt 1) = .next (sAt 2) := by
  rw [step_eq_stepV]; rfl

set_option maxRecDepth 100000 in
theorem step2 : step fdimfQ (sAt 2) = .next (sAt 3) := by
  rw [step_eq_stepV]; rfl

set_option maxRecDepth 100000 in
theorem step3 : step fdimfQ (sAt 3) = .next (sAt 4) := by
  rw [step_eq_stepV]; rfl

set_option maxRecDepth 100000 in
theorem step4 : step fdimfQ (sAt 4) = .next (sAt 5) := by
  rw [step_eq_stepV]; rfl

set_option maxRecDepth 100000 in
theorem step5 : step fdimfQ (sAt 5) = .next (sAt 6) := by
  rw [step_eq_stepV]; rfl

set_option maxRecDepth 100000 in
theorem step6 : step fdimfQ (sAt 6) = .next (sAt 7) := by
  rw [step_eq_stepV]; rfl

set_option maxRecDepth 100000 in
theorem step7 : step fdimfQ (sAt 7) = .next (sAt 8) := by
  rw [step_eq_stepV]; rfl

set_option maxRecDepth 100000 in
theorem step8 : step fdimfQ (sAt 8) = .next (sAt 9) := by
  rw [step_eq_stepV]; rfl

set_option maxRecDepth 100000 in
theorem step9 : step fdimfQ (sAt 9) = .next (sAt 10) := by
  rw [step_eq_stepV]; rfl

set_option maxRecDepth 100000 in
theorem step10 : step fdimfQ (sAt 10) = .next (sAt 11) := by
  rw [step_eq_stepV]; rfl

set_option maxRecDepth 100000 in
theorem step11 : step fdimfQ (sAt 11) = .next (sAt 12) := by
  rw [step_eq_stepV]; rfl

set_option maxRecDepth 100000 in
theorem step12 : step fdimfQ (sAt 12) = .next (sAt 13) := by
  rw [step_eq_stepV]; rfl

set_option maxRecDepth 100000 in
theorem step13 : step fdimfQ (sAt 13) = .next (sAt 14) := by
  rw [step_eq_stepV]; rfl

set_option maxRecDepth 100000 in
theorem step14 : step fdimfQ (sAt 14) = .next (sAt 15) := by
  rw [step_eq_stepV]; rfl

set_option maxRecDepth 100000 in
theorem step15 : step fdimfQ (sAt 15) = .next (sAt 16) := by
  rw [step_eq_stepV]; rfl

/-- The `call` at `sAt 16`. -/
def callInsn : Insn × Nat :=
  (decodeV (TextView.size fdimfQ.text) (TextView.byte fdimfQ.text) (sAt 16).pc).getD default

section Call

set_option maxRecDepth 100000

theorem call_dec : decode fdimfQ.text (sAt 16).pc = some (callInsn.1, callInsn.2) := by
  rw [TextView.decode_eq]; rfl

theorem call_le : ((((sAt 16).pc : Int) + 1 + callInsn.1.imm.toInt).toNat + 1) * 8 ≤
    8 * Code.localLen Builtins.Generated.Code.fdimf [Builtins.Generated.Code.addsf3] := by
  decide +kernel

theorem call_in :
    inProgram fdimfQ (((sAt 16).pc : Int) + 1 + callInsn.1.imm.toInt).toNat = true :=
  inProgram_of_le (size_ofChunks _ _ _) call_le

theorem call_cu : (sAt 16).cu ≠ 0 := by decide +kernel
theorem call_opc : callInsn.1.opc = 0x85 := by decide +kernel
theorem call_src : callInsn.1.src = 1 := by decide +kernel
theorem call_t : (0 : Int) ≤ ((sAt 16).pc : Int) + 1 + callInsn.1.imm.toInt := by decide +kernel
theorem call_depth : (sAt 16).frames.length + 1 ≠ maxCallDepth := by decide +kernel

theorem stepCall : step fdimfQ (sAt 16) =
    .next (enterState (sAt 16) (((sAt 16).pc : Int) + 1 + callInsn.1.imm.toInt).toNat) :=
  step_call call_cu call_dec call_opc call_src call_t call_in call_depth

end Call

/-- With 104 CUs the worst input runs out before it returns (the local program). -/
theorem faults_local : (runRet fdimfQ 300 (witnessAt 0 104)).faultOf = some .cuExceeded := by
  rw [runRet, show (witnessAt 0 104).frames.length = 1 from rfl,
    show witnessAt 0 104 = sAt 0 from rfl,
    runDepth_step (n := 299) step0 (by decide +kernel),
    runDepth_step (n := 298) step1 (by decide +kernel),
    runDepth_step (n := 297) step2 (by decide +kernel),
    runDepth_step (n := 296) step3 (by decide +kernel),
    runDepth_step (n := 295) step4 (by decide +kernel),
    runDepth_step (n := 294) step5 (by decide +kernel),
    runDepth_step (n := 293) step6 (by decide +kernel),
    runDepth_step (n := 292) step7 (by decide +kernel),
    runDepth_step (n := 291) step8 (by decide +kernel),
    runDepth_step (n := 290) step9 (by decide +kernel),
    runDepth_step (n := 289) step10 (by decide +kernel),
    runDepth_step (n := 288) step11 (by decide +kernel),
    runDepth_step (n := 287) step12 (by decide +kernel),
    runDepth_step (n := 286) step13 (by decide +kernel),
    runDepth_step (n := 285) step14 (by decide +kernel),
    runDepth_step (n := 284) step15 (by decide +kernel),
    runDepth_step (n := 283) stepCall (by decide +kernel), runDepth_eq_runDepthV]
  decide +kernel

/-- With 104 CUs the worst input runs out before it returns, in any program that holds the
two codes. -/
theorem faults_at (p : Program) (e e' : Nat) (h : Contains p e Builtins.Generated.Code.fdimf)
    (hc : CallsTo p (e + 20) e') (ha : Contains p e' Builtins.Generated.Code.addsf3) :
    (runRet p 300 (witnessAt e 104)).isFault = true := by
  have := runRet_reloc (x := (⟨0, Builtins.Generated.Code.fdimf.len⟩, e)) (fdimf_link h hc ha)
    (by simp [calleePieces]) (s := witnessAt 0 104) rfl (argState_frames _ _ _ _ _ _)
    (Step.eq_fault faults_local) trivial
  rw [show witnessAt e 104 = { witnessAt 0 104 with pc := e } from rfl, this]
  rfl

end Builtins.Float.Fdimf.Worst
