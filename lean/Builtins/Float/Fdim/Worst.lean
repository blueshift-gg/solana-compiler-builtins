import Builtins.Witness
import Builtins.Float.Fdim.Local

/-!
# `fdim`: the worst-case input, run concretely

`fdimSpec`'s bound, 251, is `__adddf3`'s tight 236 plus the 15 instructions of `fdim` on
the path where `a > b` and `a` is nonnegative (the NaN tests, the comparisons, `lddw`,
`xor64`, `call`, `exit`). Its worst input is `__subdf3`'s (`Builtins/Float/Subdf3/Worst.lean`):
`a = 0x0008000000000001`, `b = 0x0004000000000000` (both subnormal; `a > b`, and
`__adddf3(a, -b)` is `__adddf3`'s worst case). `faults_local` shows that, given 250 CUs, it runs
out of them before it returns, so `fdim_not_cu250` (in `Builtins/Float/Fdim.lean`)
refutes every bound below 251 (`Satisfies.refute_fault`).

As in `Subdf3/Worst.lean`, the kernel runs the model on it in the local program `fdimQ`
(`Fdim/Local.lean`: `fdim`'s code, then `__adddf3`'s; `runDepth_eq_runDepthV`,
`decide +kernel`) but not through the `call`, whose `inProgram` check reads the size of
the text: the 13 instructions before it by evaluation (`step_eq_stepV`), the `call` by
`step_call` with its `inProgram` from `size_ofChunks` (`inProgram_of_le`), then the rest
(`__adddf3` and the `exit`) in the kernel. `faults_at` moves the run to any program that
holds the two codes (`runRet_reloc`).
-/

open Sbpf

namespace Builtins.Float.Fdim.Worst

/-- The worst-case input as a concrete call entry at slot `e` with `cu` CUs. -/
def witnessAt (e cu : Nat) : State :=
  argState e cu 0x0008000000000001#64 0x0004000000000000#64 0 0

/-- One step, through the text's view. -/
abbrev stepT (s : State) : Step :=
  stepV fdimQ (TextView.size fdimQ.text) (TextView.byte fdimQ.text) s

/-- The state after `k` steps from `witnessAt 0 250`. -/
def sAt : Nat → State
  | 0 => witnessAt 0 250
  | k + 1 => (stepT (sAt k)).nextD (sAt k)

set_option maxRecDepth 100000 in
theorem step0 : step fdimQ (sAt 0) = .next (sAt 1) := by
  rw [step_eq_stepV]; rfl

set_option maxRecDepth 100000 in
theorem step1 : step fdimQ (sAt 1) = .next (sAt 2) := by
  rw [step_eq_stepV]; rfl

set_option maxRecDepth 100000 in
theorem step2 : step fdimQ (sAt 2) = .next (sAt 3) := by
  rw [step_eq_stepV]; rfl

set_option maxRecDepth 100000 in
theorem step3 : step fdimQ (sAt 3) = .next (sAt 4) := by
  rw [step_eq_stepV]; rfl

set_option maxRecDepth 100000 in
theorem step4 : step fdimQ (sAt 4) = .next (sAt 5) := by
  rw [step_eq_stepV]; rfl

set_option maxRecDepth 100000 in
theorem step5 : step fdimQ (sAt 5) = .next (sAt 6) := by
  rw [step_eq_stepV]; rfl

set_option maxRecDepth 100000 in
theorem step6 : step fdimQ (sAt 6) = .next (sAt 7) := by
  rw [step_eq_stepV]; rfl

set_option maxRecDepth 100000 in
theorem step7 : step fdimQ (sAt 7) = .next (sAt 8) := by
  rw [step_eq_stepV]; rfl

set_option maxRecDepth 100000 in
theorem step8 : step fdimQ (sAt 8) = .next (sAt 9) := by
  rw [step_eq_stepV]; rfl

set_option maxRecDepth 100000 in
theorem step9 : step fdimQ (sAt 9) = .next (sAt 10) := by
  rw [step_eq_stepV]; rfl

set_option maxRecDepth 100000 in
theorem step10 : step fdimQ (sAt 10) = .next (sAt 11) := by
  rw [step_eq_stepV]; rfl

set_option maxRecDepth 100000 in
theorem step11 : step fdimQ (sAt 11) = .next (sAt 12) := by
  rw [step_eq_stepV]; rfl

set_option maxRecDepth 100000 in
theorem step12 : step fdimQ (sAt 12) = .next (sAt 13) := by
  rw [step_eq_stepV]; rfl

/-- The `call` at `sAt 13`. -/
def callInsn : Insn × Nat :=
  (decodeV (TextView.size fdimQ.text) (TextView.byte fdimQ.text) (sAt 13).pc).getD default

section Call

set_option maxRecDepth 100000

theorem call_dec :
    decode fdimQ.text (sAt 13).pc = some (callInsn.1, callInsn.2) := by
  rw [TextView.decode_eq]; rfl

theorem call_le : ((((sAt 13).pc : Int) + 1 + callInsn.1.imm.toInt).toNat + 1) * 8 ≤
    8 * Code.localLen Builtins.Generated.Code.fdim [Builtins.Generated.Code.adddf3] := by
  decide +kernel

theorem call_in :
    inProgram fdimQ (((sAt 13).pc : Int) + 1 + callInsn.1.imm.toInt).toNat =
      true :=
  inProgram_of_le (size_ofChunks _ _ _) call_le

theorem call_cu : (sAt 13).cu ≠ 0 := by decide +kernel
theorem call_opc : callInsn.1.opc = 0x85 := by decide +kernel
theorem call_src : callInsn.1.src = 1 := by decide +kernel
theorem call_t : (0 : Int) ≤ ((sAt 13).pc : Int) + 1 + callInsn.1.imm.toInt := by decide +kernel
theorem call_depth : (sAt 13).frames.length + 1 ≠ maxCallDepth := by decide +kernel

theorem stepCall : step fdimQ (sAt 13) =
    .next (enterState (sAt 13) (((sAt 13).pc : Int) + 1 + callInsn.1.imm.toInt).toNat) :=
  step_call call_cu call_dec call_opc call_src call_t call_in call_depth

end Call

/-- With 250 CUs the worst input runs out before it returns (the local program). -/
theorem faults_local : (runRet fdimQ 300 (witnessAt 0 250)).faultOf = some .cuExceeded := by
  rw [runRet, show (witnessAt 0 250).frames.length = 1 from rfl, show witnessAt 0 250 = sAt 0 from rfl,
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
    runDepth_step (n := 286) stepCall (by decide +kernel), runDepth_eq_runDepthV]
  decide +kernel

/-- With 250 CUs the worst input runs out before it returns, in any program that holds the
two codes. -/
theorem faults_at (p : Program) (e e' : Nat) (h : Contains p e Builtins.Generated.Code.fdim)
    (hc : CallsTo p (e + 21) e') (ha : Contains p e' Builtins.Generated.Code.adddf3) :
    (runRet p 300 (witnessAt e 250)).isFault = true := by
  have := runRet_reloc (x := (⟨0, Builtins.Generated.Code.fdim.len⟩, e)) (fdim_link h hc ha)
    (by simp [calleePieces]) (s := witnessAt 0 250) rfl (argState_frames _ _ _ _ _ _)
    (Step.eq_fault faults_local) trivial
  rw [show witnessAt e 250 = { witnessAt 0 250 with pc := e } from rfl, this]
  rfl

end Builtins.Float.Fdim.Worst
