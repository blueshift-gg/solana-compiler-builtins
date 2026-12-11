import Sbpf.Triple
import Sbpf.Vcgen
import Builtins.Generated.Program
import Builtins.Generated.Entries
import Builtins.NoVacuity
import Builtins.Float.Fma.Spec

/-!
# `fma`: the worst input, run in the kernel

`fma_faults`: `x = 0x1f625a23d31fa3df`, `y = 0x1f606d9d380627e1`, `z = 0x800000012d7de3bf`
runs out of 264 CUs before it returns. The product's significands `m_x·m_y` are
`m_z·2^72 - 1` (`m_x·m_y ≡ -1 mod 2^72`), and the exponents put `z`'s last bit `2^72` above
the product's: `z` is subnormal (the special-operand path and the unpacking), the product is
shifted right by 19 into the low word, and the difference cancels to its last bit (`1`: the
negation, the shift by 62 into the top word, the shifts by 32, 16, 8, 4, 2, 1) and rounds as
a subnormal (to `-0`): every step of the longest path, 265 CUs.

The kernel runs the model on it (`runDepth_eq_runDepthV`, `decide +kernel`) in two halves,
each within the memory cap: 165 steps to `e + 189`, after the reload of the sign word
(`fma_w_next`), where the state is `fma_w_mid`, which `fma_w_mid_eq` pins (registers, `pc`,
CUs, frames) as `fma_w_lit` (its memory, regions and the rest left as `fma_w_mid`'s: the
second half reads none of them); then the last 100 from `fma_w_lit` (`fma_faults`).
-/

namespace Builtins.Float

open Sbpf

/-- The worst input, with 264 CUs. -/
def fma_w : State :=
  argState fmaEntry 264 0x1f625a23d31fa3df#64 0x1f606d9d380627e1#64 0x800000012d7de3bf#64 0

/-- The run, through the text's view. -/
abbrev fma_runV (n : Nat) (s : State) : Step :=
  runDepthV Generated.program (TextView.size Generated.program.text)
    (TextView.byte Generated.program.text) 1 n s

/-- `true` for a step that continues. -/
def fma_isNext : Step → Bool
  | .next _ => true
  | _ => false

theorem fma_eq_next {r : Step} (d : State) (h : fma_isNext r = true) : r = .next (r.nextD d) := by
  cases r <;> simp_all [fma_isNext, Step.nextD]

/-- Running `k + n` steps is running `k`, then `n` from where they stopped. -/
theorem fma_runDepth_add {p : Program} {d : Nat} (k : Nat) : ∀ {n : Nat} {s s' : State},
    runDepth p d k s = .next s' → runDepth p d (k + n) s = runDepth p d n s' := by
  induction k with
  | zero => intro n s s' h; simp only [runDepth, Step.next.injEq] at h; subst h; simp
  | succ k ih =>
    intro n s s' h
    rw [show k + 1 + n = (k + n) + 1 by omega]
    simp only [runDepth] at h ⊢
    cases hs : step p s with
    | next t =>
      rw [hs] at h
      simp only at h ⊢
      by_cases hd : t.frames.length < d
      · rw [ite_eq_left hd] at h; cases h
      · rw [ite_eq_right hd] at h ⊢; exact ih h
    | exit t => rw [hs] at h; cases h
    | fault f => rw [hs] at h; cases h

/-- A placeholder frame (the default of `headD`). -/
def fma_frame0 : Frame := ⟨0, fun _ => 0, 0⟩

/-- The state at the cut point `e + 189`, as the first half leaves it. -/
def fma_w_mid : State := (fma_runV 165 fma_w).nextD fma_w

/-- Its registers. -/
def fma_w_regs (r : Reg) : BitVec 64 :=
  if r.val = 0 then 0x12d7de3beff#64 else if r.val = 1 then 0x12d7de3beff#64
  else if r.val = 2 then 0x12d7de3bf00#64 else if r.val = 3 then 1#64
  else if r.val = 4 then 0xffffffffffffffff#64 else if r.val = 5 then 1#64
  else if r.val = 6 then 0x3eb#64 else if r.val = 7 then 0#64
  else if r.val = 8 then 0x1fffffffffff#64 else if r.val = 9 then 0x387c59d050b9800#64
  else fma_w.regs r

/-- `m` with the registers, `pc`, CUs and frames of the first half's end. -/
def fma_w_set (m : State) : State :=
  { m with regs := fma_w_regs, pc := fmaEntry + 189, cu := 99, frames := fma_w.frames }

/-- The state the second half starts from: `fma_w_mid` with its registers, `pc`, CUs and
frames given. -/
abbrev fma_w_lit : State := fma_w_set fma_w_mid

set_option maxRecDepth 100000 in
theorem fma_w_next : fma_isNext (fma_runV 165 fma_w) = true := by decide +kernel

set_option maxRecDepth 100000 in
theorem fma_w_regs_eq : ∀ r, fma_w_mid.regs r = fma_w_regs r := by decide +kernel
set_option maxRecDepth 100000 in
theorem fma_w_pc : fma_w_mid.pc = fmaEntry + 189 := by decide +kernel
set_option maxRecDepth 100000 in
theorem fma_w_cu : fma_w_mid.cu = 99 := by decide +kernel
set_option maxRecDepth 100000 in
theorem fma_w_len : fma_w_mid.frames.length = 1 := by decide +kernel
set_option maxRecDepth 100000 in
theorem fma_w_retPc : (fma_w_mid.frames.headD fma_frame0).retPc = 0 := by decide +kernel
set_option maxRecDepth 100000 in
theorem fma_w_fp : (fma_w_mid.frames.headD fma_frame0).savedFp = mmStackStart + 4096 := by
  decide +kernel
set_option maxRecDepth 100000 in
theorem fma_w_saved : ∀ i, (fma_w_mid.frames.headD fma_frame0).savedRegs i = 0#64 := by
  decide +kernel

/-- The first half's state is `fma_w_lit`. -/
theorem fma_w_mid_eq : fma_w_mid = fma_w_set fma_w_mid := by
  have hr := fma_w_regs_eq
  have hpc := fma_w_pc
  have hcu := fma_w_cu
  have hlen := fma_w_len
  have hpc0 := fma_w_retPc
  have hfp := fma_w_fp
  have hsr := fma_w_saved
  -- (`fma_w_set`'s fields, for any state: `fma_w_mid` is never compared as a structure,
  -- which would run the first half in the elaborator)
  have hset : ∀ m : State, (fma_w_set m).mem = m.mem ∧ (fma_w_set m).regions = m.regions ∧
      (fma_w_set m).returnData = m.returnData ∧ (fma_w_set m).env = m.env ∧
      (fma_w_set m).log = m.log ∧ (fma_w_set m).sys = m.sys ∧ (fma_w_set m).regs = fma_w_regs ∧
      (fma_w_set m).pc = fmaEntry + 189 ∧ (fma_w_set m).cu = 99 ∧
      (fma_w_set m).frames = fma_w.frames := fun _ => ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  obtain ⟨hm, hg, hd, he, hl, hs, hr', hpc', hcu', hfr⟩ := hset fma_w_mid
  refine State.ext' ((funext hr).trans hr'.symm) (hpc.trans hpc'.symm) hm.symm ?_
    (hcu.trans hcu'.symm) hg.symm hd.symm he.symm hl.symm hs.symm
  rw [hfr]
  obtain ⟨f, hf⟩ := List.length_eq_one_iff.mp hlen
  have hh : fma_w_mid.frames.headD fma_frame0 = f := by rw [hf]; rfl
  rw [hh] at hpc0 hfp hsr
  rw [hf]
  show [f] = [{ retPc := 0, savedRegs := fun _ => 0, savedFp := mmStackStart + 4096 }]
  cases f with
  | mk rp sr fp =>
    simp only at hpc0 hfp hsr
    subst hpc0 hfp
    have : sr = fun _ => 0 := funext hsr
    subst this
    rfl

set_option maxRecDepth 100000 in
/-- The second half: from `e + 189` with 99 CUs, the run faults. -/
theorem fma_w_tail : (fma_runV 235 fma_w_lit).isFault = true := by decide +kernel

/-- With 264 CUs the worst input runs out before it returns. -/
theorem fma_faults :
    (runRet Generated.program 400
      (argState fmaEntry 264 0x1f625a23d31fa3df#64 0x1f606d9d380627e1#64
        0x800000012d7de3bf#64 0)).isFault = true := by
  have h1 : runDepth Generated.program 1 165 fma_w = .next fma_w_mid := by
    rw [runDepth_eq_runDepthV]; exact fma_eq_next fma_w fma_w_next
  show (runDepth Generated.program 1 (165 + 235) fma_w).isFault = true
  rw [fma_runDepth_add 165 h1, fma_w_mid_eq, runDepth_eq_runDepthV]
  exact fma_w_tail

end Builtins.Float
