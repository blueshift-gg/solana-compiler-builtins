import Sbpf.Triple
import Sbpf.NoVacuity
import Sbpf.Vcgen
import Builtins.NoVacuity

/-!
# Concrete runs in two halves

A kernel run of a worst input (`decide +kernel` on `runDepthV`) keeps every state it computes
until the check ends, so a long run can take more than the memory budget of a module. Here
it is split at a state `mid` after `k` steps: `runDepth_add` runs the rest from `mid`, and
`Pin` replaces `mid` by a state whose registers, `pc`, CUs, regions, frames and some bytes
of memory are literals (`Pin.apply`), so that the second half's kernel run does not compute
the first half again. `Pin.apply_eq` proves the replacement is `mid` itself from `Pin.Holds`,
which one `decide +kernel` checks on `mid`. The rest of `mid` (the other bytes of memory,
the return data, the environment, the log, the syscall state) stays `mid`'s: the second half
must not read it, or the kernel runs the first half again (correct, but no saving).
-/

namespace Builtins.RunSplit

open Sbpf

/-- Running `k + n` steps is running `k`, then `n` from where they stopped. -/
theorem runDepth_add {p : Program} {d : Nat} (k : Nat) : ∀ {n : Nat} {s s' : State},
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

/-- `true` for a step that continues. -/
def isNext : Step → Bool
  | .next _ => true
  | _ => false

theorem eq_next {r : Step} (d : State) (h : isNext r = true) : r = .next (r.nextD d) := by
  cases r <;> simp_all [isNext, Step.nextD]

/-- The literal parts of a state. -/
structure Pin where
  regs : Reg → BitVec 64
  pc : Nat
  cu : Nat
  regions : List Region
  frames : List Frame
  /-- `bytes[i]` is the byte at `memLo + i`. -/
  memLo : BitVec 64
  bytes : List (BitVec 8)

/-- Two frames with the same fields. -/
def FrameEq (f g : Frame) : Prop :=
  f.retPc = g.retPc ∧ (∀ i : Fin 4, f.savedRegs i = g.savedRegs i) ∧ f.savedFp = g.savedFp

instance (f g : Frame) : Decidable (FrameEq f g) := inferInstanceAs (Decidable (_ ∧ _ ∧ _))

/-- Two lists of frames, frame by frame. -/
def FramesEq : List Frame → List Frame → Prop
  | [], [] => True
  | f :: fs, g :: gs => FrameEq f g ∧ FramesEq fs gs
  | _, _ => False

instance framesEqDec : (fs gs : List Frame) → Decidable (FramesEq fs gs)
  | [], [] => isTrue trivial
  | f :: fs, g :: gs =>
    have := framesEqDec fs gs
    inferInstanceAs (Decidable (FrameEq f g ∧ FramesEq fs gs))
  | [], _ :: _ => isFalse id
  | _ :: _, [] => isFalse id

theorem FramesEq.eq : ∀ {fs gs : List Frame}, FramesEq fs gs → fs = gs
  | [], [], _ => rfl
  | f :: fs, g :: gs, ⟨⟨h1, h2, h3⟩, h⟩ => by
    rw [FramesEq.eq h]
    cases f; cases g
    simp only at h1 h2 h3
    subst h1 h3
    rw [funext h2]
  | [], _ :: _, h => h.elim
  | _ :: _, [], h => h.elim

/-- `m` agrees with the pin. -/
def Pin.Holds (P : Pin) (m : State) : Prop :=
  (∀ r : Reg, m.regs r = P.regs r) ∧ m.pc = P.pc ∧ m.cu = P.cu ∧ m.regions = P.regions ∧
    FramesEq m.frames P.frames ∧
    ∀ i : Fin P.bytes.length, m.mem (P.memLo + BitVec.ofNat 64 i.val) = P.bytes[i]

instance (P : Pin) (m : State) : Decidable (P.Holds m) :=
  inferInstanceAs (Decidable (_ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _))

/-- `m` with the pin's literals. -/
def Pin.apply (P : Pin) (m : State) : State :=
  { m with
    regs := P.regs, pc := P.pc, cu := P.cu, regions := P.regions, frames := P.frames,
    mem := fun a =>
      if h : (a - P.memLo).toNat < P.bytes.length then P.bytes[(a - P.memLo).toNat] else m.mem a }

theorem Pin.apply_eq {P : Pin} {m : State} (h : P.Holds m) : P.apply m = m := by
  obtain ⟨hr, hpc, hcu, hg, hf, hm⟩ := h
  refine State.ext' (funext fun r => (hr r).symm) hpc.symm ?_ (FramesEq.eq hf).symm hcu.symm
    hg.symm rfl rfl rfl rfl
  funext a
  simp only [Pin.apply]
  split
  · rename_i hlt
    have := hm ⟨_, hlt⟩
    have e : P.memLo + (a - P.memLo) = a := by rw [BitVec.add_comm, BitVec.sub_add_cancel]
    simp only [BitVec.ofNat_toNat, BitVec.setWidth_eq, Fin.getElem_fin, e] at this
    exact this.symm
  · rfl

end Builtins.RunSplit
