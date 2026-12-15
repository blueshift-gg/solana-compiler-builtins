import Sbpf.Triple
import Sbpf.NoVacuity

/-!
# Relocation: running a function's code from another program

A builtin's proofs are about its own code, not about where the linker put it. They are
proved once against a small local program `q` (the function's code at slot 0, followed by
the code of the functions it calls), and this file moves them to any program `p` that holds
the same code somewhere else (`Link q p L`): `Satisfies.reloc`, `Verified.reloc` and
`runRet_reloc` (a run that faults, for the CU-tightness witnesses).

## Pieces

`L` lists the pieces of `q`: `len` slots at slot `qs` of `q`, which sit at slot `ps` of `p`
(`(⟨qs, len⟩, ps)`). For every slot of every piece:

* `p` decodes the same instruction at the same offset of the piece's copy (`SlotMatch`), up
  to the `imm` of an internal call, the one field the layout changes;
* an internal call (`call imm`, `src = 1`) targets the start of a piece in `q` and of the
  same piece in `p` (`CallsTo`);
* every successor (fall-through, jump target, the return slot of a call) stays inside the
  piece, there is no `callx`, and every syscall is a memory syscall (`LocalOk`, about `q`
  alone).

So the code is position-independent between the pieces: jumps are relative and stay inside
their piece, and calls are relative but checked against the layout of each program. A run
of `q` from the entry of a piece that does not fault runs the same way in `p`, slot for
slot, with the pc and the return slots of the frames it pushes moved with their pieces
(`Sim`), and ends in the same state (`runDepth_sim`): the frames below the entry are the
same, so its last `exit` returns to the same caller.

## What the simulation leaves out

`q`'s run may fault where `p`'s would not (an `executionOverrun` or `invalidInsn` at the end
of `q`'s text): only the faults that do not read the text carry over (`TextIndep`). The
spec must not read the entry state's pc (`Spec.PcFree`, `rfl` for every builtin spec): the
entry slot is all that differs between the two entry states.
-/

namespace Sbpf

/-! ## Syscalls and stores do not read the pc or the frames -/

/-- `f` neither reads nor writes the pc and the frames of its state. -/
def Oblivious (f : State → Except Fault State) : Prop :=
  ∀ s a F, f { s with pc := a, frames := F } = (f s).map fun t => { t with pc := a, frames := F }

/-- An oblivious `f` keeps the pc and the frames. -/
theorem Oblivious.keeps {f : State → Except Fault State} (h : Oblivious f) {s t : State}
    (ht : f s = .ok t) : t = { t with pc := s.pc, frames := s.frames } := by
  have := h s s.pc s.frames
  rw [ht] at this
  simp only [Except.map] at this
  exact Except.ok.inj this

theorem accountGrow_oblivious (s : State) (a : Nat) (F : List Frame) (addr : BitVec 64)
    (n : Nat) : accountGrow { s with pc := a, frames := F } addr n =
      (accountGrow s addr n).map fun t => { t with pc := a, frames := F } := by
  unfold accountGrow
  dsimp only
  cases findRegion s.regions addr with
  | none => rfl
  | some r =>
    dsimp only
    cases r.account with
    | none => rfl
    | some _ =>
      dsimp only
      repeat' split
      all_goals rfl

theorem storeH_oblivious (addr : BitVec 64) (n : Nat) (v : BitVec 64) :
    Oblivious fun s => storeH s addr n v := by
  intro s a F
  dsimp only
  unfold storeH
  have hs : store { s with pc := a, frames := F } addr n v = store s addr n v := rfl
  rw [hs, accountGrow_oblivious]
  cases store s addr n v with
  | ok m => rfl
  | error f =>
    dsimp only
    cases accountGrow s addr n with
    | none => rfl
    | some s' =>
      dsimp only [Option.map]
      have hs' : store { s' with pc := a, frames := F } addr n v = store s' addr n v := rfl
      rw [hs']
      cases store s' addr n v <;> rfl

theorem sysTouch_oblivious (addr : BitVec 64) (n : Nat) :
    Oblivious fun s => sysTouch s addr n := by
  intro s a F
  dsimp only
  unfold sysTouch
  split
  · rfl
  · have ht : translate ({ s with pc := a, frames := F } : State).regions true addr n =
        translate s.regions true addr n := rfl
    rw [ht, accountGrow_oblivious]
    cases translate s.regions true addr n with
    | ok _ => rfl
    | error _ =>
      dsimp only
      cases accountGrow s addr n with
      | none => rfl
      | some s' => dsimp only [Option.map]; split <;> rfl

theorem memmoveBody_oblivious (dst src : BitVec 64) (n : Nat) :
    Oblivious fun s => memmoveBody s dst src n := by
  intro s a F
  dsimp only
  unfold memmoveBody
  have hob := sysTouch_oblivious dst n s a F
  dsimp only at hob
  rw [hob]
  cases h : sysTouch s dst n with
  | error _ => rfl
  | ok t =>
    have ht : ∀ st x m, sysTranslate ({ t with pc := a, frames := F } : State) st x m =
        sysTranslate t st x m := fun _ _ _ => rfl
    simp only [Except.map, bind, Except.bind, ht]
    cases sysTranslate t true dst n <;> cases sysTranslate t false src n <;> rfl

theorem Syscall.body_oblivious (sc : Syscall) : Oblivious fun s => sc.body s := by
  intro s a F
  dsimp only
  have h1 : ({ s with pc := a, frames := F } : State).reg 1 = s.reg 1 := rfl
  have h2 : ({ s with pc := a, frames := F } : State).reg 2 = s.reg 2 := rfl
  have h3 : ({ s with pc := a, frames := F } : State).reg 3 = s.reg 3 := rfl
  have h4 : ({ s with pc := a, frames := F } : State).reg 4 = s.reg 4 := rfl
  cases sc
  case memcpy =>
    simp only [Syscall.body]
    rw [h1, h2, h3]
    split
    · have hob := memmoveBody_oblivious (s.reg 1) (s.reg 2) (s.reg 3).toNat s a F
      dsimp only at hob
      rw [hob]
      cases memmoveBody s (s.reg 1) (s.reg 2) (s.reg 3).toNat <;> rfl
    · rfl
  case memmove =>
    simp only [Syscall.body]
    have hob := memmoveBody_oblivious (s.reg 1) (s.reg 2) (s.reg 3).toNat s a F
    dsimp only at hob
    rw [h1, h2, h3, hob]
    cases memmoveBody s (s.reg 1) (s.reg 2) (s.reg 3).toNat <;> rfl
  case memset =>
    simp only [Syscall.body]
    have hob := sysTouch_oblivious (s.reg 1) (s.reg 3).toNat s a F
    dsimp only at hob
    rw [h1, h2, h3, hob]
    cases sysTouch s (s.reg 1) (s.reg 3).toNat with
    | error _ => rfl
    | ok t =>
      have ht : ∀ st x m, sysTranslate ({ t with pc := a, frames := F } : State) st x m =
          sysTranslate t st x m := fun _ _ _ => rfl
      simp only [Except.map, bind, Except.bind, ht]
      cases sysTranslate t true (s.reg 1) (s.reg 3).toNat <;> rfl
  case memcmp =>
    simp only [Syscall.body]
    rw [h1, h2, h3, h4]
    have ht : ∀ st x n, sysTranslate ({ s with pc := a, frames := F } : State) st x n =
        sysTranslate s st x n := fun _ _ _ => rfl
    rw [ht, ht]
    cases sysTranslate s false (s.reg 1) (s.reg 3).toNat with
    | error _ => rfl
    | ok _ =>
      cases sysTranslate s false (s.reg 2) (s.reg 3).toNat with
      | error _ => rfl
      | ok _ =>
        simp only [bind, Except.bind, pure, Except.pure]
        have hob := sysTouch_oblivious (s.reg 4) 4 s a F
        dsimp only at hob
        rw [hob]
        cases sysTouch s (s.reg 4) 4 with
        | error _ => rfl
        | ok t =>
          simp only [Except.map]
          cases translate t.regions true (s.reg 4) 4 with
          | error _ => rfl
          | ok r =>
            dsimp only
            by_cases hal : (r.hostOff + (s.reg 4 - r.start).toNat) % 4 = 0
            · simp only [hal]; rfl
            · simp only [hal]; rfl
  case remainingCu => rfl
  case setReturnData =>
    simp only [Syscall.body]
    have ht : translate ({ s with pc := a, frames := F } : State).regions false (s.reg 1)
        (s.reg 2).toNat = translate s.regions false (s.reg 1) (s.reg 2).toNat := rfl
    rw [h1, h2]
    by_cases hb : (s.reg 2).toNat > maxReturnData
    · simp only [hb]; rfl
    · by_cases hz : (s.reg 2).toNat = 0
      · simp only [hz]; rfl
      · simp only [hb, hz]
        rw [ht]
        cases translate s.regions false (s.reg 1) (s.reg 2).toNat <;> rfl
  all_goals rfl

/-- A memory syscall's run neither reads nor writes the pc and the frames. -/
theorem Syscall.run_oblivious {sc : Syscall} (hm : sc.isMem = true) :
    Oblivious fun s => sc.run s := by
  intro s a F
  dsimp only
  simp only [Syscall.run, Syscall.exec_mem hm, Mem.exec]
  have hc : sc.cost { s with pc := a, frames := F } = sc.cost s := by
    cases sc <;> rfl
  rw [hc]
  by_cases hlt : s.cu < sc.cost s
  · simp only [hlt]; rfl
  · simp only [hlt]
    have hb := Syscall.body_oblivious sc { s with cu := s.cu - sc.cost s } a F
    dsimp only at hb
    rw [hb]
    cases sc.body { s with cu := s.cu - sc.cost s } <;> rfl

/-! ## One instruction at another slot -/

/-- The jump target of `i` at slot `pc`. -/
def jumpTarget (pc : Nat) (i : Insn) : Int := (pc : Int) + 1 + i.off.toInt

theorem UInt8.toNat_ne_of_ne {a : UInt8} {n : Nat} (h : a ≠ n.toUInt8) (hn : n < 256) :
    a.toNat ≠ n := by
  intro h'
  apply h
  apply UInt8.toNat_inj.mp
  rw [h']
  simp [Nat.mod_eq_of_lt hn]

/-- An instruction other than `call`, `callx` and `exit`, executed at slot `b` with the
frames `F` instead of `s.pc` and `s.frames`: the same step, with the next pc moved by
`b - s.pc` (a jump's target must not be negative at either slot). -/
theorem exec_ord {q p : Program} (s : State) (i : Insn) (b : Nat) (F : List Frame)
    (h85 : i.opc ≠ 0x85) (h8d : i.opc ≠ 0x8d) (h95 : i.opc ≠ 0x95)
    (hj : opcCls i.opc = .jmp ∨ opcCls i.opc = .jmp32 →
      0 ≤ jumpTarget s.pc i ∧ 0 ≤ jumpTarget b i) :
    exec p { s with pc := b, frames := F } i = match exec q s i with
      | .next t => .next { t with pc := t.pc + b - s.pc, frames := F }
      | r => r := by
  have h85' : i.opc.toNat ≠ 0x85 := UInt8.toNat_ne_of_ne h85 (by decide)
  have h8d' : i.opc.toNat ≠ 0x8d := UInt8.toNat_ne_of_ne h8d (by decide)
  have h95' : i.opc.toNat ≠ 0x95 := UInt8.toNat_ne_of_ne h95 (by decide)
  have hr : ∀ r, State.reg { s with pc := b, frames := F } r = s.reg r := fun _ => rfl
  have ho : operand { s with pc := b, frames := F } i = operand s i := rfl
  unfold exec
  simp only [hr, ho]
  cases hc : opcCls i.opc
  · -- ld
    dsimp only
    congr 2
    omega
  · -- ldx
    simp only [stepWith, bind, Except.bind]
    have hl : ∀ a n, load { s with pc := b, frames := F } a n = load s a n := fun _ _ => rfl
    simp only [hl]
    cases load s (s.reg i.src + i.offSx) (memWidth i.opc) with
    | error f => rfl
    | ok v =>
      simp only [pure, Except.pure, State.advance, State.setReg]
      congr 2
      omega
  · -- st
    simp only [stepWith]
    have hob := storeH_oblivious (s.reg i.dst + i.offSx) (memWidth i.opc) i.immSx s b F
    dsimp only at hob
    rw [hob]
    cases ht : storeH s (s.reg i.dst + i.offSx) (memWidth i.opc) i.immSx with
    | error f => rfl
    | ok t =>
      have hk := congrArg State.pc ((storeH_oblivious _ _ _).keeps ht)
      dsimp only at hk
      simp only [Except.map, State.advance]
      congr 2
      omega
  · -- stx
    simp only [stepWith]
    have hob := storeH_oblivious (s.reg i.dst + i.offSx) (memWidth i.opc) (s.reg i.src) s b F
    dsimp only at hob
    rw [hob]
    cases ht : storeH s (s.reg i.dst + i.offSx) (memWidth i.opc) (s.reg i.src) with
    | error f => rfl
    | ok t =>
      have hk := congrArg State.pc ((storeH_oblivious _ _ _).keeps ht)
      dsimp only at hk
      simp only [Except.map, State.advance]
      congr 2
      omega
  · -- alu32
    dsimp only
    by_cases hop : (i.opc >>> 4).toNat = 0xd
    · simp only [hop, State.advance, State.setReg, ite_true]
      congr 2
      omega
    · simp only [hop, ite_false]
      cases alu32 (i.opc >>> 4).toNat (s.reg i.dst) (operand s i) with
      | none => rfl
      | some v =>
        simp only [State.advance, State.setReg]
        congr 2
        omega
  · -- jmp
    dsimp only
    obtain ⟨hj1, hj2⟩ := hj (Or.inl hc)
    unfold jumpTarget at hj1 hj2
    cases hcd : cond (i.opc >>> 4).toNat (s.reg i.dst) (operand s i)
    · simp only [Bool.false_eq_true, ite_false, State.advance]
      congr 2
      omega
    · simp only [ite_true]
      congr 2
      omega
  · -- jmp32
    dsimp only
    obtain ⟨hj1, hj2⟩ := hj (Or.inr hc)
    unfold jumpTarget at hj1 hj2
    cases hcd : cond (i.opc >>> 4).toNat ((s.reg i.dst).setWidth 32) ((operand s i).setWidth 32)
    · simp only [Bool.false_eq_true, ite_false, State.advance]
      congr 2
      omega
    · simp only [ite_true]
      congr 2
      omega
  · -- alu64
    dsimp only
    cases alu64 (i.opc >>> 4).toNat (s.reg i.dst) (operand s i) with
    | none => rfl
    | some v =>
      simp only [State.advance, State.setReg]
      congr 2
      omega

/-! ## Pieces and links -/

/-- `len` slots of a program, from slot `qs`. -/
structure Piece where
  qs : Nat
  len : Nat
  deriving DecidableEq, Repr

/-- An internal call: `call imm` with `src = 1`. -/
def Insn.isCall (i : Insn) : Bool := i.opc == 0x85 && i.src.val == 1

/-- The slot `t` lies in the piece. -/
def Piece.has (x : Piece) (t : Int) : Bool := decide ((x.qs : Int) ≤ t) && decide (t < x.qs + x.len)

theorem Piece.has_iff {x : Piece} {t : Int} : x.has t = true ↔ (x.qs : Int) ≤ t ∧ t < x.qs + x.len := by
  simp [Piece.has]

/-- The instruction `d` at slot `pc` of the piece `x`: every successor stays in `x` (the
return slot of a call too), it is not a `callx`, and a registered syscall is a memory
syscall. `none` (no instruction) is fine: a run faults there. -/
def slotOk (x : Piece) (pc : Nat) : Option (Insn × Nat) → Bool
  | none => true
  | some (i, _) =>
    if i.opc == 0x95 then true
    else if i.opc == 0x8d then false
    else if i.opc == 0x85 then
      x.has (pc + 1) &&
        (if i.src.val == 0 then
          match syscallOfHash i.imm.toUInt32 with
          | some sc => sc.isMem
          | none => true
        else true)
    else match opcCls i.opc with
      | .ld => x.has (pc + 2)
      | .jmp => x.has (jumpTarget pc i) && (i.opc == 0x05 || x.has (pc + 1))
      | .jmp32 => x.has (jumpTarget pc i) && x.has (pc + 1)
      | _ => x.has (pc + 1)

/-- `slotOk` at every slot of every piece, with the text read through `dec` (`decode q.text`,
or a `TextView`'s `decodeV` for `decide`). -/
def localOk (dec : Nat → Option (Insn × Nat)) (ps : List Piece) : Bool :=
  ps.all fun x => (List.range x.len).all fun k => slotOk x (x.qs + k) (dec (x.qs + k))

theorem localOk_slot {dec : Nat → Option (Insn × Nat)} {ps : List Piece} {x : Piece} {k : Nat}
    (h : localOk dec ps = true) (hx : x ∈ ps) (hk : k < x.len) :
    slotOk x (x.qs + k) (dec (x.qs + k)) = true := by
  simp only [localOk, List.all_eq_true, List.mem_range] at h
  exact h x hx k hk

/-- The slot `o` holds the instruction `d` holds, up to the `imm` of an internal call. -/
def slotMatch : Option (Insn × Nat) → Option (Insn × Nat) → Bool
  | none, _ => true
  | some (i, w), o =>
    if i.isCall then o.map (fun d => ({ d.1 with imm := 0 }, d.2)) == some ({ i with imm := 0 }, w)
    else o == some (i, w)

theorem slotMatch_ord {i : Insn} {w : Nat} {o : Option (Insn × Nat)}
    (h : slotMatch (some (i, w)) o = true) (hc : i.isCall = false) : o = some (i, w) := by
  simp only [slotMatch, hc, Bool.false_eq_true, ite_false, beq_iff_eq] at h
  exact h

theorem slotMatch_call {i : Insn} {w : Nat} {o : Option (Insn × Nat)}
    (h : slotMatch (some (i, w)) o = true) (hc : i.isCall = true) :
    ∃ m, o = some ({ i with imm := m }, w) := by
  simp only [slotMatch, hc, ite_true, beq_iff_eq] at h
  cases o with
  | none => simp at h
  | some d =>
    obtain ⟨j, w'⟩ := d
    simp only [Option.map, Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨hj, rfl⟩ := h
    refine ⟨j.imm, ?_⟩
    cases i; cases j
    simp only [Insn.mk.injEq] at hj
    obtain ⟨h1, h2, h3, h4, -, h6⟩ := hj
    subst h1 h2 h3 h4 h6
    rfl

/-- Slot `site` of `p` is an internal call of slot `t`. -/
def CallsTo (p : Program) (site t : Nat) : Prop :=
  ∃ i w, decode p.text site = some (i, w) ∧ i.isCall = true ∧ (site : Int) + 1 + i.imm.toInt = t

/-- `p` holds the pieces of `q` (see the module doc): `L` pairs each piece of `q` with its
slot in `p`. -/
structure Link (q p : Program) (L : List (Piece × Nat)) : Prop where
  ok : localOk (decode q.text) (L.map Prod.fst) = true
  pos : ∀ x ∈ L, 0 < x.1.len
  slots : ∀ x ∈ L, ∀ k < x.1.len,
    slotMatch (decode q.text (x.1.qs + k)) (decode p.text (x.2 + k)) = true
  calls : ∀ x ∈ L, ∀ k < x.1.len, ∀ i w, decode q.text (x.1.qs + k) = some (i, w) →
    i.isCall = true →
      ∃ y ∈ L, (x.1.qs : Int) + k + 1 + i.imm.toInt = y.1.qs ∧ CallsTo p (x.2 + k) y.2
  inP : ∀ y ∈ L, inProgram p y.2 = true

/-! ## The simulation -/

/-- The slot `a` of `q` lies in a piece, and `b` is the same slot of its copy in `p`. -/
def PcSim (L : List (Piece × Nat)) (a b : Nat) : Prop :=
  ∃ x ∈ L, x.1.qs ≤ a ∧ a < x.1.qs + x.1.len ∧ b + x.1.qs = a + x.2

/-- A frame a call in a piece pushed in `q` (`f`) and in `p` (`g`). -/
def FrameSim (L : List (Piece × Nat)) (f g : Frame) : Prop :=
  g.savedRegs = f.savedRegs ∧ g.savedFp = f.savedFp ∧ PcSim L f.retPc g.retPc

/-- `FrameSim` frame by frame. -/
inductive FramesRel (L : List (Piece × Nat)) : List Frame → List Frame → Prop
  | nil : FramesRel L [] []
  | cons {f g : Frame} {fs gs : List Frame} : FrameSim L f g → FramesRel L fs gs →
      FramesRel L (f :: fs) (g :: gs)

theorem FramesRel.length_eq {L : List (Piece × Nat)} {fs gs : List Frame}
    (h : FramesRel L fs gs) : gs.length = fs.length := by
  induction h with
  | nil => rfl
  | cons _ _ ih => simp [ih]

/-- The frames of `q` and `p`: the same `F0` below, the frames of the calls the run made
in the pieces above. -/
def FramesSim (L : List (Piece × Nat)) (F0 Fq Fp : List Frame) : Prop :=
  ∃ Nq Np, Fq = Nq ++ F0 ∧ Fp = Np ++ F0 ∧ FramesRel L Nq Np

/-- The faults that do not depend on the text: they carry over from `q` to `p`. -/
def TextIndep : Fault → Prop
  | .cuExceeded | .accessViolation | .callDepth | .divideByZero | .syscall => True
  | _ => False

/-- The step of `p` (`r`) that corresponds to the step of `q`: the same state once the
run returns below `F0`, else the same state with its pc and frames moved; the same fault
when it does not depend on the text. -/
def StepSim (L : List (Piece × Nat)) (F0 : List Frame) : Step → Step → Prop
  | .next t, r =>
    (t.frames.length < F0.length → r = .next t) ∧
    (F0.length ≤ t.frames.length → ∃ b F, r = .next { t with pc := b, frames := F } ∧
      PcSim L t.pc b ∧ FramesSim L F0 t.frames F)
  | .fault f, r => TextIndep f → r = .fault f
  | .exit _, _ => False

theorem exec_exit_sim {q p : Program} {L : List (Piece × Nat)} {F0 : List Frame} {s : State}
    {i : Insn} {b : Nat} {F : List Frame} (h95 : i.opc = 0x95) (hF0 : F0 ≠ [])
    (hfr : FramesSim L F0 s.frames F) :
    StepSim L F0 (exec q s i) (exec p { s with pc := b, frames := F } i) := by
  obtain ⟨Nq, Np, hq, hp, hr⟩ := hfr
  have hc : opcCls i.opc = .jmp := by rw [h95]; rfl
  have hn : i.opc.toNat = 0x95 := by rw [h95]; rfl
  unfold exec
  simp only [hc, hn]
  cases hr with
  | nil =>
    simp only [List.nil_append] at hq hp
    subst hp
    obtain ⟨f, rest, hf⟩ := List.exists_cons_of_ne_nil hF0
    rw [hq, hf]
    refine ⟨fun _ => rfl, fun h => ?_⟩
    exfalso
    simp [State.setReg] at h
    omega
  | cons hfg hrel =>
    rename_i f g fs gs
    rw [hq, hp]
    obtain ⟨hsr, hsf, hpc⟩ := hfg
    refine ⟨fun h => ?_, fun _ => ⟨g.retPc, gs ++ F0, ?_, hpc, fs, gs, rfl, rfl, hrel⟩⟩
    · exfalso
      simp [State.setReg] at h
      omega
    · simp only [hsr, hsf, List.cons_append]
      rfl

theorem Insn.isCall_iff {i : Insn} : i.isCall = true ↔ i.opc = 0x85 ∧ i.src.val = 1 := by
  simp [Insn.isCall]

theorem exec_call_sim {q p : Program} {L : List (Piece × Nat)} {F0 : List Frame} {s : State}
    {i : Insn} {m : Int32} {b : Nat} {F : List Frame} {y : Piece × Nat}
    (hc : i.isCall = true) (hret : PcSim L (s.pc + 1) (b + 1)) (hy : y ∈ L) (hpos : 0 < y.1.len)
    (htq : (s.pc : Int) + 1 + i.imm.toInt = y.1.qs) (htp : (b : Int) + 1 + m.toInt = y.2)
    (hin : inProgram p y.2 = true) (hfr : FramesSim L F0 s.frames F) :
    StepSim L F0 (exec q s i) (exec p { s with pc := b, frames := F } { i with imm := m }) := by
  obtain ⟨h85, hsrc⟩ := Insn.isCall_iff.mp hc
  obtain ⟨Nq, Np, hq, hp, hr⟩ := hfr
  have hlen : F.length = s.frames.length := by
    rw [hq, hp, List.length_append, List.length_append, hr.length_eq]
  have hcl : opcCls i.opc = .jmp := by rw [h85]; rfl
  have hn : i.opc.toNat = 0x85 := by rw [h85]; rfl
  have hs0 : ¬ (i.src.val = 0) := by omega
  unfold exec
  simp only [hcl, hn, hs0, ite_false]
  have htq' : ((s.pc : Int) + 1 + i.imm.toInt).toNat = y.1.qs := by omega
  have htp' : ((b : Int) + 1 + m.toInt).toNat = y.2 := by omega
  have h0q : (0 : Int) ≤ (s.pc : Int) + 1 + i.imm.toInt := by omega
  have h0p : (0 : Int) ≤ (b : Int) + 1 + m.toInt := by omega
  have hs1 : decide (i.src.val = 1) = true := by simp [hsrc]
  simp only [htq', htp', h0q, h0p, hin, hs1, decide_true, Bool.true_and, Bool.and_true, ite_true]
  by_cases hinq : inProgram q y.1.qs = true
  · simp only [hinq, ite_true, pushFrame]
    by_cases hd : s.frames.length + 1 = maxCallDepth
    · have hd' : F.length + 1 = maxCallDepth := by rw [hlen]; exact hd
      simp only [hd, hd', ite_true]
      intro _; rfl
    · have hd' : ¬ F.length + 1 = maxCallDepth := by rw [hlen]; exact hd
      simp only [hd, hd', ite_false]
      refine ⟨fun h => ?_, fun _ => ?_⟩
      · exfalso
        simp [State.setReg, hq] at h
        omega
      · refine ⟨y.2, callFrame { s with pc := b, frames := F } :: F, rfl, ?_, ?_⟩
        · exact ⟨y, hy, by dsimp only [State.setReg]; omega, by dsimp only [State.setReg]; omega,
            by dsimp only [State.setReg]; omega⟩
        · refine ⟨callFrame s :: Nq, callFrame { s with pc := b, frames := F } :: Np, ?_, ?_,
            .cons ⟨rfl, rfl, hret⟩ hr⟩
          · simp [State.setReg, hq, callFrame]
          · simp [hp]
  · simp only [hinq, Bool.false_eq_true, ite_false]
    intro h
    exact h.elim

theorem exec_sys_sim {q p : Program} {L : List (Piece × Nat)} {F0 : List Frame} {s : State}
    {i : Insn} {b : Nat} {F : List Frame} (h85 : i.opc = 0x85) (hsrc : i.src.val ≠ 1)
    (hmem : i.src.val = 0 → ∀ sc, syscallOfHash i.imm.toUInt32 = some sc → sc.isMem = true)
    (hnext : PcSim L (s.pc + 1) (b + 1)) (hfr : FramesSim L F0 s.frames F) :
    StepSim L F0 (exec q s i) (exec p { s with pc := b, frames := F } i) := by
  have hcl : opcCls i.opc = .jmp := by rw [h85]; rfl
  have hn : i.opc.toNat = 0x85 := by rw [h85]; rfl
  have hs1 : decide (i.src.val = 1) = false := by simp [hsrc]
  unfold exec
  simp only [hcl, hn, hs1, Bool.false_and, Bool.false_eq_true, ite_false]
  by_cases hs0 : i.src.val = 0
  · simp only [hs0, ite_true]
    cases hsc : syscallOfHash i.imm.toUInt32 with
    | none => intro _; rfl
    | some sc =>
      have hm := hmem hs0 sc hsc
      have hob := Syscall.run_oblivious hm s b F
      dsimp only at hob
      simp only [stepWith]
      rw [hob]
      cases ht : sc.run s with
      | error f => intro _; rfl
      | ok t =>
        have hk := (Syscall.run_oblivious hm).keeps ht
        obtain ⟨Nq, Np, hq, hp, hr⟩ := hfr
        have htf := congrArg State.frames hk
        have htp := congrArg State.pc hk
        dsimp only at htf htp
        refine ⟨fun h => ?_, fun _ => ⟨b + 1, F, ?_, ?_, Nq, Np, ?_, hp, hr⟩⟩
        · exfalso
          dsimp only at h
          rw [htf, hq, List.length_append] at h
          omega
        · simp only [Except.map, State.advance]
        · dsimp only
          rw [htp]; exact hnext
        · dsimp only
          rw [htf, hq]
  · simp only [hs0, ite_false]
    intro _; rfl

theorem exec_ord_next {q : Program} {s t : State} {i : Insn} {w : Nat} {x : Piece}
    (h85 : i.opc ≠ 0x85) (h8d : i.opc ≠ 0x8d) (h95 : i.opc ≠ 0x95)
    (hok : slotOk x s.pc (some (i, w)) = true) (h : exec q s i = .next t) :
    t.frames = s.frames ∧ x.has t.pc = true := by
  have h85' : i.opc.toNat ≠ 0x85 := UInt8.toNat_ne_of_ne h85 (by decide)
  have h8d' : i.opc.toNat ≠ 0x8d := UInt8.toNat_ne_of_ne h8d (by decide)
  have h95' : i.opc.toNat ≠ 0x95 := UInt8.toNat_ne_of_ne h95 (by decide)
  simp only [slotOk, beq_iff_eq, h85, h8d, h95, ite_false] at hok
  unfold exec at h
  cases hc : opcCls i.opc <;> simp only [hc] at hok h
  · -- ld
    cases h; exact ⟨rfl, hok⟩
  · -- ldx
    simp only [stepWith, bind, Except.bind] at h
    cases hl : load s (s.reg i.src + i.offSx) (memWidth i.opc) <;> simp only [hl] at h
    · cases h
    · simp only [pure, Except.pure, State.advance, Step.next.injEq] at h
      subst h; exact ⟨rfl, hok⟩
  · -- st
    simp only [stepWith] at h
    cases hs : storeH s (s.reg i.dst + i.offSx) (memWidth i.opc) i.immSx <;> simp only [hs] at h
    · cases h
    · simp only [State.advance, Step.next.injEq] at h
      subst h
      have hk := (storeH_oblivious _ _ _).keeps hs
      have h1 := congrArg State.pc hk
      have h2 := congrArg State.frames hk
      dsimp only at h1 h2 ⊢
      rw [h1]
      exact ⟨h2, hok⟩
  · -- stx
    simp only [stepWith] at h
    cases hs : storeH s (s.reg i.dst + i.offSx) (memWidth i.opc) (s.reg i.src) <;> simp only [hs] at h
    · cases h
    · simp only [State.advance, Step.next.injEq] at h
      subst h
      have hk := (storeH_oblivious _ _ _).keeps hs
      have h1 := congrArg State.pc hk
      have h2 := congrArg State.frames hk
      dsimp only at h1 h2 ⊢
      rw [h1]
      exact ⟨h2, hok⟩
  · -- alu32
    split at h
    · simp only [State.advance, Step.next.injEq] at h
      subst h; exact ⟨rfl, hok⟩
    · cases ha : alu32 (i.opc >>> 4).toNat (s.reg i.dst) (operand s i) <;> simp only [ha] at h
      · cases h
      · simp only [State.advance, Step.next.injEq] at h
        subst h; exact ⟨rfl, hok⟩
  · -- jmp
    obtain ⟨ht, hf⟩ := Bool.and_eq_true_iff.mp hok
    cases hcd : cond (i.opc >>> 4).toNat (s.reg i.dst) (operand s i) <;>
      simp only [hcd, Bool.false_eq_true, ite_false, ite_true, State.advance, Step.next.injEq] at h
    · subst h
      refine ⟨rfl, ?_⟩
      rcases Bool.or_eq_true_iff.mp hf with h5 | h5
      · rw [beq_iff_eq] at h5
        rw [h5] at hcd
        exact absurd hcd (by simp [cond])
      · exact h5
    · subst h
      refine ⟨rfl, ?_⟩
      rw [Piece.has_iff] at ht ⊢
      unfold jumpTarget at ht
      dsimp only
      omega
  · -- jmp32
    obtain ⟨ht, hf⟩ := Bool.and_eq_true_iff.mp hok
    cases hcd : cond (i.opc >>> 4).toNat ((s.reg i.dst).setWidth 32) ((operand s i).setWidth 32) <;>
      simp only [hcd, Bool.false_eq_true, ite_false, ite_true, State.advance, Step.next.injEq] at h
    · subst h; exact ⟨rfl, hf⟩
    · subst h
      refine ⟨rfl, ?_⟩
      rw [Piece.has_iff] at ht ⊢
      unfold jumpTarget at ht
      dsimp only
      omega
  · -- alu64
    cases ha : alu64 (i.opc >>> 4).toNat (s.reg i.dst) (operand s i) <;> simp only [ha] at h
    · cases h
    · simp only [State.advance, Step.next.injEq] at h
      subst h; exact ⟨rfl, hok⟩

theorem slotOk_85 {x : Piece} {pc : Nat} {i : Insn} {w : Nat} (h : i.opc = 0x85) :
    slotOk x pc (some (i, w)) = (x.has (pc + 1) &&
      (if i.src.val == 0 then
        match syscallOfHash i.imm.toUInt32 with
        | some sc => sc.isMem
        | none => true
      else true)) := by
  simp [slotOk, h]

theorem slotOk_8d {x : Piece} {pc : Nat} {i : Insn} {w : Nat} (h : i.opc = 0x8d) :
    slotOk x pc (some (i, w)) = false := by
  simp [slotOk, h]

theorem slotOk_ord {x : Piece} {pc : Nat} {i : Insn} {w : Nat} (h85 : i.opc ≠ 0x85)
    (h8d : i.opc ≠ 0x8d) (h95 : i.opc ≠ 0x95) :
    slotOk x pc (some (i, w)) = match opcCls i.opc with
      | .ld => x.has (pc + 2)
      | .jmp => x.has (jumpTarget pc i) && (i.opc == 0x05 || x.has (pc + 1))
      | .jmp32 => x.has (jumpTarget pc i) && x.has (pc + 1)
      | _ => x.has (pc + 1) := by
  simp [slotOk, h85, h8d, h95]

/-- One step of `q` in a piece, and the same step of `p` (see `StepSim`). -/
theorem step_sim {q p : Program} {L : List (Piece × Nat)} {F0 : List Frame} (hL : Link q p L)
    (hF0 : F0 ≠ []) {s : State} {b : Nat} {F : List Frame} (hpc : PcSim L s.pc b)
    (hfr : FramesSim L F0 s.frames F) :
    StepSim L F0 (step q s) (step p { s with pc := b, frames := F }) := by
  obtain ⟨x, hx, hlo, hhi, hb⟩ := hpc
  obtain ⟨k, hk⟩ : ∃ k, s.pc = x.1.qs + k := ⟨s.pc - x.1.qs, by omega⟩
  have hkl : k < x.1.len := by omega
  have hbk : b = x.2 + k := by omega
  have hok := localOk_slot hL.ok (List.mem_map_of_mem (f := Prod.fst) hx) hkl
  have hm := hL.slots x hx k hkl
  have hcalls := hL.calls x hx k hkl
  rw [← hk] at hok hm hcalls
  rw [← hbk] at hm
  unfold step
  by_cases hcu : s.cu = 0
  · simp only [hcu, ite_true]
    intro _; rfl
  simp only [hcu, ite_false]
  cases hd : decode q.text s.pc with
  | none =>
    by_cases hsz : q.text.size ≤ 8 * s.pc
    · simp only [hsz, ite_true]
      intro h; exact h.elim
    · simp only [hsz, ite_false]
      intro h; exact h.elim
  | some d =>
    obtain ⟨i, w⟩ := d
    have hsz := decode_some_size hd
    rw [hd] at hok hm
    simp only [hsz, ite_false]
    by_cases hcall : i.isCall = true
    · obtain ⟨m, hdp⟩ := slotMatch_call hm hcall
      obtain ⟨y, hy, htq, j, w', hdj, -, htj⟩ := hcalls i w hd hcall
      rw [← hbk, hdp] at hdj
      simp only [Option.some.injEq, Prod.mk.injEq] at hdj
      obtain ⟨rfl, -⟩ := hdj
      have hszp := decode_some_size hdp
      simp only [hszp, ite_false, hdp]
      obtain ⟨h85, -⟩ := Insn.isCall_iff.mp hcall
      rw [slotOk_85 h85] at hok
      have hret := (Bool.and_eq_true_iff.mp hok).1
      rw [Piece.has_iff] at hret
      obtain ⟨hpos, hinP⟩ := And.intro (hL.pos y hy) (hL.inP y hy)
      exact exec_call_sim (s := { s with cu := s.cu - 1 }) hcall
        ⟨x, hx, by dsimp only; omega, by dsimp only; omega, by dsimp only; omega⟩ hy hpos
        (by dsimp only; omega) (by rw [← htj]; push_cast; omega) hinP hfr
    · have hcf : i.isCall = false := by simpa using hcall
      have hdp := slotMatch_ord hm hcf
      have hszp := decode_some_size hdp
      simp only [hszp, ite_false, hdp]
      by_cases h95 : i.opc = 0x95
      · exact exec_exit_sim h95 hF0 hfr
      by_cases h85 : i.opc = 0x85
      · rw [slotOk_85 h85] at hok
        obtain ⟨hnx, hsys⟩ := Bool.and_eq_true_iff.mp hok
        rw [Piece.has_iff] at hnx
        have hsrc : i.src.val ≠ 1 := fun h => hcall (Insn.isCall_iff.mpr ⟨h85, h⟩)
        refine exec_sys_sim (s := { s with cu := s.cu - 1 }) h85 hsrc ?_
          ⟨x, hx, by dsimp only; omega, by dsimp only; omega, by dsimp only; omega⟩ hfr
        intro h0 sc hsc
        simpa [h0, hsc] using hsys
      by_cases h8d : i.opc = 0x8d
      · rw [slotOk_8d h8d] at hok
        exact absurd hok (by decide)
      have hok' := hok
      rw [slotOk_ord h85 h8d h95] at hok
      have hj : opcCls i.opc = .jmp ∨ opcCls i.opc = .jmp32 →
          0 ≤ jumpTarget ({ s with cu := s.cu - 1 } : State).pc i ∧ 0 ≤ jumpTarget b i := by
        intro hc
        have ht : x.1.has (jumpTarget s.pc i) = true := by
          rcases hc with hc | hc <;> rw [hc] at hok <;> exact (Bool.and_eq_true_iff.mp hok).1
        rw [Piece.has_iff] at ht
        unfold jumpTarget at ht ⊢
        dsimp only
        omega
      rw [exec_ord (q := q) { s with cu := s.cu - 1 } i b F h85 h8d h95 hj]
      cases he : exec q { s with cu := s.cu - 1 } i with
      | next t =>
        obtain ⟨htf, hth⟩ := exec_ord_next (s := { s with cu := s.cu - 1 }) h85 h8d h95 hok' he
        dsimp only at htf
        rw [Piece.has_iff] at hth
        obtain ⟨Nq, Np, hq, hp, hr⟩ := hfr
        refine ⟨fun h => ?_, fun _ => ⟨_, F, rfl, ⟨x, hx, by omega, by omega, by dsimp only; omega⟩,
          Nq, Np, by rw [htf, hq], hp, hr⟩⟩
        exfalso
        rw [htf, hq, List.length_append] at h
        omega
      | exit u =>
        have := (exec_exit he).1
        obtain ⟨Nq, Np, hq, hp, hr⟩ := hfr
        dsimp only at this
        rw [hq] at this
        exact absurd (List.append_eq_nil_iff.mp this).2 hF0
      | fault f => intro _; rfl

theorem FramesSim.length_eq {L : List (Piece × Nat)} {F0 Fq Fp : List Frame}
    (h : FramesSim L F0 Fq Fp) : Fp.length = Fq.length := by
  obtain ⟨Nq, Np, hq, hp, hr⟩ := h
  rw [hq, hp, List.length_append, List.length_append, hr.length_eq]

/-- A run of `q` from a piece that returns below `F0`, or faults without reading the text, does
the same in `p`. -/
theorem runDepth_sim {q p : Program} {L : List (Piece × Nat)} {F0 : List Frame}
    (hL : Link q p L) (hF0 : F0 ≠ []) :
    ∀ (n : Nat) {s : State} {b : Nat} {F : List Frame}, PcSim L s.pc b →
      FramesSim L F0 s.frames F →
      (∀ u, runDepth q F0.length n s = .exit u →
        runDepth p F0.length n { s with pc := b, frames := F } = .exit u) ∧
      (∀ f, runDepth q F0.length n s = .fault f → TextIndep f →
        runDepth p F0.length n { s with pc := b, frames := F } = .fault f)
  | 0, _, _, _, _, _ => by simp [runDepth]
  | n + 1, s, b, F, hpc, hfr => by
    have hst := step_sim hL hF0 hpc hfr
    simp only [runDepth]
    cases hq : step q s with
    | next t =>
      rw [hq] at hst
      obtain ⟨h1, h2⟩ := hst
      by_cases hlt : t.frames.length < F0.length
      · rw [h1 hlt]
        simp only [hlt, ite_true]
        exact ⟨fun _ h => h, fun _ h => (by cases h)⟩
      · obtain ⟨b', F', hr, hpc', hfr'⟩ := h2 (by omega)
        rw [hr]
        have hl : ¬ ({ t with pc := b', frames := F' } : State).frames.length < F0.length := by
          dsimp only; rw [hfr'.length_eq]; exact hlt
        simp only [hlt, hl, ite_false]
        exact runDepth_sim hL hF0 n hpc' hfr'
    | exit u => rw [hq] at hst; exact hst.elim
    | fault f =>
      rw [hq] at hst
      refine ⟨fun _ h => ?_, fun g h hg => ?_⟩
      · cases h
      · cases h
        rw [hst hg]

/-! ## Moving the judgements -/

/-- The spec does not read the entry state's pc: the entry slot is all that differs between
an entry of `q` and one of `p`. `fun _ _ => ⟨Iff.rfl, fun _ => Iff.rfl, rfl, rfl⟩` proves it
for a spec that never mentions `pc`. -/
def Spec.PcFree (sp : Spec) : Prop :=
  ∀ s a, (sp.pre { s with pc := a } ↔ sp.pre s) ∧
    (∀ t, sp.post { s with pc := a } t ↔ sp.post s t) ∧
    sp.writes { s with pc := a } = sp.writes s ∧ sp.cuBound { s with pc := a } = sp.cuBound s

theorem PcSim.entry {L : List (Piece × Nat)} {x : Piece × Nat} (hx : x ∈ L) (hpos : 0 < x.1.len) :
    PcSim L x.1.qs x.2 :=
  ⟨x, hx, Nat.le_refl _, by omega, by omega⟩

theorem FramesSim.refl (L : List (Piece × Nat)) (F0 : List Frame) : FramesSim L F0 F0 F0 :=
  ⟨[], [], rfl, rfl, .nil⟩

theorem State.with_pc_self {s : State} {a : Nat} (h : s.pc = a) :
    ({ s with pc := a } : State) = s := by
  cases s; simp only at h; subst h; rfl

/-- A run of `q` from the start of a piece that faults without reading the text (`TextIndep`)
faults the same way from the start of its copy in `p`. -/
theorem runRet_reloc {q p : Program} {L : List (Piece × Nat)} {x : Piece × Nat}
    (hL : Link q p L) (hx : x ∈ L) {s : State} (hpc : s.pc = x.1.qs) (hne : s.frames ≠ [])
    {n : Nat} {f : Fault} (h : runRet q n s = .fault f) (hf : TextIndep f) :
    runRet p n { s with pc := x.2 } = .fault f := by
  have := (runDepth_sim hL hne n (s := s) (b := x.2) (F := s.frames)
    (by rw [hpc]; exact PcSim.entry hx (hL.pos x hx)) (FramesSim.refl L s.frames)).2 f h hf
  exact this

/-- `Satisfies` moves from the start of a piece of `q` to the start of its copy in `p`. -/
theorem Satisfies.reloc {q p : Program} {L : List (Piece × Nat)} {x : Piece × Nat}
    (hL : Link q p L) (hx : x ∈ L) {sp : Spec} (hfree : sp.PcFree)
    (h : Satisfies q x.1.qs sp) : Satisfies p x.2 sp := by
  intro s hpre hpc hne hcu
  have hf := hfree s x.1.qs
  obtain ⟨n, u, hrun, hpost, habi, hb⟩ :=
    h { s with pc := x.1.qs } (hf.1.mpr hpre) rfl hne (by rw [hf.2.2.2]; exact hcu)
  have hsim := (runDepth_sim hL hne n (s := { s with pc := x.1.qs }) (b := x.2) (F := s.frames)
    (PcSim.entry hx (hL.pos x hx)) (FramesSim.refl L s.frames)).1 u hrun
  have hs : ({ ({ s with pc := x.1.qs } : State) with pc := x.2, frames := s.frames } : State) = s :=
    State.with_pc_self hpc
  rw [hs] at hsim
  refine ⟨n, u, hsim, (hf.2.1 u).mp hpost, ?_, ?_⟩
  · rw [← hf.2.2.1]; exact habi
  · rw [← hf.2.2.2]; exact hb

/-- `Verified` moves from the start of a piece of `q` to the start of its copy in `p`. -/
theorem Verified.reloc {q p : Program} {L : List (Piece × Nat)} {x : Piece × Nat}
    (hL : Link q p L) (hx : x ∈ L) {sp : Spec} (hfree : sp.PcFree)
    (h : Verified q x.1.qs sp) : Verified p x.2 sp := by
  refine ⟨h.sat.reloc hL hx hfree, ?_, h.cuIndep⟩
  obtain ⟨s, hce, -, hpre, hcu⟩ := h.feasible
  have hf := hfree s x.2
  exact ⟨{ s with pc := x.2 }, hce, rfl, hf.1.mpr hpre, by rw [hf.2.2.2]; exact hcu⟩

/-- The fault a step ends with (`none` for a step that continues or exits). -/
def Step.faultOf : Step → Option Fault
  | .fault f => some f
  | _ => none

theorem Step.eq_fault {r : Step} {f : Fault} (h : r.faultOf = some f) : r = .fault f := by
  cases r <;> simp_all [Step.faultOf]

end Sbpf
