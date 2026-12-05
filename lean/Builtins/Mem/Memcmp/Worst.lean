import Builtins.Mem.Memcmp.Annot

/-!
# `memcmp`: exact cost of the worst inputs (for the no-vacuity checks)

`memcmpCost n` (`Annot.lean`) is the bound of `memcmpSpec`. This file sets up the proofs
that the bytecode reaches it on every inline path class: for `1 ≤ n ≤ 32`, a concrete worst
input uses exactly `memcmpCost n` CUs (`memcmpCuWorstSpec`). The proofs themselves are in
`Memcmp/WorstByte.lean`, `Memcmp/WorstWord.lean` (and the same for `bcmp`), and
`Memcmp.lean` refutes the bound one lower from them.

## The worst input

`a = 0x300000000`, `b = 0x300000040` (both in the heap, disjoint for `n ≤ 64`), memory zero
except `a[d] = 1` (`memcmpWorstMem d`): the ranges are equal up to the first difference at
`d`. A run of the Lean model over every `d < n` (and equal ranges) for each `n ≤ 32` shows
that the longest run is at
* `d = n - 1` for `1 ≤ n < 8` (the last byte: `7 + 9 (n - 1) + 12 = 10 + 9 n`; equal
  ranges take one CU less, `9 + 9 n`);
* `d = 8 (n / 8) - 1` for `8 ≤ n ≤ 32`, the last byte of the last word the word loop
  compares: every word but the last is equal (55 each), the last differs (49 + 3) and the
  byte loop finds the difference at its eighth byte (`9 · 7 + 12`), `77 + 55 (n / 8)` in
  all. The tail bytes `n % 8` are never read. A difference in a tail byte costs at most
  `5 + 55 (n / 8) + 4 + 9 · 7`, five less.

Both equal `memcmpCost n`. For `8 ≤ n ≤ 32` the input depends only on `n / 8`, so one proof
covers each class `8k ≤ n ≤ 8k + 7` (`memcmpCuWorstSpec lo hi d` takes any `n` in
`[lo, hi]`); for `n < 8` there is one proof per `n`.

## The proof

`vcgen_tac` alone would run each path from the entry to the `exit` with a fuel of about 300
instructions, and unfolding `wpStep` costs time linear in the fuel at every step, so the
longest path (297 CUs) does not fit in the memory budget. `memcmpWorstAnnot d` cuts the
paths at the two loop heads of `memcmpAnnot`, with a fuel of 56 (the longest path between
cuts, a whole word iteration, is 55), and invariants that pin the state: `a`, `b`, `n` and
the memory unchanged, and the CUs spent so far as a function of `i = r0`
(`5 + 55 (i / 8)` at the word loop, `memcmpSpentB d i` at the byte loop). At each cut
`CutVC.of_vals` splits on the value of `i` (a few literals), so every path runs on a
concrete state (`memcmp_worst_case`): only the CU meter and the length `n` within its class
stay symbolic.
-/

namespace Sbpf

/-- `CutVC` from a case split on a value `f s` of the cut state: `hcov` lists the values
the invariant allows (`vs`), and `h` proves the obligation for each one. With a short
literal list, each case has a concrete state. -/
theorem CutVC.of_vals {p : Program} {entry : Nat} {sp : Spec} {a : Annot p} {j : Nat}
    (f : State → Nat) (vs : List Nat)
    (hcov : ∀ s0 s, sp.pre s0 → a.invAt j s0 (cutState s0 s j) → f s ∈ vs)
    (h : ∀ v ∈ vs, CutVCIf p entry sp a j fun _ s => f s = v) : CutVC p entry sp a j :=
  fun s0 hpre hpc s hinv => h _ (hcov s0 s hpre hinv) s0 hpre hpc s hinv rfl

end Sbpf

namespace Builtins.Mem

open Sbpf

/-- The worst input's memory: zero, except `a[d] = 1` for `a = 0x300000000`. -/
def memcmpWorstMem (d : Nat) : Mem := fun x =>
  if x = 0x300000000 + BitVec.ofNat 64 d then 1 else 0

/-- From the worst input with the first difference at `d` and `lo ≤ n ≤ hi`, the run
takes exactly `memcmpCost n` CUs. -/
def memcmpCuWorstSpec (lo hi d : Nat) : Spec where
  pre s := memcmpSpec.pre s ∧ s.regs 1 = 0x300000000 ∧ s.regs 2 = 0x300000040 ∧
    lo ≤ (s.regs 3).toNat ∧ (s.regs 3).toNat ≤ hi ∧ s.mem = memcmpWorstMem d ∧ 2 ^ 64 ≤ s.cu
  post s s' := s'.cu + memcmpCost (s.regs 3).toNat = s.cu
  writes := memcmpSpec.writes
  cuBound := memcmpSpec.cuBound

/-- The CUs spent from the entry to the byte loop's head with `i = r0`: for `d ≥ 7`, the
`d / 8` equal words, the differing word and the jump to the bytes (`5 + 55 (d / 8) + 52`),
then 9 per equal byte; for `d < 7`, the entry (7) and 9 per equal byte. -/
def memcmpSpentB (d i : Nat) : Nat :=
  (if 7 ≤ d then 50 + 55 * (d / 8) else 0) + 7 + 9 * (i - 8 * (d / 8))

/-- The cut points of `memcmpAnnot`, with invariants that pin the worst input's state
and the CUs spent, and variants the CUs left. -/
def memcmpWorstAnnot (d e : Nat) : Annot Builtins.Generated.program where
  cuts := [e + 11, e + 65]
  fuel := 56
  inv j := if j = e + 11 then some fun s0 s =>
      s.regs 1 = 0x300000000 ∧ s.regs 2 = 0x300000040 ∧ s.regs 3 = s0.regs 3 ∧
      s.mem = memcmpWorstMem d ∧ (s.regs 0).toNat % 8 = 0 ∧ (s.regs 0).toNat ≤ 8 * (d / 8) ∧
      (s.regs 0).toNat + 8 ≤ (s0.regs 3).toNat ∧ s.cu + 5 + 55 * ((s.regs 0).toNat / 8) = s0.cu
    else if j = e + 65 then some fun s0 s =>
      s.regs 1 = 0x300000000 ∧ s.regs 2 = 0x300000040 ∧ s.regs 3 = s0.regs 3 ∧
      s.mem = memcmpWorstMem d ∧ s.regs 7 = 0 ∧ 8 * (d / 8) ≤ (s.regs 0).toNat ∧
      (s.regs 0).toNat ≤ d ∧ s.cu + memcmpSpentB d (s.regs 0).toNat = s0.cu
    else none
  variant j := if j = e + 11 then some fun s0 s =>
      memcmpCost (s0.regs 3).toNat - (5 + 55 * ((s.regs 0).toNat / 8))
    else if j = e + 65 then some fun s0 s =>
      memcmpCost (s0.regs 3).toNat - memcmpSpentB d (s.regs 0).toNat
    else none

/-! ### The proof scripts

Hypotheses are taken apart with projections (`hpre.2.1`) rather than `obtain` while the
goal is an unexecuted `wpStep`: `cases` on such a goal exceeds `maxRecDepth`. For the same
reason the case split of a cut point is done on the `CutVCIf` goals, before they are
unfolded. -/

/-- The entry obligation of `memcmpCuWorstSpec` with `memcmpWorstAnnot`. -/
syntax (name := memcmpWorstEntry) "memcmp_worst_entry" : tactic
/-- A cut point's `CutVC`, reduced by `CutVC.of_vals` to one `CutVCIf` goal per listed
value of `i = r0` (each `fun _ s => (s.regs 0).toNat = v`, in the order of the list). -/
syntax (name := memcmpWorstCover) "memcmp_worst_cover" " [" num,* "]" : tactic
/-- One of those `CutVCIf` goals: every path from the cut point with that `i`. -/
syntax (name := memcmpWorstCase) "memcmp_worst_case" : tactic

macro_rules
  | `(tactic| memcmp_worst_entry) => `(tactic| (
    intro s0 hpre hpc
    have h1 := hpre.2.1
    have h2 := hpre.2.2.1
    have hm := hpre.2.2.2.2.2.1
    vc_run [memcmpCuWorstSpec, memcmpWorstAnnot, memcmpSpec, memcmpCost, memcmpWorstMem, memcmpSpentB,
      h1, h2, hm, V3, Readable, StackOk, SlotFree, readLE_one]
    obtain ⟨⟨⟨len, hlen, hreg⟩, hra, hrb, ⟨hs1, hs2, hs3⟩, hsa, hsb⟩, hlo, hhi, hcu⟩ := hpre
    rw [hreg, accOk_v3Regions] at hra hrb
    all_goals vcgen_split
    all_goals vcgen_destruct
    all_goals vcgen_canon
    all_goals first | vcgen_solve | (simp [mmStackStart]; omega)))
  | `(tactic| memcmp_worst_cover [$vs,*]) => `(tactic| (
    refine @CutVC.of_vals _ _ _ _ _ (fun s => (s.regs 0).toNat) [$vs,*] ?_ ?_
    · intro s0 s hpre h
      simp [Annot.invAt, memcmpWorstAnnot, Sbpf.reduceClosedGetD, cutState] at h
      simp only [memcmpCuWorstSpec] at hpre
      simp only [List.mem_cons, List.not_mem_nil]
      omega
    intro v hv
    repeat (obtain hvv | hv := List.mem_cons.mp hv; subst hvv; rotate_left)
    · simp at hv))
  | `(tactic| memcmp_worst_case) => `(tactic| (
    intro s0 hpre hpc s hinv hv
    simp [Annot.invAt, memcmpWorstAnnot, Sbpf.reduceClosedGetD, cutState] at hinv
    have h1 := hinv.1
    have h2 := hinv.2.1
    have h3 := hinv.2.2.1
    have hm := hinv.2.2.2.1
    -- `r7 = 0` at the byte loop only.
    have h7 : s.regs 7 = 0 ∨ True := by first | exact Or.inl hinv.2.2.2.2.1 | exact Or.inr trivial
    have h0 : s.regs 0 = BitVec.ofNat 64 (s.regs 0).toNat := by simp
    rw [hv] at h0
    vc_run [memcmpCuWorstSpec, memcmpWorstAnnot, memcmpSpec, memcmpCost, memcmpWorstMem, memcmpSpentB,
      h0, h1, h2, h3, hm, h7, V3, Readable, StackOk, SlotFree, readLE_one]
    obtain ⟨⟨⟨len, hlen, hreg⟩, hra, hrb, -, -, -⟩, -, -, hlo, hhi, -, hcu⟩ := hpre
    rw [hreg, accOk_v3Regions] at hra hrb
    all_goals vcgen_split
    all_goals vcgen_destruct
    all_goals vcgen_canon
    all_goals first | vcgen_solve | (simp [mmStackStart]; omega)))

/-- `memcmp_worst name "fn" lo hi d [w…] [b…]` declares `name : Satisfies … (memcmpCuWorstSpec
lo hi d)` at the entry of `fn` (`"memcmp"` or `"bcmp"`). `[w…]` and `[b…]` are the values
of `i` at the word and byte loop heads. The obligations are theorems of their own, so that
the memory of one is freed before the next: `name_entry`; `name_word<w>` for each word
loop case (the largest, up to 55 instructions each) and `name_word` joining them;
`name_byte`, all byte loop cases (at most 12 instructions each). -/
syntax (name := memcmpWorst) "memcmp_worst " ident str num num num " [" num,* "]" " [" num,* "]" : command

macro_rules
  | `(memcmp_worst $nm $f $lo $hi $d [$ws,*] [$bs,*]) => do
    let ne := Lean.mkIdentFrom nm (nm.getId.appendAfter "_entry")
    let nw := Lean.mkIdentFrom nm (nm.getId.appendAfter "_word")
    let nb := Lean.mkIdentFrom nm (nm.getId.appendAfter "_byte")
    let nws := ws.getElems.map fun w => Lean.mkIdentFrom nm (nm.getId.appendAfter s!"_word{w.getNat}")
    let mut cmds : Array Lean.Syntax := #[]
    cmds := cmds.push (← `(
      -- About 55k heartbeats (Lean 4.36); the cap leaves 4x headroom.
      set_option maxHeartbeats 250000 in
      theorem $ne:ident : EntryVC Builtins.Generated.program ((Builtins.Generated.entry $f).getD 0)
          (memcmpCuWorstSpec $lo $hi $d) (memcmpWorstAnnot $d ((Builtins.Generated.entry $f).getD 0)) := by
        memcmp_worst_entry))
    for (w, n) in ws.getElems.zip nws do
      cmds := cmds.push (← `(
        -- At most 500k heartbeats (Lean 4.36); the cap leaves 4x headroom.
        set_option maxHeartbeats 2000000 in
        theorem $n:ident : CutVCIf Builtins.Generated.program ((Builtins.Generated.entry $f).getD 0)
            (memcmpCuWorstSpec $lo $hi $d) (memcmpWorstAnnot $d ((Builtins.Generated.entry $f).getD 0))
            ((Builtins.Generated.entry $f).getD 0 + 11) fun _ s => (s.regs 0).toNat = $w := by
          memcmp_worst_case))
    let exacts ← nws.mapM fun n => `(tactic| exact @$n)
    cmds := cmds.push (← `(
      theorem $nw:ident : CutVC Builtins.Generated.program ((Builtins.Generated.entry $f).getD 0)
          (memcmpCuWorstSpec $lo $hi $d) (memcmpWorstAnnot $d ((Builtins.Generated.entry $f).getD 0))
          ((Builtins.Generated.entry $f).getD 0 + 11) := by
        memcmp_worst_cover [$ws,*]
        $[$exacts]*))
    cmds := cmds.push (← `(
      -- At most 280k heartbeats (Lean 4.36); the cap leaves 4x headroom.
      set_option maxHeartbeats 1200000 in
      theorem $nb:ident : CutVC Builtins.Generated.program ((Builtins.Generated.entry $f).getD 0)
          (memcmpCuWorstSpec $lo $hi $d) (memcmpWorstAnnot $d ((Builtins.Generated.entry $f).getD 0))
          ((Builtins.Generated.entry $f).getD 0 + 65) := by
        memcmp_worst_cover [$bs,*]
        all_goals memcmp_worst_case))
    cmds := cmds.push (← `(
      /-- The worst input with the first difference at `d` uses exactly `memcmpCost n` CUs. -/
      theorem $nm:ident : Satisfies Builtins.Generated.program ((Builtins.Generated.entry $f).getD 0)
          (memcmpCuWorstSpec $lo $hi $d) :=
        vcgen_sound_split (by simp only [CutsAnnotated, memcmpWorstAnnot]; decide) @$ne ⟨@$nw, @$nb⟩))
    return Lean.mkNullNode cmds

end Builtins.Mem
