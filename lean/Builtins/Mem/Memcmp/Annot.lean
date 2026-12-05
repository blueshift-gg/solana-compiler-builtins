import Builtins.Mem.Common
import Builtins.VcSplit

/-!
# `memcmp` (`src/mem/memcmp.rs`): spec, annotation and proof scripts

## CFG (83 slots from the entry `e`; `bcmp` has the same body at its own entry)

```
e+0      if r3 > 32 goto e+75                    -- syscall path
e+1..3   r5 = 8; r0 = 0; if r5 > r3 goto e+60    -- n < 8: straight to the bytes
e+4      goto e+11
e+5..10  r5 = r0 + 8; r6 = r0 + 16; r0 = r5;     -- next word (i += 8)
         if r6 > r3 goto e+60                    -- i + 8 > n: to the bytes
e+11     ── cut W: word loop ──
e+11..58 load b[i..i+8) and a[i..i+8) byte by byte, assemble two words (`wordAt`)
e+59     if r6 == r5 goto e+5                    -- equal words: next word
e+60     r7 = 0; if r0 >= r3 goto e+81; goto e+65
e+63     r0 += 1; if r0 >= r3 goto e+81
e+65     ── cut B: byte loop ──
e+65..71 r4 = r1 + r0; r5 = r2 + r0; w5 = b[i]; w6 = a[i]; if r6 == r5 goto e+63
e+72..74 r6 -= r5; r7 = r6; goto e+81           -- the difference a[i] - b[i]
e+75..80 *(u32 *)(r10 - 4) = 0; r4 = r10 - 4; call sol_memcmp_; w7 = *(u32 *)(r10 - 4)
e+81     r0 = r7; exit
```

## Invariants (`memcmpAnnot`), with `fd = firstDiff mem a b n` on the entry memory

* W (`e + 11`): `r1, r2, r3` and memory unchanged, `i + 8 ≤ n ≤ 32`, `i ≤ fd`
  (`i = r0`, the first `i` bytes are equal: `prefixEq_iff_le_firstDiff`).
* B (`e + 65`): the same, with `i < n` instead of `i + 8 ≤ n`, and `r7 = 0`.

The word compare goes through `word_step`, the byte compare through `byte_step`;
the result `a[fd] - b[fd]` or 0 is `memcmpResult` by `memcmpResult_eq`. The
syscall path stores 0 at `r10 - 4` before the call, so the spec requires the inputs
to miss that slot (`SlotFree`); the syscall's `i32`, read back zero-extended, is the
same value.

## CU bound

Variants are the CUs still needed (the VC generator's potentials):
* B: `9 (fd - i) + (fd < n ? 12 : 2)`: each equal byte costs 9 (7 + `r0 += 1` and
  its test), the differing byte 12 (7 + 3 + `r0 = r7; exit`), the end of the
  range 2 (`r0 = r7; exit` after the last test).
* W: `55 ((n - i) / 8) + 72`: an equal word costs 55 (49 + 6); a differing one
  49 + 3 + at most `9 · 7 + 12` in the byte loop (the difference is within the 8
  bytes), which is the worst exit and gives the `+ 72` beyond the 55 per word left.

From the entry: `n > 32`: 9 instructions + `memOpCost n = max(10, n / 250)`;
`n = 0`: 8; `1 ≤ n < 8`: `7 + 9 (n - 1) + 12 = 10 + 9 n` (a difference in the last
byte); `8 ≤ n ≤ 32`: `5 + 55 (n / 8) + 72 = 77 + 55 (n / 8)` (a difference in the
last byte of the last word; that costs more than equal ranges, whose tail bytes cost
at most `5 + 9 · 7`). Each case is attained, by every `n`: `Memcmp/Worst.lean` proves
the exact cost of the worst inputs, and "No vacuity" in `Memcmp.lean` refutes the bound
one lower at each `n` from the run.
-/

namespace Builtins.Mem

open Sbpf

/-- Stack frame pointer usable for the 4-byte result slot at `r10 - 4`. -/
def StackOk (s : State) : Prop :=
  0x200000000 + 4096 ≤ (s.regs 10).toNat ∧ (s.regs 10).toNat ≤ 0x200040000 ∧ (s.regs 10).toNat % 4 = 0

/-- `[a, a + n)` misses the result slot `[r10 - 4, r10)` the syscall path uses (it is in
the callee's own frame, so no caller's buffer is there). -/
def SlotFree (s : State) (a : BitVec 64) (n : Nat) : Prop :=
  n = 0 ∨ a.toNat + n ≤ (s.regs 10).toNat - 4 ∨ (s.regs 10).toNat ≤ a.toNat

def memcmpCost (n : Nat) : Nat :=
  if 32 < n then 9 + memOpCost n else if n = 0 then 8 else if n < 8 then 10 + 9 * n else 77 + 55 * (n / 8)

def memcmpSpec : Spec where
  pre s := V3 s ∧ Readable s (s.regs 1) (s.regs 3).toNat ∧ Readable s (s.regs 2) (s.regs 3).toNat ∧ StackOk s ∧
    SlotFree s (s.regs 1) (s.regs 3).toNat ∧ SlotFree s (s.regs 2) (s.regs 3).toNat
  post s s' := (s'.regs 0).setWidth 32 = BitVec.ofInt 32 (memcmpResult s.mem (s.regs 1) (s.regs 2) (s.regs 3).toNat)
  writes _ _ := False
  cuBound s := memcmpCost (s.regs 3).toNat

/-- Cut points: the word compare at `e + 11`, the byte compare at `e + 65`. -/
def memcmpAnnot (e : Nat) : Annot Builtins.Generated.program where
  cuts := [e + 11, e + 65]
  inv j := if j = e + 11 then some fun s0 s =>
      s.regs 1 = s0.regs 1 ∧ s.regs 2 = s0.regs 2 ∧ s.regs 3 = s0.regs 3 ∧ s.mem = s0.mem ∧
      (s.regs 0).toNat + 8 ≤ (s0.regs 3).toNat ∧ (s0.regs 3).toNat ≤ 32 ∧
      (s.regs 0).toNat ≤ firstDiff s0.mem (s0.regs 1) (s0.regs 2) (s0.regs 3).toNat
    else if j = e + 65 then some fun s0 s =>
      s.regs 1 = s0.regs 1 ∧ s.regs 2 = s0.regs 2 ∧ s.regs 3 = s0.regs 3 ∧ s.mem = s0.mem ∧
      s.regs 7 = 0 ∧ (s.regs 0).toNat < (s0.regs 3).toNat ∧ (s0.regs 3).toNat ≤ 32 ∧
      (s.regs 0).toNat ≤ firstDiff s0.mem (s0.regs 1) (s0.regs 2) (s0.regs 3).toNat
    else none
  variant j := if j = e + 11 then some fun s0 s =>
      55 * (((s0.regs 3).toNat - (s.regs 0).toNat) / 8) + 72
    else if j = e + 65 then some fun s0 s =>
      let fd := firstDiff s0.mem (s0.regs 1) (s0.regs 2) (s0.regs 3).toNat
      9 * (fd - (s.regs 0).toNat) + (if fd < (s0.regs 3).toNat then 12 else 2)
    else none

/-! ### The proof

`memcmp_tac e` proves `memcmpSpec` for the `memcmp` body at entry slot `e` (a closed term
such as `(Generated.entry "memcmp").getD 0`, which `reduceClosedGetD` evaluates; no slot
literal). `memcmp` and `bcmp` share it: their bodies are byte-identical (checked in
`Bcmp.lean`), and every jump is relative. It proves the three obligations in one theorem,
which takes about 5 GB to elaborate, so `memcmp_sat` and `bcmp_sat_memcmp` prove them one
by one instead (`vcgen_sound_split`), with the same scripts (`memcmp_entry_tac`,
`memcmp_word_tac`, `memcmp_byte_tac`) on the goals `memcmp_run` leaves. The word loop's
obligation, the largest, is split once more, on whether the two words are equal
(`WordsEq`, `CutVC.of_cases`), and each half is a module of its own (`Memcmp/WordEq.lean`,
`Memcmp/WordNe.lean`, and the same for `bcmp`). -/

/-- The entry: the syscall path, and the inline paths to the two loops. -/
syntax (name := memcmpEntryTac) "memcmp_entry_tac" : tactic
/-- The word loop (`case`: the obligation is a `CutVCIf` on `WordsEq` or its negation). -/
syntax (name := memcmpWordTac) "memcmp_word_tac" (&" case")? : tactic
/-- The byte loop. -/
syntax (name := memcmpByteTac) "memcmp_byte_tac" : tactic
/-- `vc_run` with the definitions the `memcmp` obligations unfold. -/
syntax (name := memcmpRun) "memcmp_run" (" [" Lean.Parser.Tactic.simpArg,* "]")? : tactic
/-- All three obligations in one theorem (`vcgen_unfold` and the scripts). Not used by the
proofs, which take about 5 GB this way (see above). -/
syntax (name := memcmpTac) "memcmp_tac" term:max (" [" Lean.Parser.Tactic.simpArg,* "]")? : tactic

macro_rules
  | `(tactic| memcmp_entry_tac) => `(tactic| (
    rename_i s0 hpre _
    obtain ⟨⟨len, hlen, hreg⟩, hra, hrb, ⟨hs1, hs2, hs3⟩, hsa, hsb⟩ := hpre
    have hfd := firstDiff_le s0.mem (s0.regs 1) (s0.regs 2) (s0.regs 3).toNat
    have hA := (s0.regs 1).isLt
    have hB := (s0.regs 2).isLt
    rw [hreg, accOk_v3Regions] at hra hrb
    have hres : memcmpResult (writeLE s0.mem (s0.regs 10 + 18446744073709551612#64) 4 0#64)
        (s0.regs 1) (s0.regs 2) (s0.regs 3).toNat =
        memcmpResult s0.mem (s0.regs 1) (s0.regs 2) (s0.regs 3).toNat := by
      apply memcmpResult_writeLE <;> (try simp only [toNat_add', BitVec.toNat_ofNat]) <;> omega
    have htr : translate s0.regions true (s0.regs 10 + 18446744073709551612#64) 4 =
        .ok { start := mmStackStart, len := maxCallDepth * stackFrameSize, writable := true } := by
      rw [hreg]; apply translate_v3_stack <;> (try simp only [toNat_add', BitVec.toNat_ofNat]) <;> omega
    simp only [hres, htr, Except.ok.injEq, exists_eq_left', setWidth32_ofInt64]
    all_goals vcgen_split
    all_goals vcgen_destruct
    all_goals vcgen_canon
    all_goals first | vcgen_solve | (simp [mmStackStart]; omega)))
  | `(tactic| memcmp_word_tac $[case%$c]?) => do
    -- With `case`, `simp` leaves the case hypothesis `hQ` before the invariant (it
    -- moves the hypotheses it rewrites to the end), and one side of `word_step`
    -- contradicts it.
    let ren ← if c.isSome then `(tactic| rename_i s0 hpre _ s hQ hinv)
      else `(tactic| rename_i s0 hpre _ s hinv)
    let close ← if c.isSome then `(tactic| all_goals try first | exact absurd hQ hw | exact absurd hw hQ)
      else `(tactic| skip)
    `(tactic| (
    $ren
    obtain ⟨⟨len, hlen, hreg⟩, hra, hrb, -, -, -⟩ := hpre
    obtain ⟨h1, h2, h3, hm, hi, hn, hfd⟩ := hinv
    have hle := firstDiff_le s0.mem (s0.regs 1) (s0.regs 2) (s0.regs 3).toNat
    have hA := (s0.regs 1).isLt
    have hB := (s0.regs 2).isLt
    have hI := (s.regs 0).isLt
    rw [hreg, accOk_v3Regions] at hra hrb
    simp only [h1, h2, h3, hm, hreg, memcmpResult_eq]
    rcases word_step s0.mem (s0.regs 1) (s0.regs 2) (s.regs 0) _ hi hfd with ⟨hw, hfd8⟩ | ⟨hw, hfd8⟩
    $close
    all_goals simp only [wordAt] at hw
    all_goals vcgen_split
    all_goals vcgen_destruct
    all_goals vcgen_canon
    all_goals vcgen_solve))
  | `(tactic| memcmp_byte_tac) => `(tactic| (
    rename_i s0 hpre _ s hinv
    obtain ⟨⟨len, hlen, hreg⟩, hra, hrb, -, -, -⟩ := hpre
    obtain ⟨h1, h2, h3, hm, h7, hi, hn, hfd⟩ := hinv
    have hle := firstDiff_le s0.mem (s0.regs 1) (s0.regs 2) (s0.regs 3).toNat
    have hA := (s0.regs 1).isLt
    have hB := (s0.regs 2).isLt
    have hI := (s.regs 0).isLt
    rw [hreg, accOk_v3Regions] at hra hrb
    simp only [h1, h2, h3, hm, h7, hreg, memcmpResult_eq]
    rcases byte_step s0.mem (s0.regs 1) (s0.regs 2) (s.regs 0) _ hi hfd with ⟨hb, hfd1⟩ | ⟨hb, hfd1⟩
    all_goals vcgen_split
    all_goals vcgen_destruct
    all_goals vcgen_canon
    all_goals vcgen_solve))
  | `(tactic| memcmp_run $[[$args,*]]?) => do
    let args := args.map (·.getElems) |>.getD #[]
    `(tactic| vc_run [memcmpSpec, memcmpAnnot, memcmpCost, V3, Readable, StackOk,
      SlotFree, readLE_one, $args,*])
  | `(tactic| memcmp_tac $e:term $[[$args,*]]?) => do
    let args := args.map (·.getElems) |>.getD #[]
    `(tactic| (
    vcgen_unfold (a := memcmpAnnot $e) [memcmpSpec, memcmpAnnot, memcmpCost, V3, Readable, StackOk,
      SlotFree, readLE_one, $args,*]
    · memcmp_entry_tac
    · memcmp_word_tac
    · memcmp_byte_tac))

/-- The two words the word loop compares are equal (the case split of its obligation). -/
def WordsEq (s0 s : State) : Prop :=
  wordAt s0.mem (s0.regs 1 + s.regs 0) = wordAt s0.mem (s0.regs 2 + s.regs 0)

end Builtins.Mem
