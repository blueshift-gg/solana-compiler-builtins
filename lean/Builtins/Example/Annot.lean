import Builtins.Mem.Bcmp.Spec
import Builtins.Example.Program
import Sbpf.VcSplit

/-!
# `bcmp`/`memcmp` as compiled in another program

`Builtins/Example/Program.lean` is the text of a program built against this crate with
the same toolchain (`xtask verify-so --lean`). Its copy of `memcmp`'s body (`bcmp` and
`memcmp` are one function there) is at slot 123, 78 slots, and differs from the proved
harness body (83 slots): other registers, a rotated word loop, and `r1` spilled to
`[r10 - 16]` for the whole inline path.

## CFG (from the entry `e = 123`)

```
e+0      if r3 > 32 goto e+71                    -- syscall path
e+1      *(u64 *)(r10 - 16) = r1                 -- spill a
e+2      r5 = 0
e+3      r1 = r5; r5 += 8; if r5 > r3 goto e+55  -- i = r1; i + 8 > n: to the bytes
e+6      ── cut W: word loop ──
e+6..54  load b[i..i+8), reload a from [r10 - 16] (e+28), load a[i..i+8)
e+54     if r6 == r0 goto e+3                    -- equal words: next word
e+55     r0 = 0; r7 = *(u64 *)(r10 - 16); if r1 >= r3 goto e+77; goto e+61
e+59     r1 += 1; if r1 >= r3 goto e+77
e+61     ── cut B: byte loop ──
e+61..67 r4 = r7 + r1; r5 = r2 + r1; w5 = b[i]; w6 = a[i]; if r6 == r5 goto e+59
e+68..70 r6 -= r5; r0 = r6; goto e+77
e+71..76 *(u32 *)(r10 - 4) = 0; r4 = r10 - 4; call sol_memcmp_; w0 = *(u32 *)(r10 - 4)
e+77     exit
```

Against the harness (`Mem/Memcmp/Annot.lean`): the index is `r1` (harness `r0`), `a` is
in the stack slot during the word loop and in `r7` in the byte loop (harness `r1`), the
result is built in `r0` (harness `r7`), and memory is no longer `s0.mem` on the inline
paths (the spill).

## The spec proved here (`exMemcmpSpec`)

The harness's semantics `memcmpSem` (`memcmpSpec` without its bound) at this copy's own cost
`exCost` (cheaper than `memcmpCost` for `n ≥ 16` and `n > 32`, dearer below 16):
`Example/Memcmp.lean` concludes `Correct Builtins.Example.program entry memcmpSem` and
`bcmpSem`, the statements the harness build meets (`Builtins.Mem.memcmp_correct`,
`bcmp_correct`), for a different compilation.

The spill to `[r10 - 16, r10 - 8)` needs the inputs off the callee's frame: `memcmpSem`'s pre
has it (`OffScratch`, `Builtins/Correct.lean`). A pre that kept the inputs off the harness's
result slot `[r10 - 4, r10)` only was false for this copy (`Example/Refute.lean`:
`memcmp(r10 - 16, heap, 1)` compares the spilled pointer), and the harness bound is false
for it too (`n = 0` costs 10, the harness bound is 8; `1 ≤ n ≤ 7` up to `12 + 9 n` against
`10 + 9 n`; `8 ≤ n ≤ 15` up to 133 against 132): the bound is per build.

## Invariants (`exAnnot`)

The harness invariants with the registers renamed, and the memory `s0.mem` replaced by
the current memory `s.mem` (the loops do not store, so it is the same memory on every
iteration), plus what ties `s.mem` to the entry: the spill slot holds `a`
(`readLE … = s0.regs 1`, word loop only) and the result is the same on both memories
(`memcmpResult s.mem … = memcmpResult s0.mem …`).

* W (`e + 6`): `r2, r3` unchanged, the spill slot holds `a`, same result,
  `r5 = r1 + 8`, `i + 8 ≤ n ≤ 32`, `i ≤ firstDiff s.mem a b n` (`i = r1`).
* B (`e + 61`): `r2, r3` unchanged, `r7 = a`, `r0 = 0`, same result, `i < n ≤ 32`,
  `i ≤ firstDiff s.mem a b n`.

## CU

* B: `9 (fd - i) + (fd < n ? 11 : 1)`: 9 per equal byte (7 + `r1 += 1` and its test),
  11 for the differing one (7 + 3 + `exit`), 1 at the end of the range (`exit`).
* W: `52 ((n - i) / 8) + 75`: an equal word costs 52 (49 + 3); a differing one
  `49 + 4 + 74` (the byte loop, at most 7 equal bytes and the differing one), which is
  the `+ 75` beyond the 52 per word.
* From the entry: `n > 32`: `8 + memOpCost n`; `n = 0`: 10; `1 ≤ n < 8`: `10 + 9 (n - 1)
  + 11 = 12 + 9 n`; `8 ≤ n ≤ 32`: `6 + 52 (n / 8) + 75 = 81 + 52 (n / 8)`.
-/

namespace Builtins.Example

open Sbpf Builtins.Mem

/-- The slot of the copy of `memcmp`'s body (`xtask verify-so` reports it). -/
def entry : Nat := 123

/-- The cost of the copy (its worst input at each `n`). -/
def exCost (n : Nat) : Nat :=
  if 32 < n then 8 + memOpCost n else if n = 0 then 10 else if n < 8 then 12 + 9 * n
  else 81 + 52 * (n / 8)

/-- The copy's bound. -/
def exBound (s : State) : Nat := exCost (s.regs 3).toNat

/-- `memcmpSpec` (the harness's pre, post and footprint) with the copy's bound. -/
def exMemcmpSpec : Spec := { memcmpSpec with cuBound := exBound }

/-- `bcmpSpec` with the copy's bound. -/
def exBcmpSpec : Spec := { bcmpSpec with cuBound := exBound }

def exAnnot (e : Nat) : Annot Builtins.Example.program where
  cuts := [e + 6, e + 61]
  inv j := if j = e + 6 then some fun s0 s =>
      s.regs 2 = s0.regs 2 ∧ s.regs 3 = s0.regs 3 ∧
      readLE s.mem (s0.regs 10 + 18446744073709551600#64) 8 = s0.regs 1 ∧
      memcmpResult s.mem (s0.regs 1) (s0.regs 2) (s0.regs 3).toNat =
        memcmpResult s0.mem (s0.regs 1) (s0.regs 2) (s0.regs 3).toNat ∧
      s.regs 5 = s.regs 1 + 8#64 ∧
      (s.regs 1).toNat + 8 ≤ (s0.regs 3).toNat ∧ (s0.regs 3).toNat ≤ 32 ∧
      (s.regs 1).toNat ≤ firstDiff s.mem (s0.regs 1) (s0.regs 2) (s0.regs 3).toNat
    else if j = e + 61 then some fun s0 s =>
      s.regs 2 = s0.regs 2 ∧ s.regs 3 = s0.regs 3 ∧ s.regs 7 = s0.regs 1 ∧
      memcmpResult s.mem (s0.regs 1) (s0.regs 2) (s0.regs 3).toNat =
        memcmpResult s0.mem (s0.regs 1) (s0.regs 2) (s0.regs 3).toNat ∧
      s.regs 0 = 0 ∧ (s.regs 1).toNat < (s0.regs 3).toNat ∧ (s0.regs 3).toNat ≤ 32 ∧
      (s.regs 1).toNat ≤ firstDiff s.mem (s0.regs 1) (s0.regs 2) (s0.regs 3).toNat
    else none
  variant j := if j = e + 6 then some fun s0 s =>
      52 * (((s0.regs 3).toNat - (s.regs 1).toNat) / 8) + 75
    else if j = e + 61 then some fun s0 s =>
      let fd := firstDiff s.mem (s0.regs 1) (s0.regs 2) (s0.regs 3).toNat
      9 * (fd - (s.regs 1).toNat) + (if fd < (s0.regs 3).toNat then 11 else 1)
    else none

/-- The two words the word loop compares are equal (at the cut, `a` is in the slot). -/
def ExWordsEq (s0 s : State) : Prop :=
  wordAt s.mem (s0.regs 1 + s.regs 1) = wordAt s.mem (s0.regs 2 + s.regs 1)

/-- `vc_run` with the definitions the obligations unfold. -/
syntax (name := exRun) "ex_run" : tactic
macro_rules
  | `(tactic| ex_run) => `(tactic|
    vc_run [exMemcmpSpec, memcmpSpec, exAnnot, exBound, exCost, V3, Readable, StackOk, offScratch_def,
      readLE_one, entry])

end Builtins.Example
