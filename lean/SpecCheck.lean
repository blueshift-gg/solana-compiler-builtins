import Std.Data.HashMap
import Builtins.Generated.Program
import Builtins.Generated.Entries
import Ieee754.Gen
import Builtins.Float.Adddf3.Spec
import Builtins.Float.Subdf3.Spec
import Builtins.Float.Muldf3.Spec
import Builtins.Float.Divdf3.Spec
import Builtins.Float.Floatundidf.Spec
import Builtins.Float.Fixunsdfdi.Spec
import Builtins.Float.Gedf2.Spec
import Builtins.Float.Gtdf2.Spec
import Builtins.Float.Ledf2.Spec
import Builtins.Float.Ltdf2.Spec
import Builtins.Float.Eqdf2.Spec
import Builtins.Float.Nedf2.Spec
import Builtins.Float.Unorddf2.Spec
import Builtins.Float.Negdf2.Spec
import Builtins.Float.Fixdfdi.Spec
import Builtins.Float.Floatdidf.Spec
import Builtins.Float.Floatsidf.Spec
import Builtins.Float.Floatunsidf.Spec
import Builtins.Float.Floor.Spec
import Builtins.Float.Ceil.Spec
import Builtins.Float.Trunc.Spec
import Builtins.Float.RoundAway.Spec
import Builtins.Float.Rint.Spec
import Ieee754.Binary64.RoundToIntGen
import Builtins.Float.Fdim.Spec
import Builtins.Float.Powidf2.Spec
import Builtins.Float.FminimumNum.Spec
import Builtins.Float.FmaximumNum.Spec
import Builtins.Float.Fminimum.Spec
import Builtins.Float.Fmaximum.Spec
import Builtins.Float.Gesf2.Spec
import Builtins.Float.Gtsf2.Spec
import Builtins.Float.Lesf2.Spec
import Builtins.Float.Ltsf2.Spec
import Builtins.Float.Eqsf2.Spec
import Builtins.Float.Nesf2.Spec
import Builtins.Float.Unordsf2.Spec
import Builtins.Float.Extendsfdf2.Spec
import Builtins.Float.Truncdfsf2.Spec
import Builtins.Float.Divsf3.Spec
import Builtins.Float.Fixunssfdi.Spec
import Builtins.Float.Fixsfdi.Spec
import Builtins.Float.Floatundisf.Spec
import Builtins.Float.Floatdisf.Spec
import Builtins.Float.Floatunsisf.Spec
import Builtins.Float.Floatsisf.Spec
import Builtins.Float.Fixunsdfti.Spec
import Builtins.Float.Fixdfti.Spec
import Builtins.Float.Fixunssfti.Spec
import Builtins.Float.Fixsfti.Spec
import Ieee754.GenInt128
import Builtins.Float.FminimumNumf.Spec
import Builtins.Float.FmaximumNumf.Spec
import Builtins.Float.Fminimumf.Spec
import Builtins.Float.Fmaximumf.Spec
import Builtins.Float.Floorf.Spec
import Builtins.Float.Ceilf.Spec
import Builtins.Float.Truncf.Spec
import Builtins.Float.Roundf.Spec
import Builtins.Float.Rintf.Spec
import Ieee754.Binary32.RoundToIntGen
import Builtins.Float.Addsf3.Spec
import Builtins.Float.Subsf3.Spec
import Builtins.Float.Fdimf.Spec
import Builtins.Float.Cbrtf.Spec
import Builtins.Float.Cbrt.Spec
import Ieee754.Gen32Int
import Ieee754.Gen32
import Builtins.Multi3.Spec
import Builtins.Udivti3.Annot
import Builtins.Umodti3.Annot
import Builtins.Mem.Memcpy.Spec
import Builtins.Mem.Memmove.Spec
import Builtins.Mem.Memset.Spec
import Builtins.Mem.Memcmp.Worst
import Builtins.Mem.Bcmp.Spec
import Builtins.Example.Program
import Builtins.Divti3.Spec
import Builtins.Modti3.Spec
import Builtins.Float.Floatuntidf.Spec
import Builtins.Float.Floattidf.Spec
import Builtins.Float.Floatuntisf.Spec
import Builtins.Float.Floattisf.Spec
import Ieee754.GenInt128
import Builtins.Float.Fmod.Spec
import Builtins.Float.Fmodf.Spec
import Builtins.Float.Sqrt.Spec
import Builtins.Float.Sqrtf.Spec
import Builtins.Float.Mulsf3.Spec
import Builtins.Float.Powisf2.Spec
import Builtins.Float.Fmaf.Spec
import Builtins.Float.Fma.Spec
import Ieee754.FmaGen

/-!
# `lake exe spec-check`: every builtin's bytecode against its spec

A test, not a proof, and the first thing to run after changing a builtin (after `make
program-test` and `make extract`, before `make lean`). It covers all 84 builtins:
`__multi3`, `__udivti3`, `__umodti3`, `__divti3`, `__modti3`, `memcpy`, `memmove`, `memset`,
`memcmp`, `bcmp`, `__negdf2`, the seventeen float builtins (`__adddf3`, `__subdf3`, `__muldf3`,
`__divdf3`, `__floatundidf`, `__fixunsdfdi`, `__floatdidf`, `__fixdfdi`, `__floatsidf`,
`__floatunsidf`, `__gedf2`, `__gtdf2`, `__ledf2`, `__ltdf2`, `__eqdf2`, `__nedf2`, `__unorddf2`),
the five round-to-integer libcalls (`floor`, `ceil`, `trunc`, `round`, `rint`), the five
min/max libcalls (`fminimum_num`, `fmaximum_num`, `fminimum`, `fmaximum`, `fdim`), and the f32
ones: `__gesf2`, `__gtsf2`, `__lesf2`, `__ltsf2`, `__eqsf2`, `__nesf2`, `__unordsf2`,
`__extendsfdf2`, `__truncdfsf2`, `__fixunssfdi`, `__fixsfdi`, `__floatunsisf` and `__floatsisf`
(their f32 and 32-bit integer arguments with zero and with random high halves), `__floatundisf`
and `__floatdisf`, the conversions to the 128-bit integers `__fixunsdfti`, `__fixdfti`,
`__fixunssfti` and `__fixsfti` (result in `r2:r0`), the 128-bit integer conversions
`__floatuntidf`, `__floattidf`, `__floatuntisf` and `__floattisf`, the f32 min/max
libcalls `fminimum_numf`, `fmaximum_numf`, `fminimumf` and `fmaximumf` (with zero and random
high halves), the f32 round-to-integer libcalls (`floorf`, `ceilf`, `truncf`, `roundf`,
`rintf`; f32 arguments as above), `fmod` and `fmodf` (CU bounds that depend on the
operands), the square roots `sqrt` and `sqrtf` (`sqrtf`'s f32 argument with zero and
with random high halves), the f32 arithmetic `__addsf3`, `__subsf3`, `__mulsf3`,
`__divsf3` and `fdimf`, the cube root `cbrtf` (f32 arguments as above), the cube root `cbrt`, `fmaf`
(three f32 arguments, with zero and with random high halves), and `fma`.

It imports the specs and no proof: each builtin's spec lives in a module of its own
(`Builtins/Float/<Name>/Spec.lean`, `Builtins/Multi3/Spec.lean`,
`Builtins/Mem/<Name>/Spec.lean`; `memcmp`'s in `Mem/Memcmp/Annot.lean`, the u128
divisions' in `Udivti3/Annot.lean` and `Umodti3/Annot.lean`, which hold definitions and
lemmas that do not mention the bytecode). So after `make extract` only the generated
files, the spec modules and this file rebuild (seconds), and a bytecode change that
breaks a proof does not stop the check.

## What it checks

For each builtin and each input (below), the real program (`Builtins.Generated.program`)
runs from the builtin's entry (`Builtins.Generated.entry`) in the Lean semantics
(`runRet`). The check confirms that:

* the entry state is a `CallEntry` (decided), at the entry slot, with at least
  `cuBound` CUs, and meets the spec's `pre` (a fixed input that does not is a failure; a
  random draw that does not is dropped and counted);
* the run returns (no fault, enough fuel);
* the spec's `post` holds;
* the CUs used are at most the spec's `cuBound`, evaluated at the entry state;
* `AbiOk (spec.writes s) s s'`, split by `abiOk_iff` into `AbiRest` (the callee's frame
  popped and the caller's kept, `pc`, `r6..r9`, `r10`, the region table and the return
  data restored), decided exactly, and the memory clause (`s'.mem a = s.mem a` for every
  `a` outside `writes` and the stack scratch), checked per byte by `byteOk`, which is
  the clause (`byteOk_iff`).

**Which bytes the memory clause is checked on.** A *full scan* (`scanRanges`) checks
every byte of every region outside `[scratchLo s, stackEnd)`, plus the byte just below
and just above each region and the lowest and highest address. That suffices for the
whole address space: memory changes only through stores and the memory syscalls, which
write only inside a region (`store` and `sysTranslate` go through `translate`), so the
bytes outside every region cannot change (the probes test it); and the bytes skipped in
the stack region are stack scratch (`stackScratch_of_le`), where any change is allowed.
A *near scan* (`nearRanges`) checks only the part of that set within 64 bytes of the top
of the caller's frame, of each region's ends, and of the ends of `[r1, r1 + r3)` and
`[r2, r2 + r3)`. The full scan runs on: a deterministic subset of the fixed inputs, which
includes every path class (one pointer pair per length in `memLens`, the u128 builtins'
`program-test` cases and the deeper calls, the large and deep memory calls, all the float
and register-only inputs), and the first 20 random draws; the near scan runs on the rest.
The reason for the split is speed: a byte costs about 1 µs (each layer of the memory
closure does `BitVec 64` arithmetic through `2 ^ 64`), and a full scan is at least 37
KiB (heap, caller frame, input). The builtins address memory only relative to `r10`
(spills) and to their pointer arguments, so an out-of-footprint write that depends on the
input lands next to a buffer or next to the caller's frame, where the near scan looks,
and one that does not depend on it shows up in a full scan of the same path class. When
the run leaves the memory closure itself unchanged (no store, no memory syscall: the
floats, `__multi3`, `memcmp`'s loops), `withPtrEq` skips the scan, which is sound
(equal memories meet the clause, `memScan`'s proof obligation).

**Deciding the spec itself.** `pre`, `post` and `writes` are decided by unfolding the
spec's own definition (`spec_dec`: `unfold`, then instance search), so the decision
procedure's type is the spec's proposition and the check runs the shipped spec, not a
re-statement. Where a proposition is not decidable as written, an instance decides an
equivalent form, proved equivalent: `∃ n, P n ∧ s.regions = v3Regions n` (in `V3`,
`DivPre`, `CallEntry`; `∃ n, s.regions = v3Regions n` in `FrameOk`) at the one candidate `n = v3Len s.regions` (`exists_v3_iff`,
`decExistsV3`), `AccOk` by running `translate` (`decAccOk`), and `AbiOk` minus its memory
clause by matching on the frames (`decAbiRest`, with `DecidableEq Frame`). The other
spec predicates (`Readable`, `Writable`, `Disjoint`, `StackOk`, `OffScratch`, `Copied`,
`Filled`, `ByteEq`, `PrefixEq`, `ValidInputLen`, `stackScratch`) unfold to bounded
quantifiers (`Nat.decidableBallLT`) and comparisons that core decides.

## The CU bound

* **Not above the longest path.** The CFG from the entry is walked and the longest path
  to the function's own `exit` computed in executed instructions (1 CU each, `lddw`
  included; an internal `call` costs the callee's longest path, a syscall `1 +` its cost
  at the input, `memOpCost n` for the memory syscalls). `cuBound` at each input must be
  at most the longest path at that input's syscall cost. `__udivti3`, `__umodti3`,
  `memcmp` and `bcmp` have loops, and `__divti3`, `__modti3` call the first two, so they
  have no longest path (reported, not checked);
  for the others a loop or a `callx` is an error.
* **Reached.** Some input must use exactly `cuBound` CUs (`Tight.const`), so the check
  fails if the bytecode gets cheaper as well as dearer. For `memmove`, `memcmp` and
  `bcmp`, whose bounds depend on `n`, each length among the fixed inputs needs an input
  of that length that uses exactly `cuBound` (`Tight.perLen`); the fixed inputs have one
  per length (`memmove` backward; `memcmp`/`bcmp`: the worst input of `Mem/Memcmp/Worst.lean`
  for `n ≤ 32`, any input for `n = 0` and `n > 32`). `memcpy`, `memset`, `__multi3` and
  `__negdf2` cost exactly the bound on every input (proved, `*_cu_exact`), so every run
  must use exactly `cuBound` (`Tight.exact`); so do `__powisf2` and `__powidf2`, whose
  bounds are the exact cost of each input (`powisf2_cu_exact`, `powidf2_cu_exact`).

## Inputs

* Floats: every pair of `Gen.specials`, the worst-CU witnesses of `program-test` and of
  the `Worst` proofs, random draws (`Gen.pair`, `Gen.u64Arg`, `Gen.fixArg`, `Gen.f64`,
  `Gen.roundArg`); for the round-to-integer libcalls also `roundEdges` (halves, the binade
  edges around 1 and `2^52`, their `worst_cu` operands), and for their f32 twins
  `roundEdges32` and `Gen32.roundArg32` draws.
* `__divti3`, `__modti3`: the `program-test` scenarios' operands (`sdivCases`, from
  `program-test/src/builtins/divti3.rs`, with the inputs proved worst in `Divti3/Worst.lean`
  and `Modti3/Worst.lean`), and the same
  depths, edge pairs (`b = 0` and `i128::MIN / -1` among them) and random draws as below.
* `__multi3`, `__udivti3`, `__umodti3`: the `program-test` scenarios' operands
  (`program-test/src/builtins/{multi3,udivti3}.rs`; for the divisions they include the
  inputs proved worst in `Udivti3/Worst.lean` and `Umodti3/Worst.lean`), a few of them at
  call depth 2, 5 and 63, every pair of the 128-bit edge operands `edges128` (`0`
  included, so `d = 0`), and random operands of random width (some close to each other
  or shifted).
* Memory builtins: for each length in `memLens` (0, 1, 2, 3, 7, 8, 9, 31, 32, 33, …,
  2749, 2750, …, 8192), three of the pointer pairs of `ptrPairs` (heap, input region,
  caller's frame, end of the heap; aligned and unaligned), the overlaps
  the pre allows (`memcpy`: `dst = src`; `memmove`: equal, forward and
  backward), for `memset` three fill values, for the comparisons equal ranges and a
  difference at the first and at the last byte, equal and shifted pointers, and the worst
  input per length; a 64 KiB call; calls at depth 5 and 63; then random draws (lengths
  mostly up to 40, around 64·k and the `memOpCost` step at 2750; any of the pointers;
  overlapping a quarter of the time). The random pointers include the callee's own frame
  and the frame above it, which the pre excludes (`OffScratch`): those draws are dropped
  and counted.

## Inputs the pre must exclude

The memory builtins' pre keeps every pointer argument off the stack scratch (`OffScratch`,
`Builtins/Correct.lean`): the callee's own frame `[r10 - 4096, r10)` and the frames above,
where another build of the same function may spill (`r10 - 16`, the example program in
`Builtins/Example/`) and where a helper it calls would have its frame. `scratchInputs`
are call entries with one pointer argument there (`r10 - 16`, `r10 - 4`, the frame's
first byte, a range across the top of the caller's frame, and the frame above), and
everything else admissible: the check fails if the pre admits any of them (so a pre that
forgets `OffScratch` fails), and reports how many it excluded.

## Another program's copy (`--program NAME:SLOT`)

`--program` runs a target on another program's copy of the builtin (a program built
against this crate, `xtask verify-so --lean`; `programs` lists them): the same pre, post,
footprint and inputs, which is the semantics every build must meet (`X_correct`). The CU
bound is the harness build's, so it is not checked there; the line reports the most
expensive input instead.

Usage: `spec-check [--only NAME,…] [--program NAME:SLOT] [--fails N] [N] [SEED]`. `N` overrides every builtin's number of
random draws (by default 20000 for the floats, `__negdf2` and `__multi3`, 2000 for the
u128 divisions and 500 for the memory builtins). It prints one line per builtin (runs,
draws the pre rejected, failures, the most expensive input, the bound, how it was
reached, the longest path, the number of full memory scans, the time) and exits 1 on any
failure.
-/

open Sbpf Ieee754.Binary64 Ieee754.Gen

namespace SpecCheck

/-! ## Deciding the spec predicates -/

section Dec

open Builtins.Mem

/-- The only input length a region table can be `v3Regions` of: its last region's. -/
def v3Len (rs : List Region) : Nat := (rs.getLast?.map (·.len)).getD 0

theorem exists_v3_iff (rs : List Region) (P : Nat → Prop) :
    (∃ n, P n ∧ rs = v3Regions n) ↔ P (v3Len rs) ∧ rs = v3Regions (v3Len rs) :=
  ⟨fun ⟨_, hp, h⟩ => by subst h; exact ⟨hp, rfl⟩, fun ⟨hp, h⟩ => ⟨_, hp, h⟩⟩

instance decExistsV3 (rs : List Region) : Decidable (∃ n, rs = v3Regions n) :=
  decidable_of_iff (rs = v3Regions (v3Len rs))
    ⟨fun h => ⟨_, h⟩, fun ⟨_, h⟩ => by subst h; rfl⟩

instance decExistsV3P (rs : List Region) (P : Nat → Prop) [DecidablePred P] :
    Decidable (∃ n, P n ∧ rs = v3Regions n) :=
  decidable_of_iff _ (exists_v3_iff rs P).symm

instance decAccOk (rs : List Region) (st : Bool) (a : BitVec 64) (n : Nat) :
    Decidable (AccOk rs st a n) :=
  match h : translate rs st a n with
  | .ok r => isTrue ⟨r, h⟩
  | .error _ => isFalse fun ⟨_, h'⟩ => by rw [h] at h'; cases h'

instance (n : Nat) : Decidable (ValidInputLen n) := by unfold ValidInputLen; infer_instance
instance (s : State) : Decidable (V3 s) := by unfold V3; infer_instance
instance (s : State) : Decidable (Builtins.Udivmod128.DivPre s) := by
  unfold Builtins.Udivmod128.DivPre; infer_instance
instance (p : Program) (s : State) : Decidable (CallEntry p s) := by unfold CallEntry; infer_instance
instance (s : State) (a : BitVec 64) (n : Nat) : Decidable (Readable s a n) := by
  unfold Readable; infer_instance
instance (s : State) (a : BitVec 64) (n : Nat) : Decidable (Writable s a n) := by
  unfold Writable; infer_instance
instance (a b : BitVec 64) (n : Nat) : Decidable (Disjoint a b n) := by unfold Disjoint; infer_instance
instance (s : State) : Decidable (StackOk s) := by unfold StackOk; infer_instance
instance (s : State) (a : BitVec 64) (n : Nat) : Decidable (OffScratch s a n) := by
  unfold OffScratch; infer_instance
instance (s : State) : Decidable (FrameOk s) := by unfold FrameOk; infer_instance
instance (m' m : Mem) (d s : BitVec 64) (n : Nat) : Decidable (Copied m' m d s n) := by
  unfold Copied; infer_instance
instance (m : Mem) (d : BitVec 64) (n : Nat) (c : BitVec 8) : Decidable (Filled m d n c) := by
  unfold Filled; infer_instance
instance (m : Mem) (a b : BitVec 64) (j : Nat) : Decidable (ByteEq m a b j) := by
  unfold ByteEq; infer_instance
instance (m : Mem) (a b : BitVec 64) (i : Nat) : Decidable (PrefixEq m a b i) := by
  unfold PrefixEq; infer_instance
instance (s : State) (a : BitVec 64) : Decidable (stackScratch s a) := by
  unfold stackScratch; infer_instance

instance : DecidableEq Frame := fun a b =>
  decidable_of_iff (a.retPc = b.retPc ∧ (∀ k : Fin 4, a.savedRegs k = b.savedRegs k) ∧
      a.savedFp = b.savedFp) (by
    cases a; cases b; simp only [Frame.mk.injEq, funext_iff])

/-- `AbiOk` without its memory clause. -/
def AbiRest (s s' : State) : Prop :=
  ∃ f, s.frames = f :: s'.frames ∧ s'.pc = f.retPc ∧
    (∀ k : Fin 4, s'.regs ⟨6 + k.val, by omega⟩ = f.savedRegs k) ∧
    s'.regs 10 = f.savedFp ∧ s'.regions = s.regions ∧ s'.returnData = s.returnData

/-- `AbiOk` is `AbiRest` and the memory clause. -/
theorem abiOk_iff (w : BitVec 64 → Prop) (s s' : State) :
    AbiOk w s s' ↔ AbiRest s s' ∧ ∀ a, ¬ w a → ¬ stackScratch s a → s'.mem a = s.mem a :=
  ⟨fun ⟨f, h1, h2, h3, h4, h5, h6, h7⟩ => ⟨⟨f, h1, h2, h3, h4, h6, h7⟩, h5⟩,
   fun ⟨⟨f, h1, h2, h3, h4, h6, h7⟩, h5⟩ => ⟨f, h1, h2, h3, h4, h5, h6, h7⟩⟩

instance decAbiRest (s s' : State) : Decidable (AbiRest s s') :=
  match h : s.frames with
  | [] => isFalse fun ⟨_, h1, _⟩ => by rw [h] at h1; cases h1
  | f :: rest =>
    decidable_of_iff (rest = s'.frames ∧ s'.pc = f.retPc ∧
        (∀ k : Fin 4, s'.regs ⟨6 + k.val, by omega⟩ = f.savedRegs k) ∧
        s'.regs 10 = f.savedFp ∧ s'.regions = s.regions ∧ s'.returnData = s.returnData) (by
      unfold AbiRest
      rw [h]
      constructor
      · rintro ⟨h1, h2⟩; exact ⟨f, by rw [h1], h2⟩
      · rintro ⟨f', h1, h2⟩
        cases h1
        exact ⟨rfl, h2⟩)

/-- The lowest address of the stack scratch (`stackScratch`). -/
def scratchLo (s : State) : Nat := max mmStackStart.toNat ((s.regs 10).toNat - stackFrameSize)

/-- Every address in `[scratchLo s, stackEnd)` is stack scratch, so the memory scan may
skip it. -/
theorem stackScratch_of_le {s : State} {a : BitVec 64} (h1 : scratchLo s ≤ a.toNat)
    (h2 : a.toNat < stackEnd) : stackScratch s a := by
  unfold scratchLo at h1; unfold stackScratch; omega

end Dec

/-- `BitVec.ofNat 64 a` for `a < 2 ^ 64` (the scanned addresses), without the `% 2 ^ 64`. -/
def bv (a : Nat) : BitVec 64 := if h : a < 2 ^ 64 then BitVec.ofNatLT a h else BitVec.ofNat 64 a

/-- `f lo && f (lo + 1) && … && f (lo + k - 1)` (tail-recursive). -/
def rangeAll (f : Nat → Bool) (lo : Nat) : Nat → Bool
  | 0 => true
  | k + 1 => f lo && rangeAll f (lo + 1) k

theorem rangeAll_true {f : Nat → Bool} (h : ∀ a, f a = true) : ∀ lo k, rangeAll f lo k = true
  | _, 0 => rfl
  | lo, k + 1 => by simp [rangeAll, h lo, rangeAll_true h (lo + 1) k]

/-- The addresses the memory clause is checked on, as `(start, count)` ranges: every byte
of every region outside `[scratchLo s, stackEnd)`, and the byte just below and just
above each region, plus the lowest and highest address. -/
def scanRanges (s : State) : List (Nat × Nat) :=
  let lo := scratchLo s
  let inner := s.regions.flatMap fun r =>
    let a := r.start.toNat
    let b := a + r.len
    -- `[a, b)` minus `[lo, stackEnd)`
    let p1 := (a, min b lo - a)
    let c := max a stackEnd
    let p2 := (c, b - c)
    [p1, p2].filter (·.2 > 0)
  let probes := s.regions.flatMap fun r =>
    [(r.start.toNat + 2 ^ 64 - 1) % 2 ^ 64, (r.start.toNat + r.len) % 2 ^ 64]
  inner ++ (probes ++ [0, 2 ^ 64 - 1]).map ((·, 1))

/-- The memory clause of `AbiOk` at one address, the equality first (the common case,
so `writes` and `stackScratch` are decided only where the byte changed). -/
def byteOk (w : BitVec 64 → Prop) [DecidablePred w] (s s' : State) (x : BitVec 64) : Bool :=
  decide (s'.mem x = s.mem x) || decide (w x) || decide (stackScratch s x)

theorem byteOk_iff (w : BitVec 64 → Prop) [DecidablePred w] (s s' : State) (x : BitVec 64) :
    byteOk w s s' x = true ↔ (¬ w x → ¬ stackScratch s x → s'.mem x = s.mem x) := by
  unfold byteOk
  by_cases h1 : s'.mem x = s.mem x <;> by_cases h2 : w x <;> by_cases h3 : stackScratch s x <;>
    simp [h1, h2, h3]

/-- The part of `scanRanges s` within 64 bytes of: the bottom of the stack scratch (the
top of the caller's frame), the start and end of each region, and the start and end of
the ranges `[r1, r1 + r3)` and `[r2, r2 + r3)` (the memory builtins' buffers). -/
def nearRanges (s : State) : List (Nat × Nat) :=
  let w := 64
  let n := (s.regs 3).toNat
  let spots : List (Nat × Nat) := [(scratchLo s - w, scratchLo s + w)] ++
    s.regions.flatMap (fun r => let a := r.start.toNat; let b := a + r.len;
      [(a - w, a + w), (b - w, b + w)]) ++
    [1, 2].flatMap fun k => let p := (s.regs k).toNat; [(p - w, p + w), (p + n - w, p + n + w)]
  (scanRanges s).flatMap fun (c, k) => spots.filterMap fun (a, b) =>
    let lo := max a c
    let hi := min b (c + k)
    if lo < hi then some (lo, hi - lo) else none

/-- The memory clause of `AbiOk` on the addresses of `rs` (`scanRanges s` or `nearRanges
s`), or `true` at once if the run left the memory closure itself unchanged. -/
def memScan (w : BitVec 64 → Prop) [DecidablePred w] (s s' : State) (rs : List (Nat × Nat)) :
    Bool :=
  withPtrEq s'.mem s.mem
    (fun _ => rs.all fun (lo, k) => rangeAll (fun a => byteOk w s s' (bv a)) lo k)
    (fun h => List.all_eq_true.mpr fun _ _ => rangeAll_true (fun _ => by simp [byteOk, h]) _ _)

/-! ## Longest path -/

abbrev M := StateT (Std.HashMap Nat Nat) (Except String)

/-- The longest path, in executed instructions, from slot `pc` to the `exit` of the
function it belongs to (memoised per slot), a syscall costing `1 + sys`. `stack` holds
the slots on the current path, so revisiting one is a loop (or recursion) and an
error. -/
partial def longest (p : Program) (sys : Nat) (stack : List Nat) (pc : Nat) : M Nat := do
  if let some v := (← get)[pc]? then return v
  if stack.contains pc then throw s!"loop through slot {pc}"
  let stack := pc :: stack
  let some (i, k) := decode p.text pc | throw s!"no instruction at slot {pc}"
  let go (t : Int) : M Nat :=
    if t < 0 then throw s!"jump below 0 at slot {pc}" else longest p sys stack t.toNat
  let jt : Int := (pc : Int) + 1 + i.off.toInt
  let opc := i.opc.toNat
  let rest ← match opcCls i.opc with
    | .jmp | .jmp32 =>
      if opc = 0x95 then pure 0                                  -- exit
      else if opc = 0x85 then
        if i.src.val = 1 then
          let callee ← go ((pc : Int) + 1 + i.imm.toInt)          -- internal call
          let after ← go (pc + 1)
          pure (callee + after)
        else pure (sys + (← go (pc + 1)))                         -- syscall
      else if opc = 0x8d then throw s!"callx at slot {pc}"
      else if (i.opc >>> 4).toNat = 0 then go jt                 -- ja
      else pure (max (← go jt) (← go (pc + 1)))                  -- conditional
    | _ => go (pc + k)                                           -- lddw: k = 2
  let v := rest + 1
  modify (·.insert pc v)
  return v

def longestPath (p : Program) (pc sys : Nat) : Except String Nat :=
  (longest p sys [] pc).run' {}

/-! ## Entry states -/

def H (n : Nat) : BitVec 64 := BitVec.ofNat 64 n

def stackBase : Nat := 0x200000000
def heapBase : Nat := 0x300000000
def inputBase : Nat := 0x400000000

/-- The value of `r6 + k` in the caller (saved in the callee's frame). -/
def savedR (k : Nat) : BitVec 64 := H (0x6666000000000000 + k)

/-- A call entry into slot `pc` at call depth `d` (`1 ≤ d < 64`): `d` frames, `r10` at
the base of frame `d` (`CallEntry`), `r6..r9` the caller's (as saved in the callee's
frame), the v3 regions with an `inLen`-byte input region, memory `m`, the arguments
`args` in `r1, r2, …`, every other register zero. -/
def callState (pc d inLen : Nat) (m : Mem) (args : List (BitVec 64)) (cu : Nat := 10000000) :
    State :=
  { regs := fun r =>
      if r.val = 10 then H (stackBase + stackFrameSize * (d + 1))
      else if 6 ≤ r.val ∧ r.val ≤ 9 then savedR (r.val - 6)
      else if 1 ≤ r.val then args.getD (r.val - 1) 0 else 0,
    pc, mem := m, cu, regions := v3Regions inLen,
    frames := (List.range d).map fun k =>
      { retPc := 1000 + k, savedRegs := fun j => if k = 0 then savedR j.val else H (k * 16 + j.val),
        savedFp := H (stackBase + stackFrameSize * (d - k)) } }

/-- One input: a label, the entry state, and how much memory to scan. -/
structure Input where
  label : String
  s : State
  /-- Check the memory clause on every byte (`scanRanges`), not only `nearRanges`. -/
  full : Bool := false

def zeroMem : Mem := fun _ => 0

/-- A memory given as a function of the address as a natural number (cheaper to evaluate
than `BitVec 64` arithmetic, which goes through `2 ^ 64`). -/
def natMem (f : Nat → BitVec 8) : Mem := fun x => f x.toNat

/-- Pseudo-random memory contents (a hash of the address). -/
def fillNat (seed : UInt64) (a : Nat) : BitVec 8 :=
  let v := (a.toUInt64 + seed) * 0x9e3779b97f4a7c15
  BitVec.ofNat 8 ((v ^^^ (v >>> 29)) >>> 48).toNat

def fillMem (seed : UInt64) : Mem := natMem (fillNat seed)

/-- `fillNat seed`, with `[dst, dst + n)` a copy of `[src, src + n)`, byte `d` of the
copy changed by `v` (`v = 0`: no change). -/
def copyWith (seed : UInt64) (dst src n d : Nat) (v : BitVec 8) : Mem := natMem fun a =>
  if dst ≤ a ∧ a < dst + n then
    let o := a - dst
    if o = d then fillNat seed (src + o) ^^^ v else fillNat seed (src + o)
  else fillNat seed a

/-! ## Targets -/

/-- How the check requires the CU bound to be reached. -/
inductive Tight
  /-- Some input uses exactly the bound. -/
  | const
  /-- For each length `r3` among the fixed inputs, some input of that length uses exactly
  the bound. -/
  | perLen
  /-- Every input uses exactly the bound (the bytecode's cost is a function of `cuBound`'s
  arguments, proved by the builtin's `*_cu_exact`). -/
  | exact
  deriving BEq

/-- One builtin under test: its spec, deciders for `pre`, `post` and `writes` (by
unfolding the spec, so they decide exactly the spec's propositions), and its inputs. -/
structure Target where
  name : String
  entry : Nat
  spec : Spec
  decPre : ∀ s, Decidable (spec.pre s)
  decPost : ∀ s s', Decidable (spec.post s s')
  decWrites : ∀ s a, Decidable (spec.writes s a)
  fixed : List Input
  gen : Gen Input
  /-- Random draws by default. -/
  draws : Nat
  tight : Tight := .const
  /-- The body has a loop, so there is no longest path. -/
  loops : Bool := false
  /-- Call entries the pre must reject (`scratchInputs`). -/
  excluded : List Input := []
  /-- The cost of a syscall at an input (in the longest path). -/
  sysCost : State → Nat := fun _ => 0
  /-- How many random draws (the first ones) get the full memory scan. -/
  fullDraws : Nat := 20
  /-- The program the builtin runs in: the harness, or another program's copy of the
  builtin (`--program`, `retarget`). -/
  prog : Program := Builtins.Generated.program
  /-- `prog` is the harness: the entry is `Builtins.Generated.entry`, and the bound must
  be reached (in another program a cheaper copy meets the spec too). -/
  harness : Bool := true

/-- Decide a spec component by unfolding the spec (and the specs it is built from). -/
macro "spec_dec" sp:ident* : term =>
  `(by intros; unfold $sp*; dsimp only; infer_instance)

def entryOf (name : String) : Nat := (Builtins.Generated.entry name).getD 0

/-! ### Float and register-only inputs -/

def regInput (pc : Nat) (label : String) (args : List (BitVec 64)) (d : Nat := 1)
    (full := true) : Input :=
  { label, s := callState pc d 48 zeroMem args, full }

def fl (pc : Nat) (ps : List (Bits × Bits)) : List Input :=
  ps.map fun (a, b) => regInput pc s!"({hex a}, {hex b})" [a, b]

def flGen (pc : Nat) (g : Gen (Bits × Bits)) : Gen Input := do
  let (a, b) ← g
  return regInput pc s!"({hex a}, {hex b})" [a, b]

def specialPairs : List (Bits × Bits) :=
  specials.toList.flatMap fun a => specials.toList.map fun b => (H a, H b)

def specialArgs : List (Bits × Bits) := specials.toList.map fun a => (H a, 0)

def u64Edges : List (Bits × Bits) :=
  [0, 1, 2 ^ 53, 2 ^ 53 + 1, 2 ^ 54 + 2, 2 ^ 63, 2 ^ 63 + 1024, 2 ^ 63 + 1025,
   2 ^ 64 - 1024, 2 ^ 64 - 1025, 2 ^ 64 - 1].map fun n => (H n, 0)

/-- The worst-case inputs, which use exactly the bound: the `worst_cu` scenarios of
`program-test/src/builtins/{adddf3,subdf3,muldf3,divdf3}.rs`, and the inputs proved
worst in `Adddf3/Worst.lean`, `Muldf3/Worst.lean`, `Divdf3/Worst.lean` and
`Subdf3/Worst.lean`. -/
def floatWorst : List (Bits × Bits) :=
  [(H 0x4, H 0x8000000000000002), (H 0x11, H 0x4),
   (H 0x0004402403edd8b9, H 0x8004402403edd8be),
   (H 0x0000000780a645d3, H 0x0000000012b3f6ba),
   (H 0x0008000000000001, H 0x8004000000000000), (H 0x1, H 0x1),
   (H 0x0008000000000001, H 0x0004000000000000)]

/-- `fmod`'s inputs that use exactly the bound: the costliest (the bound's maximum 499,
`program-test`'s `worst_cu`), the one `Fmod/Worst.lean` runs in the kernel (76), and the
longest reductions (`f64::MAX` by the smallest subnormal and normal, by the largest
subnormal) and both subnormal (the out-of-line path). -/
def fmodWorst : List (Bits × Bits) :=
  [(H 0x7feffff7f3f1c002, H 0x0200000000000001), (H 0x03af7c0000000002, H 0x0300000000000001),
   (H 0x7fefffffffffffff, H 0x1), (H 0x7fefffffffffffff, H 0x0010000000000000),
   (H 0x7fefffffffffffff, H 0x000fffffffffffff), (H 0x000fffffffffffff, H 0x3)]

/-- `fmod`'s operands: `Gen.pair`, ordered one time in two so that `|x| ≥ |y|` (the
reduction). -/
def fmodPair : Gen (Bits × Bits) := do
  let (a, b) ← pair
  if (← bool) && a.toNat % 2 ^ 63 < b.toNat % 2 ^ 63 then return (b, a) else return (a, b)

/-- Operands at the round-to-integer libcalls' decisions: `±0.25`, `±0.5`, `±0.75`, the
largest double below 1, `±1`, `±1.5`, `±2.5`, the largest below 2, `2^52 - 0.5`, `2^52`,
`2^52 + 1` (both signs), the smallest subnormal. The `worst_cu` operands are among them
(`0.25`, `-0.25`, `1.5`). -/
def roundEdges : List (Bits × Bits) :=
  [0x3fd0000000000000, 0xbfd0000000000000, 0x3fe0000000000000, 0xbfe0000000000000,
   0x3fe8000000000000, 0xbfe8000000000000, 0x3fefffffffffffff, 0xbfefffffffffffff,
   0x3ff0000000000000, 0xbff0000000000000, 0x3ff8000000000000, 0xbff8000000000000,
   0x4004000000000000, 0xc004000000000000, 0x3fffffffffffffff, 0xbfffffffffffffff,
   0x432fffffffffffff, 0xc32fffffffffffff, 0x4330000000000000, 0xc330000000000000,
   0x4330000000000001, 0xc330000000000001, 0x0000000000000001, 0x8000000000000001].map
    fun n => (H n, 0)
/-! ### `__powidf2`: a base and an `i32` exponent in the low half of `r2` -/

/-- An exponent register: the `i32` bits `x` with `hi` in the high half. -/
def powiReg (x : Nat) (hi : Nat := 0) : Bits := BitVec.ofNat 64 (hi % 2 ^ 32 * 2 ^ 32 + x % 2 ^ 32)

/-- The exponents of `__powidf2`'s fixed inputs: `0`, `±1`, `±2`, `±3`, `i32::MAX`,
`i32::MIN`, `-i32::MAX`, sign-extended, and a few with garbage in the high half. -/
def powiExps : List Bits :=
  [0, 1, 2, 3, 10, 0x7fffffff, H (2 ^ 64 - 1), H (2 ^ 64 - 2), H (2 ^ 64 - 3),
   H (2 ^ 64 - 2 ^ 31), H (2 ^ 64 - 2 ^ 31 + 1), powiReg 3 0xdeadbeef, powiReg 0xfffffffe 0x12345678,
   powiReg 0 0xffffffff, powiReg 0x80000001 0]

/-- The costliest input found (`proof-aid worst powidf2`), the kernel-run input of
`powidf2_not_cu` (`a = 0x1`, `b = 1`, `Powidf2/Worst.lean`), the least subnormal squared
(`b = 2`, `__muldf3`'s costliest path), and every special base with every exponent of
`powiExps`. -/
def powiArgs : List (Bits × Bits) :=
  [(H 0x3ff0000000041936, H 0x80000001), (H 0x1, H 1), (H 0x1, H 2),
   (H 0x3ff0000000000001, H 0x7fffffff)] ++
  specials.toList.flatMap fun a => powiExps.map fun b => (H a, b)

/-- A base from `f64` or near 1 (long chains stay finite), an exponent small or any `i32`,
with random high bits one time in three. -/
def powiGen : Gen (Bits × Bits) := do
  let a ← if ← bool then f64 else do
    let d ← bits (← below 53)
    let m := if ← bool then 0x3ff0000000000000 + d else 0x3ff0000000000000 - d
    pure (H (if ← bool then m + 2 ^ 63 else m))
  let b : Nat ← if ← bool then pure (← below 64) else bits 32
  let b := if ← bool then b else 2 ^ 32 - b
  let hi ← if (← below 3) == 0 then pure ((← u64).toNat % 2 ^ 32)
    else pure (if b % 2 ^ 32 ≥ 2 ^ 31 then 2 ^ 32 - 1 else 0)
  return (a, powiReg b hi)

/-! ### f32 inputs: the bits in the low half of a register -/

/-- An f32 argument register: the bits `x` with `hi` in the high half. -/
def R32 (x : Nat) (hi : Nat := 0) : Bits := BitVec.ofNat 64 (hi % 2 ^ 32 * 2 ^ 32 + x % 2 ^ 32)

/-- Every pair of binary32 specials, zero-extended, and a few with the high halves set. -/
def specialPairs32 : List (Bits × Bits) :=
  (Ieee754.Gen32.specials.toList.flatMap fun a => Ieee754.Gen32.specials.toList.map fun b => (R32 a, R32 b)) ++
  [(R32 0xbf800000 0xdeadbeef, R32 0xbf800000 0x12345678),
   (R32 0x7f800000 0xffffffff, R32 0x3f800000 0x7ff80000),
   (R32 0x80000000 0xffffffff, R32 0x00000000 0x80000000)]

def specialArgs32 : List (Bits × Bits) :=
  (Ieee754.Gen32.specials.toList.map fun a => (R32 a, 0)) ++
  [(R32 0x00000001 0xffffffff, 0), (R32 0xbfc00000 0xdeadbeef, 0), (R32 0x7f800001 1, 0)]

/-- Operands of `sqrt`: the specials, its costliest input (`0x40`), and a few roots
(`4`, `2^-1074`, the largest subnormal and normal, `1 + 2^-52`). -/
def sqrtArgs : List (Bits × Bits) :=
  specialArgs ++ ([0x40, 0x4010000000000000, 0x1, 0x000fffffffffffff, 0x7fefffffffffffff,
    0x3ff0000000000001].map fun n => (H n, 0))

/-- Operands of `sqrtf`: the specials, its costliest input (`0x2`, also with the high half
set), and `4`. -/
def sqrtfArgs : List (Bits × Bits) :=
  specialArgs32 ++ [(R32 0x2 0, 0), (R32 0x2 0xffffffff, 0), (R32 0x40800000 0, 0),
    (R32 0x7f7fffff 0xdeadbeef, 0)]

/-- Operands of `cbrt`: the specials, its costliest input (`0x40`, a subnormal whose
normalization takes its last four steps), exact cubes (`8`, `-27`, `3e6³`), and values next
to a cube or at the ends of the range. -/
def cbrtArgs : List (Bits × Bits) :=
  specialArgs ++ [(0x40, 0), (0x1, 0), (0x4020000000000000, 0), (0xc03b000000000000, 0),
    (0x43f76b344f2a78c0, 0), (0x401fffffffffffff, 0), (0x7fefffffffffffff, 0),
    (0x800fffffffffffff, 0), (0x0010000000000000, 0), (0x3fefffffffffffff, 0)]

/-- Operands of `cbrtf`: the specials, its costliest input (`0x3`, also with the high half
set), exact cubes (`8`, `-27`), and values next to a cube. -/
def cbrtfArgs : List (Bits × Bits) :=
  specialArgs32 ++ [(R32 0x3 0, 0), (R32 0x1 0xffffffff, 0), (R32 0x41000000 0, 0),
    (R32 0xc1d80000 0xdeadbeef, 0), (R32 0x40ffffff 0, 0), (R32 0x7f7fffff 0xffffffff, 0),
    (R32 0x807fffff 0, 0)]

/-- A register with random high bits one time in two. -/
def reg32 (x : BitVec 32) : Gen Bits := do
  let hi ← if ← bool then pure (← u64).toNat else pure 0
  return R32 x.toNat hi

def pair32 : Gen (Bits × Bits) := do
  let (a, b) ← Ieee754.Gen32.pair
  return (← reg32 a, ← reg32 b)

/-- `fmodf`'s inputs that use exactly the bound (the costliest, 88: `program-test`'s
`worst_cu`), the longest reductions, two subnormals, and dirty high halves. -/
def fmodfWorst : List (Bits × Bits) :=
  [(R32 0x7f000100, R32 0x7fffff), (R32 0x7f7fffff, R32 0x1), (R32 0x7f7fffff, R32 0x00800000),
   (R32 0x007fffff, R32 0x3), (R32 0x7f000100 0xdeadbeef, R32 0x7fffff 0xffffffff)]

/-- `fmodf`'s operands: `pair32`, ordered one time in two so that `|x| ≥ |y|`. -/
def fmodfPair : Gen (Bits × Bits) := do
  let (a, b) ← pair32
  if (← bool) && a.toNat % 2 ^ 31 < b.toNat % 2 ^ 31 then return (b, a) else return (a, b)
/-- The worst-case inputs of `__addsf3` and `__subsf3`, which use exactly the bound: the
`worst_cu` scenarios of `program-test/src/builtins/{addsf3,subsf3}.rs` and the inputs of
`Addsf3/Worst.lean` and `Subsf3/Worst.lean` (a cancellation down to `2^37`, subnormal
result), and the same with the high halves set. -/
def addsfWorst : List (Bits × Bits) :=
  [(R32 0x01000000, R32 0x80ffffff), (R32 0x01000000 0xdeadbeef, R32 0x80ffffff 0x12345678)]

def subsfWorst : List (Bits × Bits) :=
  [(R32 0x01000000, R32 0x00ffffff), (R32 0x01000000 0xdeadbeef, R32 0x00ffffff 0x12345678)]

/-- The worst-case inputs of `fdimf` (`Fdimf/Worst.lean`, the `worst_cu` scenario of
`program-test/src/builtins/fdimf.rs`: `__subsf3`'s), with the high halves zero and set, and
the same cancellation on two negative operands (`worst_cu_neg`, 2 CUs less). -/
def fdimfWorst : List (Bits × Bits) :=
  subsfWorst ++ [(R32 0x80ffffff, R32 0x81000000)]

/-- f64 inputs of `__truncdfsf2` at its rounding points (`f64ForF32`) and the specials. -/
def truncArgs : List (Bits × Bits) :=
  specialArgs ++ ([0x3ff0000010000000, 0x3ff0000030000000, 0x47effffff0000000,
    0x47efffffefffffff, 0x3690000000000000, 0x3690000000000001, 0x36a8000000000000,
    0x36b4000000000000, 0x380ffffff0000000, 0x3810000000000000, 0x368fffffffffffff,
    0xb690000000000001].map fun n => (H n, 0))

/-- f32 operands at the f32 round-to-integer libcalls' decisions: `±0.25`, `±0.5`, `±0.75`,
the largest float below 1, `±1`, `±1.5`, `±2.5`, the largest below 2, `2^23 - 0.5`, `2^23`,
`2^23 + 1` (both signs), the smallest subnormal, and a few with the high half set. The
`worst_cu` operands are among them (`-0.25`, `1.5`). -/
def roundEdges32 : List (Bits × Bits) :=
  ([0x3e800000, 0xbe800000, 0x3f000000, 0xbf000000, 0x3f400000, 0xbf400000, 0x3f7fffff,
    0xbf7fffff, 0x3f800000, 0xbf800000, 0x3fc00000, 0xbfc00000, 0x40200000, 0xc0200000,
    0x3fffffff, 0xbfffffff, 0x4affffff, 0xcaffffff, 0x4b000000, 0xcb000000, 0x4b000001,
    0xcb000001, 0x00000001, 0x80000001].map fun n => (R32 n, 0)) ++
  [(R32 0xc0200000 0xdeadbeef, 0), (R32 0x3f400000 0xffffffff, 0),
   (R32 0x7f800001 0x12345678, 0), (R32 0xf149f2ca 0xffffffff, 0)] ++ specialArgs32
/-- Operands of `__divsf3` beyond the specials: the worst input of `Divsf3/Worst.lean`
(`0x104 / 0x38500000`, an exact subnormal quotient), subnormal operands (both, with the
longest normalizations), subnormal results and their ties, overflow, and the high halves
set. -/
def divsf3Args : List (Bits × Bits) :=
  specialPairs32 ++
  [(R32 0x104, R32 0x38500000), (R32 0x100, R32 0x387fffff), (R32 0x1, R32 0x1),
   (R32 0x100, R32 0x100), (R32 0x1, R32 0x7fffff), (R32 0x7fffff, R32 0x1),
   (R32 0x3, R32 0x40000000), (R32 0x5, R32 0x40000000), (R32 0x00ffffff, R32 0x40000000),
   (R32 0x1, R32 0x3fffffff), (R32 0x7f7fffff, R32 0x1), (R32 0x7f7fffff, R32 0x3f000000),
   (R32 0x00800000, R32 0x7f7fffff), (R32 0x3f800000, R32 0x40400000),
   (R32 0xc1100000 0xdeadbeef, R32 0x40800000 0x21524110),
   (R32 0x00000001 0xdeadbeef, R32 0x00000003 0x21524110)]
/-- Operands of `__mulsf3`: the binary32 specials, its costliest inputs (a normal times a
subnormal of one significant bit, with a subnormal result: every step of the normalization
and the sticky shift), ties and carries of normal and subnormal results, overflow, and a
few with the high halves set. -/
def mulsf3Args : List (Bits × Bits) :=
  specialPairs32 ++ ([(0x3fc00000, 0x00000001), (0x00000001, 0x3fc00000), (0x3f800001, 0x3fc00000),
    (0x3faaaaae, 0x3fc00000), (0x3fb50f52, 0x3fb4fa95), (0x7eb50f52, 0x4034fa95),
    (0x00800000, 0x33800000), (0x00800000, 0x33800001), (0x00800000, 0x337fffff),
    (0x007fffff, 0x3f800001), (0x00000001, 0x72000000), (0x7f7fffff, 0x7f7fffff),
    (0x007fffff, 0x80000001)].map fun (a, b) => (R32 a, R32 b)) ++
  [(R32 0x3fc00000 0xdeadbeef, R32 0x00000001 0xffffffff),
   (R32 0x7f800001 0x12345678, R32 0x3f800000 0x80000000),
   (R32 0x80000000 0xffffffff, R32 0x7f800000 0xffffffff)]

/-! ### `__powisf2`: an f32 base and an `i32` exponent in the low half of `r2` -/

/-- The exponents of `__powisf2`'s fixed inputs: `0`, `±1`, `±2`, `±3`, `10`, `i32::MAX`,
`i32::MIN`, `-i32::MAX`, sign-extended, and a few with garbage in the high half. -/
def powisfExps : List Bits :=
  [0, 1, 2, 3, 10, 0x7fffffff, H (2 ^ 64 - 1), H (2 ^ 64 - 2), H (2 ^ 64 - 3),
   H (2 ^ 64 - 2 ^ 31), H (2 ^ 64 - 2 ^ 31 + 1), R32 3 0xdeadbeef, R32 0xfffffffe 0x12345678,
   R32 0 0xffffffff, R32 0x80000001 0]

/-- The kernel-run input of `powisf2_not_cu` (`a = 1.5`, `b = 1`), the costliest input found
(`proof-aid worst powisf2`: `0x3f7ffffd`, `-(2^31 - 1)`), long chains, and every binary32
special base (also with the high half set) with every exponent of `powisfExps`. -/
def powisfArgs : List (Bits × Bits) :=
  [(R32 0x3fc00000, H 1), (R32 0x3f7ffffd, H 0x80000001), (R32 0x7fffff, H 2),
   (R32 0x3f800001, H 0x7fffffff), (R32 0x3f800001, H 0x80000001),
   (R32 0x3f7fffff 0xdeadbeef, H 0x80000001), (R32 0x1 0xffffffff, H 1)] ++
  ((Ieee754.Gen32.specials.toList.map (R32 ·)) ++ [R32 0x3fc00000 0xdeadbeef, R32 0x7f800001 0xffffffff]).flatMap
    fun a => powisfExps.map fun b => (a, b)

/-- A base from `f32` or near 1 (long chains stay finite), random high bits one time in two;
an exponent small or any `i32`, with random high bits one time in three. -/
def powisfGen : Gen (Bits × Bits) := do
  let a ← if ← bool then reg32 (← Ieee754.Gen32.f32) else do
    let d ← bits (← below 24)
    let m := if ← bool then 0x3f800000 + d else 0x3f800000 - d
    reg32 (BitVec.ofNat 32 (if ← bool then m + 2 ^ 31 else m))
  let b : Nat ← if ← bool then pure (← below 64) else bits 32
  let b := if ← bool then b else 2 ^ 32 - b
  let hi ← if (← below 3) == 0 then pure ((← u64).toNat % 2 ^ 32)
    else pure (if b % 2 ^ 32 ≥ 2 ^ 31 then 2 ^ 32 - 1 else 0)
  return (a, R32 b hi)

/-! ### `fmaf` -/

/-- `fmaf`'s inputs: every triple of a few binary32 specials and edges (zeros, infinities, a
NaN, the subnormal and normal edges, `1`), its costliest input (`2^-126 · 2^-100 - 0`), a
cancellation to a subnormal, and some with the high halves set. -/
def fmafFixed (pc : Nat) : List Input :=
  let vs : List Nat := [0x00000000, 0x80000000, 0x7f800000, 0xff800000, 0x7fc00000, 0x00000001,
    0x007fffff, 0x00800000, 0x3f800000, 0xbf800001, 0x7f7fffff]
  let three (a b c : Bits) (full := true) :=
    regInput pc s!"({hex a}, {hex b}, {hex c})" [a, b, c] (full := full)
  (vs.flatMap fun a => vs.flatMap fun b => vs.map fun c => three (R32 a) (R32 b) (R32 c) false) ++
  [three (R32 0x00800000) (R32 0x0d800000) (R32 0x80000000),
   three (R32 0x00800000 0xffffffff) (R32 0x0d800000 0xdeadbeef) (R32 0x80000000 0x12345678),
   three (R32 0x00800000) (R32 0x3f400000) (R32 0x80600001),
   three (R32 0x3fc00000 0xffffffff) (R32 0x40000000 0x1) (R32 0xbf800000 0xffffffff),
   three (R32 0x7f800000 0xffffffff) (R32 0x00000000 0xffffffff) (R32 0x3f800000 0xffffffff)]

def fmafGen (pc : Nat) : Gen Input := do
  let (a, b, c) ← Ieee754.FmaGen.triple32
  let (a, b, c) := (← reg32 a, ← reg32 b, ← reg32 c)
  return regInput pc s!"({hex a}, {hex b}, {hex c})" [a, b, c] (full := false)

/-! ### `fma` -/

/-- `fma`'s inputs: every triple of a few binary64 specials and edges (zeros, infinities, a
NaN, the subnormal and normal edges, `1`), its costliest input (a subnormal `z` just above
a product, `Fma/Worst.lean`), and a cancellation to a subnormal. -/
def fmaFixed (pc : Nat) : List Input :=
  let vs : List Nat := [0x0, 0x8000000000000000, 0x7ff0000000000000, 0xfff0000000000000,
    0x7ff8000000000000, 0x1, 0x000fffffffffffff, 0x0010000000000000, 0x3ff0000000000000,
    0xbff0000000000001, 0x7fefffffffffffff]
  let three (a b c : Bits) (full := true) :=
    regInput pc s!"({hex a}, {hex b}, {hex c})" [a, b, c] (full := full)
  (vs.flatMap fun a => vs.flatMap fun b => vs.map fun c => three (H a) (H b) (H c) false) ++
  [three (H 0x1f625a23d31fa3df) (H 0x1f606d9d380627e1) (H 0x800000012d7de3bf),
   three (H 0x0010000000000000) (H 0x3fe8000000000000) (H 0x800c000000000001),
   three (H 0x3ff0000000000001) (H 0x3ff0000000000001) (H 0xbff0000000000002)]

def fmaGen (pc : Nat) : Gen Input := do
  let (a, b, c) ← Ieee754.FmaGen.triple
  return regInput pc s!"({hex a}, {hex b}, {hex c})" [a, b, c] (full := false)

/-! ### The f32 integer conversions -/

/-- f32 inputs of `__fixunssfdi`/`__fixsfdi`: the specials, the integer and saturation
edges (`±1`, `±2^63`, `±2^64` and their neighbours), and a few with the high half set. -/
def fixArgs32 : List (Bits × Bits) :=
  specialArgs32 ++ ([0x3f800000, 0xbf800000, 0x3f7fffff, 0x3fffffff, 0x5effffff, 0x5f000000,
    0xdf000000, 0xdf000001, 0x5f7fffff, 0x5f800000, 0xdf800000, 0x4b000001].map fun n => (R32 n, 0)) ++
  [(R32 0x5f7fffff 0xffffffff, 0), (R32 0xdeffffff 0x80000000, 0)]

/-- Integer inputs of the integer-to-f32 conversions: `0`, `1` (every normalization step),
`2^31` (every step of the upper search), the rounding ties and the saturation edges. -/
def intArgs32 : List (Bits × Bits) :=
  ([0, 1, 3, 2 ^ 24 - 1, 2 ^ 24, 2 ^ 24 + 1, 2 ^ 24 + 3, 2 ^ 25 + 3, 2 ^ 31 - 1, 2 ^ 31,
    2 ^ 31 + 2 ^ 7, 2 ^ 31 + 3 * 2 ^ 7, 2 ^ 32 - 1, 2 ^ 32, 2 ^ 62 + 2 ^ 38, 2 ^ 62 + 2 ^ 38 + 1,
    2 ^ 63 - 1, 2 ^ 63, 2 ^ 63 + 2 ^ 39, 2 ^ 63 + 2 ^ 39 + 1, 2 ^ 63 + 3 * 2 ^ 39, 2 ^ 64 - 1,
    2 ^ 64 - 2 ^ 31, 2 ^ 64 - 2 ^ 32 - 1, 2 ^ 64 - 2 ^ 24 - 3].map fun n => (H n, 0)) ++
  [(R32 0 0xffffffff, 0), (R32 3 0xdeadbeef, 0), (R32 0xffffffff 0x12345678, 0),
   (R32 0x80000000 0, 0), (R32 0xfffffffd 0, 0)]

/-! ### The conversions to the 128-bit integers -/

/-- f64 inputs of `__fixunsdfti`/`__fixdfti`: the specials, and the integer and
saturation edges `±1`, `±2^64` (where the result needs a second word), `±2^127`, `±2^128`
and their neighbours. -/
def fixArgs128 : List (Bits × Bits) :=
  specialArgs ++ ([0x3ff0000000000000, 0x3fefffffffffffff, 0x43efffffffffffff,
    0x43f0000000000000, 0x43f0000000000001, 0x47dfffffffffffff, 0x47e0000000000000,
    0x47efffffffffffff, 0x47f0000000000000].flatMap fun n => [(H n, 0), (H (n + 2 ^ 63), 0)])

/-- f32 inputs of `__fixunssfti`/`__fixsfti`: the specials, the edges `±1`, `±2^64`,
`±2^127` and their neighbours, `±f32::MAX`, and a few with the high half set. -/
def fixArgs32x128 : List (Bits × Bits) :=
  specialArgs32 ++ ([0x3f800000, 0x3f7fffff, 0x5f7fffff, 0x5f800000, 0x5f800001, 0x7effffff,
    0x7f000000, 0x7f7fffff].flatMap fun n => [(R32 n, 0), (R32 (n + 2 ^ 31), 0)]) ++
  [(R32 0x5f800001 0xffffffff, 0), (R32 0xdf800001 0x80000000, 0), (R32 0xff800000 0x1234, 0)]

/-! ### The 128-bit integer to float conversions (`r2:r1`) -/

/-- `(lo, hi)` of `x < 2^128`. -/
def halves (x : Nat) : Bits × Bits := (H (x % 2 ^ 64), H (x / 2 ^ 64 % 2 ^ 64))

/-- `u128`/`i128` inputs of `__floatuntidf`, `__floattidf`, `__floatuntisf`, `__floattisf`:
the `program-test` scenarios (`program-test/src/builtins/floatuntidf.rs` and its twins;
`2^64` and `-2^64` are the worst inputs), the rounding ties of both formats with and
without a sticky bit in the low half, and the edges. -/
def int128Args : List (Bits × Bits) :=
  let us : List Nat := [0, 1, 3, 2 ^ 53 + 1, 2 ^ 63, 2 ^ 64 - 1, 2 ^ 64, 2 ^ 64 + 1,
    2 ^ 64 + 2 ^ 11, 2 ^ 64 + 2 ^ 11 + 1, 2 ^ 64 + 3 * 2 ^ 11, 0x0012_3456_789A_BCDE_F012_3456,
    2 ^ 127 + 2 ^ 74, 2 ^ 127 + 2 ^ 74 + 1, 2 ^ 127 + 2 ^ 74 - 1, 2 ^ 100 - 1, 2 ^ 128 - 1,
    5 * 2 ^ 64 + 2 ^ 63 + 1, 2 ^ 88 + 2 ^ 64, 2 ^ 88 + 2 ^ 64 + 1, 2 ^ 120 + 2 ^ 96,
    2 ^ 120 + 2 ^ 96 + 1, 2 ^ 89 + 2 ^ 65 + 2 ^ 31, 2 ^ 89 - 1, 2 ^ 89, 2 ^ 127 - 1,
    2 ^ 128 - 2 ^ 103, 2 ^ 128 - 2 ^ 103 - 1, 2 ^ 128 - 2 ^ 104]
  (us ++ us.map fun u => (2 ^ 128 - u) % 2 ^ 128).map halves

def int128Gen : Gen (Bits × Bits) := do
  return halves (← Ieee754.GenInt128.u128Arg).toNat

/-! ### 128-bit inputs (`a = r2:r1`, `b = r4:r3`) -/

def lo64 (x : Nat) : BitVec 64 := H (x % 2 ^ 64)
def hi64 (x : Nat) : BitVec 64 := H (x / 2 ^ 64 % 2 ^ 64)

def edges128 : List Nat :=
  [0, 1, 2, 3, 7, 2 ^ 32 - 1, 2 ^ 32, 2 ^ 32 + 1, 2 ^ 63 - 1, 2 ^ 63, 2 ^ 64 - 1, 2 ^ 64,
   2 ^ 64 + 1, 2 ^ 96 - 1, 2 ^ 96, 2 ^ 127 - 1, 2 ^ 127, 2 ^ 127 + 1, 2 ^ 128 - 2, 2 ^ 128 - 1,
   0x1234_5678_9ABC_DEF0_1122_3344_5566_7788]

/-- The `CASES` of `program-test/src/builtins/udivti3.rs` (shared with `umodti3.rs`):
`(n, d)`. They include `proved_worst_udiv` and `proved_worst_umod`, the inputs proved to need
244 and 253 CUs (`Builtins/Udivti3/Worst.lean`, `Umodti3/Worst.lean`). -/
def divCases : List (Nat × Nat) := [
  (0x64, 0x7), (0xFFFF_FFFF_FFFF_FFFF, 0x3),
  (0x10_0000_0000_0000_0000_0000_3039, 0x3E8),
  (2 ^ 128 - 1, 0xFFFF_FFFF), (2 ^ 128 - 1, 0xDE0_B6B3_A764_0000),
  (0x8000_0000_0000_0001_0000_0000_0000_0005, 0x1_0000_0000_0000_0001),
  (2 ^ 128 - 1, 2 ^ 128 - 1),
  (0x1_0000_0000_0000_0000_0000, 0x10_0000_0000_0000_0000_0000_0000),
  (2 ^ 128 - 1, 0x1), (2 ^ 128 - 1, 0x1_0000_0000_0000_0000),
  (0x1_8EE9_0FF6_C373_E0EE_4E3F_0AD2, 0xDB4_DA5F_49F8_B478),
  (0x8000_0000_0000_0000_0000_0001, 0x8000_0000_0000_0000_0000_0000),
  (0x8000_0000_0000_0000_0000_0000, 0x8000_0000_0000_0000_0000_0000),
  (0x1234_5678_9ABC_DEF0_1122_3344_5566_7788, 0x1234_5678_9ABC_DEF0_1122_3344_5566_7787),
  (2 ^ 128 - 1, 2 ^ 128 - 2), (2 ^ 128 - 1, 0x8000_0000_0000_0000_0000_0000_0000_0000),
  (0xAC85_A081_0625_55D6_7C6A_A3A6_40C7, 0xAC85_A081_9378_6CCC_DB21),
  (0x33B_2E3C_A30B_AE79_87D0_803C_E7FF_FFFF, 0x33B_2E3C_9FD0_803C_E800_0000),
  (0xFFFF_FFFF_FFFF_FFFB_FFFF_FFFF_FFFF_FFFF, 0x8000_0000_0000_0000_0000_0000),
  (0x4000_0000_5FFF_FFFE_C000_0000_8000_0000, 0x4000_0000_7FFF_FFFF),
  (0x3FFF_FFFF_FFFF_FFFE_0000_0001, 0x4000_0000_7FFF_FFFF),
  (0x4000_0000_7FFF_FFFE_FFFF_FFFF_FFFF_FFFF, 0x4000_0000_7FFF_FFFF),
  (0xFFFD_074D_BFA6_D798_4E7D_786A_2AF6_9FBF, 0x4000_0007_7FFF_FFFF_F047_F4C1),  -- proved_worst_udiv
  (0xFFFF_FFFC_BFFF_FFEA_2DCB_06DF_3076_19A0, 0x4000_0000_7FFF_FFFD_1CA4_F0DB),  -- proved_worst_umod
  (0x20_0000_0000_0000_0000_0000_6079, 0x10_0000_0000_0000_0000_0000_3039),
  (0x2468_ACF1_0000_0000_0000_0000, 0x1234_5678_FFFF_FFFF_FFFF_FFFF),
  (0x2468_ACF1_FFFF_FFFF_FFFF_FFFF, 0x1234_5678_FFFF_FFFF_FFFF_FFFF),
  (2 ^ 128 - 1, 0x8000_0000_0000_0000_0000_0001),
  (0xFF_FFFF_FFFF_FFFF_FFFF_FFFF_FFFF_FFFF, 0x80_0000_0000_0000_0000_0003),
  (0x100_0000_0000_0000_0000_0000_0000_0000, 0x80_0000_0000_0000_0000_0003),
  (0x100_0000_0000_0000_0000_0000_0000_0000, 0x80_0000_0000_0000_0000_0000)]

/-- An `i128` as its two's complement bits. -/
def tc (x : Int) : Nat := (x % 2 ^ 128).toNat

/-- The `CASES` of `program-test/src/builtins/divti3.rs` (shared with `modti3.rs`): `(a, b)` as
`i128`s, then the costliest inputs found for `__divti3` and `__modti3`
(`Builtins/Divti3/Worst.lean`, `Builtins/Modti3/Worst.lean`). `edges128` adds `b = 0` and
`i128::MIN / -1`, which Rust never passes but the specs define. -/
def sdivCases : List (Nat × Nat) := [
  (100, 7), (tc (-100), 7), (100, tc (-7)), (tc (-100), tc (-7)),
  (tc (-0x1000_0000_0000_0000_0000_0000_0000), 0x1_0000_0000), (0, tc (-3)),
  (tc (-0x1_0000_0000_0000_0000_0000), 0x10_0000_0000_0000_0000_0000_0000),
  (tc (-0x7FFF_FFFF_FFFF_FFFF_FFFF_FFFF_FFFF_FFFF), 0xFFFF_FFFF),
  (0x7FFF_FFFF_FFFF_FFFF_FFFF_FFFF_FFFF_FFFF, tc (-0xDE0_B6B3_A764_0000)),
  (tc (-0x1234_5678_9ABC_DEF0_1122_3344_5566_7788), 0x1234_5678_9ABC_DEF0_1122_3344_5566_7787),
  (tc (-0xAC85_A081_0625_55D6_7C6A_A3A6_40C7), tc (-0xAC85_A081_9378_6CCC_DB21)),
  (tc (-0x4000_0000_7FFF_FFFE_FFFF_FFFF_FFFF_FFFF), 0x4000_0000_0000_0000_0001),
  (0x4000_0000_7FFF_FFFE_FFFF_FFFF_FFFF_FFFF, tc (-0x4000_0000_7FFF_FFFF)),
  (2 ^ 127, 1), (2 ^ 127, tc (-2)), (2 ^ 127, 2 ^ 127), (2 ^ 127 - 1, 2 ^ 127),
  (2 ^ 127, 2 ^ 127 - 1), (tc (-1), 2 ^ 127),
  (0x8086_AB83_179A_E25A_0000_0000_0000_0000, 0x80_0005_7FFF_FFFF_FFFF_FFF3),
  (0x8086_AB83_179A_E25A_0000_0000_0000_0000, tc (-0x80_0005_7FFF_FFFF_FFFF_FFF3)),
  (2 ^ 127, 0x4024_2031_EC2C_A713_651D_06EC),  -- divti3 worst
  (2 ^ 127, tc (-0x4024_2031_EC2C_A713_651D_06EC))]  -- modti3 worst

/-- The scenarios of `program-test/src/builtins/multi3.rs` (`i128`, two's complement). -/
def multi3Cases : List (Nat × Nat) :=
  [(0x1111_2222_3333_4444, 3), (2 ^ 100, 3), (2 ^ 128 - 2 ^ 100, 3), (2 ^ 127 - 1, 2)]

def wide (pc : Nat) (a b : Nat) (d : Nat := 1) (full := true) : Input :=
  regInput pc s!"(0x{String.ofList (Nat.toDigits 16 a)}, 0x{String.ofList (Nat.toDigits 16 b)}){if d = 1 then "" else s!" at depth {d}"}"
    [lo64 a, hi64 a, lo64 b, hi64 b] d full

def wideFixed (pc : Nat) (cases : List (Nat × Nat)) (depths : List Nat := [2, 5, 63]) :
    List Input :=
  cases.map (fun (a, b) => wide pc a b) ++
  (depths.flatMap fun d => cases.take 3 |>.map fun (a, b) => wide pc a b d) ++
  (edges128.flatMap fun a => edges128.map fun b => wide pc a b (full := false))

/-- A 128-bit operand of random width, sometimes near a power of two. -/
def u128 : Gen Nat := do
  let w ← below 129
  let v := ((← u64).toNat * 2 ^ 64 + (← u64).toNat) % 2 ^ w
  match ← below 4 with
  | 0 => return (v ||| 2 ^ w / 2) % 2 ^ 128
  | 1 => return (2 ^ w - 1 - (← below 3)) % 2 ^ 128
  | _ => return v

def wideGen (pc : Nat) : Gen Input := do
  let a ← u128
  let b ← match ← below 4 with
    | 0 => pure ((a + 2 ^ 128 - (← below 5)) % 2 ^ 128)          -- close to `a`
    | 1 => pure (a / 2 ^ (← below 128) + (← below 3))           -- `a` shifted
    | _ => u128
  return wide pc a b (full := false)

/-! ### Memory inputs (`r1`, `r2`, `r3`) -/

def memLens : List Nat :=
  [0, 1, 2, 3, 4, 7, 8, 9, 15, 16, 17, 24, 31, 32, 33, 40, 63, 64, 65, 255, 256, 1000,
   2749, 2750, 2999, 3000, 4096, 8192]

/-- The large length: 64 KiB (`memOpCost` 262). -/
def big : Nat := 2 ^ 16

/-- An input region large enough for two disjoint `n`-byte ranges and some slack (a
multiple of 8, at least 48). -/
def inLenFor (n : Nat) : Nat := (2 * n + 64 + 7) / 8 * 8

/-- The stack address `off` bytes into the callee's own frame (depth 1). -/
def calleeFrame (off : Nat) : Nat := stackBase + stackFrameSize + off

/-- `[a, a + n)` lies in one region of `v3Regions (inLenFor n)` and the pre admits it: the
heap, the input region or the caller's stack frame (not the callee's own frame, which
`OffScratch` excludes; `scratchInputs`). -/
def fits (a n : Nat) : Bool :=
  (stackBase ≤ a && a + n ≤ stackBase + 4096) || (heapBase ≤ a && a + n ≤ heapBase + 32768) ||
    (inputBase ≤ a && a + n ≤ inputBase + inLenFor n)

/-- Named pointer pairs `(dst, src)` for a length `n` (those whose ranges fit): heap and
input, aligned and unaligned, the caller's stack frame, the end of the heap. -/
def ptrPairs (n : Nat) : List (String × Nat × Nat) :=
  [("heap+0 <- heap+n+16", heapBase, heapBase + n + 16),
   ("input+8 <- heap+5", inputBase + 8, heapBase + 5),
   ("stack0+16 <- heap+9", stackBase + 16, heapBase + 9),
   ("heap+3 <- heap+n+21", heapBase + 3, heapBase + n + 21),
   ("heap+1 <- input+0", heapBase + 1, inputBase),
   ("input+16 <- input+n+24", inputBase + 16, inputBase + n + 24),
   ("input+n+7 <- input+1", inputBase + n + 7, inputBase + 1),
   ("heap+2 <- stack0+4", heapBase + 2, stackBase + 4),
   ("heap end <- heap+0", heapBase + 32768 - n, heapBase)].filter fun (_, d, s) =>
    fits d n && fits s n && (d + n ≤ s || s + n ≤ d)

/-- Three of `ptrPairs n`, a different three for each length (the `k`-th in `memLens`). -/
def ptrSel (k n : Nat) : List (String × Nat × Nat) :=
  let ps := ptrPairs n
  (List.range 3).filterMap fun j => ps[(3 * k + j) % ps.length]?

def memInput (pc : Nat) (label : String) (n : Nat) (m : Mem) (args : List (BitVec 64))
    (d : Nat := 1) (full := false) : Input :=
  { label, s := callState pc d (inLenFor n) m args, full }

/-- The lengths with their index in `memLens`. -/
def memLensIdx : List (Nat × Nat) := memLens.zipIdx

/-- Fixed inputs for a copy (`memcpy`, `memmove`): every length with three pointer pairs
and `extra n` (the overlaps the pre allows), a 1 MiB copy, and calls at depth 5 and 63. -/
def copyFixed (pc : Nat) (extra : Nat → List (String × Nat × Nat)) : List Input :=
  (memLensIdx.flatMap fun (n, k) => (ptrSel k n ++ extra n).zipIdx.map fun ((l, d, s), j) =>
    memInput pc s!"n={n} {l}" n (fillMem n.toUInt64) [H d, H s, H n] (full := j == 0)) ++
  [memInput pc s!"n={big} input <- input" big (fillMem 7)
      [H (inputBase + big + 8), H inputBase, H big] (full := true),
   memInput pc "n=40 heap <- heap at depth 5" 40 (fillMem 9) [H heapBase, H (heapBase + 100), H 40] 5
     true,
   memInput pc "n=3000 heap <- input at depth 63" 3000 (fillMem 9)
      [H heapBase, H inputBase, H 3000] 63 true]

/-- A random pointer for an `n`-byte range, at call depth 1: in the heap, the input
region (`inLenFor n` bytes), the caller's frame, or the callee's own frame or the one
above it (the pre rejects those: the draw is dropped); aligned to 8 half of the time. -/
def ptrGen (n : Nat) : Gen Nat := do
  let al ← bool
  let align (o : Nat) := if al then o / 8 * 8 else o
  let input : Gen Nat := do return inputBase + align (← below (inLenFor n - n + 1))
  match ← below 6 with
  | 0 | 1 => if n ≤ 32768 then return heapBase + align (← below (32768 - n + 1)) else input
  | 2 | 3 => input
  | 4 => if n ≤ 4096 then return stackBase + align (← below (4096 - n + 1)) else input
  | _ => if n ≤ 4096 then return calleeFrame (align (← below (8192 - n + 1))) else input

/-- A random length: mostly at most 40 (the inline paths and both `memcmp` loops), around
multiples of 64, up to 300, and around the `memOpCost` step at 2750. -/
def lenGen : Gen Nat := do
  match ← below 8 with
  | 0 | 1 | 2 | 3 => below 41
  | 4 => return 64 * (← below 5) + (← below 3)
  | 5 => return 2740 + (← below 280)
  | 6 => below 301
  | _ => return [0, 1, 2, 3, 8, 32, 33][← below 7]!

/-- A random copy: `dst`, `src`, `n`; overlapping (with `dst - src` small) a quarter of
the time. -/
def copyGen (pc : Nat) : Gen Input := do
  let n ← lenGen
  let src ← ptrGen n
  let dst ← if (← below 4) == 0 then do
      let δ := (← below (2 * min n 16 + 3) : Nat)
      pure (src + δ - min n 16 - 1)
    else ptrGen n
  let seed ← u64
  return memInput pc s!"n={n} dst={hex (H dst)} src={hex (H src)} seed={seed}" n (fillMem seed)
    [H dst, H src, H n]

def memsetFixed (pc : Nat) : List Input :=
  (memLensIdx.flatMap fun (n, k) => (ptrSel k n).zipIdx.map fun ((l, d, _), j) =>
    let c := [0x00, 0xff, 0x1234_5678_9abc_de5a][(k + j) % 3]!
    memInput pc s!"n={n} {(l.splitOn " <-")[0]!} c={hex (H c)}" n (fillMem n.toUInt64)
      [H d, H c, H n] (full := j == 0)) ++
  [memInput pc s!"n={big} input" big (fillMem 7) [H (inputBase + 8), H 0xa5, H big] (full := true),
   memInput pc "n=40 heap at depth 5" 40 (fillMem 9) [H heapBase, H 7, H 40] 5 true,
   memInput pc "n=3000 input at depth 63" 3000 (fillMem 9) [H inputBase, H 7, H 3000] 63 true]

def memsetGen (pc : Nat) : Gen Input := do
  let n ← lenGen
  let dst ← ptrGen n
  let c ← u64
  let seed ← u64
  return memInput pc s!"n={n} dst={hex (H dst)} c={hex (H c.toNat)} seed={seed}" n (fillMem seed)
    [H dst, H c.toNat, H n]

/-- The worst input of `Memcmp/Worst.lean` for `1 ≤ n ≤ 32` (the first difference at the
last byte, or at the last byte of the last word the word loop compares), as in
`memcmpWorstState`. -/
def cmpWorst (pc n : Nat) : Input :=
  let d := if n < 8 then n - 1 else 8 * (n / 8) - 1
  { label := s!"n={n} worst (memcmpWorstMem {d})", full := true,
    s := { Builtins.Mem.memEntry pc 10000000 0x300000000 0x300000040 (H n) 0 with
      mem := Builtins.Mem.memcmpWorstMem d } }

/-- Fixed inputs for a comparison: for each length, three pointer pairs with equal ranges
and a difference at the first and at the last byte; equal and shifted pointers; the worst
input of each length up to 32; a 1 MiB compare and calls at depth 5 and 63. -/
def cmpFixed (pc : Nat) : List Input :=
  (memLensIdx.flatMap fun (n, k) =>
    ((ptrSel k n).zipIdx.flatMap fun ((l, a, b), j) =>
      [("eq", n, 0), ("ne first", 0, 0x80), ("ne last", n - 1, 0x01)].map fun (kd, d, v) =>
        memInput pc s!"n={n} {l} {kd}" n (copyWith n.toUInt64 b a n d v)
          [H a, H b, H n] (full := j == 0 && kd == "eq")) ++
    [memInput pc s!"n={n} a = b" n (fillMem 3) [H heapBase, H heapBase, H n],
     memInput pc s!"n={n} a = b + 1" n (fillMem 3) [H (heapBase + 1), H heapBase, H n]] ++
    (if 1 ≤ n ∧ n ≤ 32 then [cmpWorst pc n] else [])) ++
  [memInput pc s!"n={big} eq" big
      (copyWith 5 (inputBase + big + 8) inputBase big 0 0)
      [H inputBase, H (inputBase + big + 8), H big] (full := true),
   memInput pc "n=40 ne at 39, depth 5" 40 (copyWith 9 (heapBase + 100) heapBase 40 39 1)
      [H heapBase, H (heapBase + 100), H 40] 5 true,
   memInput pc "n=3000 eq, depth 63" 3000 (copyWith 9 inputBase heapBase 3000 0 0)
      [H heapBase, H inputBase, H 3000] 63 true]

def cmpGen (pc : Nat) : Gen Input := do
  let n ← lenGen
  let a ← ptrGen n
  let b ← ptrGen n
  let seed ← u64
  let d ← below (n + 1)
  let v : Nat ← do if (← below 3) == 0 then pure 0 else pure (1 + (← below 255))
  return memInput pc s!"n={n} a={hex (H a)} b={hex (H b)} diff {v} at {d} seed={seed}" n
    (copyWith seed b a n d (BitVec.ofNat 8 v)) [H a, H b, H n]

/-- Inputs the pre must exclude: pointer argument `k` (`1` or `2`; `r3` is the length)
in the stack scratch (`OffScratch`), at depth 1 (`r10 = calleeFrame 4096`), the other
pointer in the heap: `r10 - 16` (where the example program's `memcmp` spills `r1`),
`r10 - 4` (the harness's own result slot), the frame's first byte, a range across the top
of the caller's frame into the callee's, and the frame above the callee's. `mid` is the
middle argument when `k = 1` has no partner (`memset`'s fill byte), or `none`. -/
def scratchInputs (pc : Nat) (ks : List Nat) (mid : Option Nat := none) : List Input :=
  let spots : List (String × Nat × Nat) :=
    [("r10 - 16", calleeFrame 4080, 8), ("r10 - 16", calleeFrame 4080, 16),
     ("r10 - 16", calleeFrame 4080, 1), ("r10 - 4", calleeFrame 4092, 4),
     ("r10 - 4096", calleeFrame 0, 9), ("caller top .. r10 - 4092", calleeFrame 0 - 4, 8),
     ("r10 + 8 (frame above)", calleeFrame 4104, 8)]
  ks.flatMap fun k => spots.map fun (l, a, n) =>
    let other := heapBase + 64
    let args := match mid with
      | some c => [H a, H c, H n]
      | none => if k == 1 then [H a, H other, H n] else [H other, H a, H n]
    memInput pc s!"r{k} at {l}, n={n}" n (copyWith 13 other a n 0 0) args

def memSys (s : State) : Nat := memOpCost (s.regs 3).toNat

/-! ### The targets -/

/-- A target for spec `sp` (deciders by `spec_dec`). -/
macro "target!" name:str sp:ident deps:ident* : term =>
  `(({ name := $name, entry := entryOf $name, spec := $sp, decPre := spec_dec $sp $deps*,
       decPost := spec_dec $sp $deps*, decWrites := spec_dec $sp $deps*,
       fixed := [], gen := pure { label := "", s := default }, draws := 0 } : Target))

instance : Inhabited State := ⟨callState 0 1 48 zeroMem []⟩

open Builtins.Float Builtins.Mem in
def targets : List Target :=
  let floats (name : String) (t : Target) (fixed : List (Bits × Bits)) (g : Gen (Bits × Bits)) :=
    { t with fixed := fl (entryOf name) fixed, gen := flGen (entryOf name) g, draws := 20000 }
  [ floats "adddf3" (target! "adddf3" adddf3Spec) (floatWorst ++ specialPairs) pair,
    floats "subdf3" (target! "subdf3" subdf3Spec) (floatWorst ++ specialPairs) pair,
    floats "muldf3" (target! "muldf3" muldf3Spec) (floatWorst ++ specialPairs) pair,
    floats "divdf3" (target! "divdf3" divdf3Spec) (floatWorst ++ specialPairs) pair,
    floats "floatundidf" (target! "floatundidf" floatundidfSpec) (u64Edges ++ specialArgs)
      (do return (← u64Arg, 0)),
    floats "fixunsdfdi" (target! "fixunsdfdi" fixunsdfdiSpec) specialArgs (do return (← fixArg, 0)),
    floats "gedf2" (target! "gedf2" gedf2Spec) specialPairs pair,
    floats "gtdf2" (target! "gtdf2" gtdf2Spec) specialPairs pair,
    floats "ledf2" (target! "ledf2" ledf2Spec) specialPairs pair,
    floats "ltdf2" (target! "ltdf2" ltdf2Spec) specialPairs pair,
    floats "eqdf2" (target! "eqdf2" eqdf2Spec) specialPairs pair,
    floats "nedf2" (target! "nedf2" nedf2Spec) specialPairs pair,
    floats "unorddf2" (target! "unorddf2" unorddf2Spec) specialPairs pair,
    floats "fixdfdi" (target! "fixdfdi" fixdfdiSpec) ((H 0xbff0000000000000, 0) :: specialArgs)
      (do return (← fixArg, 0)),
    floats "floatdidf" (target! "floatdidf" floatdidfSpec)
      ((H (2 ^ 64 - 2 ^ 32 - 1), 0) :: u64Edges ++ specialArgs)
      (do let u ← u64Arg; return (if ← bool then -u else u, 0)),
    floats "floatsidf" (target! "floatsidf" floatsidfSpec) (u64Edges ++ specialArgs)
      (do let u ← u64Arg; return (if ← bool then -u else u, 0)),
    floats "floatunsidf" (target! "floatunsidf" floatunsidfSpec) (u64Edges ++ specialArgs)
      (do return (← u64Arg, 0)),
    floats "fdim" (target! "fdim" fdimSpec) (floatWorst ++ specialPairs) pair,
    -- The bound is the exact cost of each input (`powidf2_cu_exact`): every run uses it.
    { floats "powidf2" (target! "powidf2" powidf2Spec) powiArgs powiGen with
      draws := 2000, loops := true, tight := .exact,
      -- at depth 63 the nested calls have no free level: the pre must reject it
      excluded := [regInput (entryOf "powidf2") "(1.5, 3) at depth 63"
        [H 0x3ff8000000000000, 3] (d := 63)] },
    floats "fminimum_num" (target! "fminimum_num" fminimumNumSpec) specialPairs pair,
    floats "fmaximum_num" (target! "fmaximum_num" fmaximumNumSpec) specialPairs pair,
    floats "fminimum" (target! "fminimum" fminimumSpec) specialPairs pair,
    floats "fmaximum" (target! "fmaximum" fmaximumSpec) specialPairs pair,
    floats "gesf2" (target! "gesf2" gesf2Spec) specialPairs32 pair32,
    floats "gtsf2" (target! "gtsf2" gtsf2Spec) specialPairs32 pair32,
    floats "lesf2" (target! "lesf2" lesf2Spec) specialPairs32 pair32,
    floats "ltsf2" (target! "ltsf2" ltsf2Spec) specialPairs32 pair32,
    floats "eqsf2" (target! "eqsf2" eqsf2Spec) specialPairs32 pair32,
    floats "nesf2" (target! "nesf2" nesf2Spec) specialPairs32 pair32,
    floats "unordsf2" (target! "unordsf2" unordsf2Spec) specialPairs32 pair32,
    floats "extendsfdf2" (target! "extendsfdf2" extendsfdf2Spec) specialArgs32
      (do return (← reg32 (← Ieee754.Gen32.f32), 0)),
    floats "truncdfsf2" (target! "truncdfsf2" truncdfsf2Spec) truncArgs
      (do return (← Ieee754.Gen32.f64ForF32, 0)),
    floats "divsf3" (target! "divsf3" divsf3Spec) divsf3Args pair32,
    floats "mulsf3" (target! "mulsf3" mulsf3Spec) mulsf3Args pair32,
    floats "fixunssfdi" (target! "fixunssfdi" fixunssfdiSpec) fixArgs32
      (do return (← reg32 (← Ieee754.Gen32Int.fixArg), 0)),
    floats "fixsfdi" (target! "fixsfdi" fixsfdiSpec) fixArgs32
      (do return (← reg32 (← Ieee754.Gen32Int.fixArg), 0)),
    floats "floatundisf" (target! "floatundisf" floatundisfSpec) intArgs32
      (do return (← Ieee754.Gen32Int.u64Arg, 0)),
    floats "floatdisf" (target! "floatdisf" floatdisfSpec) intArgs32
      (do let u ← Ieee754.Gen32Int.u64Arg; return (if ← bool then u else -u, 0)),
    floats "floatunsisf" (target! "floatunsisf" floatunsisfSpec) intArgs32
      (do return (← reg32 (← Ieee754.Gen32Int.u32Arg), 0)),
    floats "floatsisf" (target! "floatsisf" floatsisfSpec) intArgs32
      (do let u ← Ieee754.Gen32Int.u32Arg
          let u := if ← bool then u else -u
          -- sign-extended (codegen's callers) or as `reg32` leaves it
          if ← bool then return (u.signExtend 64, 0) else return (← reg32 u, 0)),
    floats "fixunsdfti" (target! "fixunsdfti" fixunsdftiSpec) fixArgs128
      (do return (← Ieee754.GenInt128.fixArg, 0)),
    floats "fixdfti" (target! "fixdfti" fixdftiSpec) fixArgs128
      (do return (← Ieee754.GenInt128.fixArg, 0)),
    floats "fixunssfti" (target! "fixunssfti" fixunssftiSpec) fixArgs32x128
      (do return (← reg32 (← Ieee754.GenInt128.fixArg32), 0)),
    floats "fixsfti" (target! "fixsfti" fixsftiSpec) fixArgs32x128
      (do return (← reg32 (← Ieee754.GenInt128.fixArg32), 0)),
    floats "floatuntidf" (target! "floatuntidf" floatuntidfSpec) int128Args int128Gen,
    floats "floattidf" (target! "floattidf" floattidfSpec) int128Args int128Gen,
    floats "floatuntisf" (target! "floatuntisf" floatuntisfSpec) int128Args int128Gen,
    floats "floattisf" (target! "floattisf" floattisfSpec) int128Args int128Gen,
    floats "fminimum_numf" (target! "fminimum_numf" fminimumNumfSpec) specialPairs32 pair32,
    floats "fmaximum_numf" (target! "fmaximum_numf" fmaximumNumfSpec) specialPairs32 pair32,
    floats "fminimumf" (target! "fminimumf" fminimumfSpec) specialPairs32 pair32,
    floats "fmaximumf" (target! "fmaximumf" fmaximumfSpec) specialPairs32 pair32,
    floats "sqrt" (target! "sqrt" sqrtSpec) sqrtArgs (do return (← f64, 0)),
    floats "sqrtf" (target! "sqrtf" sqrtfSpec) sqrtfArgs
      (do return (← reg32 (← Ieee754.Gen32.f32), 0)),
    floats "addsf3" (target! "addsf3" addsf3Spec) (addsfWorst ++ specialPairs32) pair32,
    floats "subsf3" (target! "subsf3" subsf3Spec) (subsfWorst ++ specialPairs32) pair32,
    floats "fdimf" (target! "fdimf" fdimfSpec) (fdimfWorst ++ specialPairs32) pair32,
    -- The bound is the exact cost of each input (`powisf2_cu_exact`): every run uses it.
    { floats "powisf2" (target! "powisf2" powisf2Spec) powisfArgs powisfGen with
      draws := 2000, loops := true, tight := .exact,
      -- at depth 63 the nested calls have no free level: the pre must reject it
      excluded := [regInput (entryOf "powisf2") "(1.5, 3) at depth 63"
        [R32 0x3fc00000, 3] (d := 63)] },
    floats "cbrt" (target! "cbrt" cbrtSpec) cbrtArgs (do return (← f64, 0)),
    floats "cbrtf" (target! "cbrtf" cbrtfSpec) cbrtfArgs
      (do return (← reg32 (← Ieee754.Gen32.f32), 0)),
    { target! "fmaf" fmafSpec with
      fixed := fmafFixed (entryOf "fmaf"), gen := fmafGen (entryOf "fmaf"), draws := 20000 },
    { target! "fma" fmaSpec with
      fixed := fmaFixed (entryOf "fma"), gen := fmaGen (entryOf "fma"), draws := 20000 },
    { floats "negdf2" (target! "negdf2" negdf2Spec) specialArgs (do return (← f64, 0)) with
      tight := .exact },
    floats "floor" (target! "floor" floorSpec) (roundEdges ++ specialArgs) (do return (← roundArg, 0)),
    floats "ceil" (target! "ceil" ceilSpec) (roundEdges ++ specialArgs) (do return (← roundArg, 0)),
    floats "trunc" (target! "trunc" truncSpec) (roundEdges ++ specialArgs) (do return (← roundArg, 0)),
    floats "round" (target! "round" roundSpec) (roundEdges ++ specialArgs) (do return (← roundArg, 0)),
    floats "rint" (target! "rint" rintSpec) (roundEdges ++ specialArgs) (do return (← roundArg, 0)),
    floats "floorf" (target! "floorf" floorfSpec) roundEdges32
      (do return (← reg32 (← Ieee754.Gen32.roundArg32), 0)),
    floats "ceilf" (target! "ceilf" ceilfSpec) roundEdges32
      (do return (← reg32 (← Ieee754.Gen32.roundArg32), 0)),
    floats "truncf" (target! "truncf" truncfSpec) roundEdges32
      (do return (← reg32 (← Ieee754.Gen32.roundArg32), 0)),
    floats "roundf" (target! "roundf" roundfSpec) roundEdges32
      (do return (← reg32 (← Ieee754.Gen32.roundArg32), 0)),
    floats "rintf" (target! "rintf" rintfSpec) roundEdges32
      (do return (← reg32 (← Ieee754.Gen32.roundArg32), 0)),
    { floats "fmod" (target! "fmod" fmodSpec) (fmodWorst ++ specialPairs) fmodPair with
      loops := true },
    { floats "fmodf" (target! "fmodf" fmodfSpec) (fmodfWorst ++ specialPairs32) fmodfPair with
      loops := true },
    { target! "multi3" Builtins.multi3Spec with
      fixed := wideFixed (entryOf "multi3") multi3Cases, gen := wideGen (entryOf "multi3"),
      draws := 20000, tight := .exact },
    { target! "udivti3" Builtins.Udivti3.spec with
      fixed := wideFixed (entryOf "udivti3") divCases, gen := wideGen (entryOf "udivti3"),
      draws := 2000, loops := true },
    { target! "umodti3" Builtins.Umodti3.spec with
      fixed := wideFixed (entryOf "umodti3") divCases, gen := wideGen (entryOf "umodti3"),
      draws := 2000, loops := true },
    { target! "divti3" Builtins.Divti3.spec with
      -- at depth 63 the nested call has no free level: the pre must reject it
      fixed := wideFixed (entryOf "divti3") sdivCases [2, 5, 62], gen := wideGen (entryOf "divti3"),
      excluded := sdivCases.take 3 |>.map fun (a, b) => wide (entryOf "divti3") a b 63,
      draws := 2000, loops := true },
    { target! "modti3" Builtins.Modti3.spec with
      -- at depth 63 the nested call has no free level: the pre must reject it
      fixed := wideFixed (entryOf "modti3") sdivCases [2, 5, 62], gen := wideGen (entryOf "modti3"),
      excluded := sdivCases.take 3 |>.map fun (a, b) => wide (entryOf "modti3") a b 63,
      draws := 2000, loops := true },
    { target! "memcpy" memcpySpec with
      fixed := copyFixed (entryOf "memcpy") fun n => ("dst = src heap+5", heapBase + 5, heapBase + 5) ::
        -- the caller's frame is 4096 bytes
        if n + 1 ≤ 4096 then [("dst = src stack0+1", stackBase + 1, stackBase + 1)] else [],
      gen := copyGen (entryOf "memcpy"), draws := 500, tight := .exact, sysCost := memSys,
      excluded := scratchInputs (entryOf "memcpy") [1, 2] },
    { target! "memmove" memmoveSpec with
      fixed := copyFixed (entryOf "memmove") fun n => [("dst = src", heapBase + 5, heapBase + 5),
        ("dst = src + 1 (backward)", heapBase + 6, heapBase + 5),
        ("dst = src - 1 (forward)", heapBase + 4, heapBase + 5),
        ("dst = src + 7 (backward)", inputBase + 7, inputBase),
        ("dst = src - n + 1 (forward)", heapBase + 1024, heapBase + 1023 + n)].filter
          fun (_, d, s) => fits d n && fits s n,
      gen := copyGen (entryOf "memmove"), draws := 500, tight := .perLen, sysCost := memSys,
      excluded := scratchInputs (entryOf "memmove") [1, 2] },
    { target! "memset" memsetSpec with
      fixed := memsetFixed (entryOf "memset"), gen := memsetGen (entryOf "memset"), draws := 500,
      tight := .exact, sysCost := memSys, excluded := scratchInputs (entryOf "memset") [1] (some 7) },
    { target! "memcmp" memcmpSpec with
      fixed := cmpFixed (entryOf "memcmp"), gen := cmpGen (entryOf "memcmp"), draws := 500,
      tight := .perLen, loops := true, sysCost := memSys,
      excluded := scratchInputs (entryOf "memcmp") [1, 2] },
    { target! "bcmp" bcmpSpec memcmpSpec with
      fixed := cmpFixed (entryOf "bcmp"), gen := cmpGen (entryOf "bcmp"), draws := 500,
      tight := .perLen, loops := true, sysCost := memSys,
      excluded := scratchInputs (entryOf "bcmp") [1, 2] } ]

/-- `t` run on the copy of its builtin at slot `e` of another program `p` (a program built
against this crate, `xtask verify-so --lean`): the same spec and inputs, each entry state
moved to `pc = e` (every input fixes only its `pc` from the entry). -/
def retarget (t : Target) (p : Program) (e : Nat) : Target :=
  let mv (i : Input) : Input := { i with s := { i.s with pc := e } }
  { t with
    prog := p
    entry := e
    harness := false
    fixed := t.fixed.map mv
    excluded := t.excluded.map mv
    gen := Functor.map mv t.gen }

/-- The programs `--program` knows besides the harness. -/
def programs : List (String × Program) :=
  [("example", Builtins.Example.program)]

/-! ## Running -/

/-- The result of one run. -/
structure Outcome where
  /-- What failed, if anything. -/
  err : Option String := none
  /-- The input was a random draw that the pre rejects (not run). -/
  rejected : Bool := false
  used : Nat := 0
  bound : Nat := 0

/-- Run `t` on `i` (`random`: a random draw, dropped if the pre rejects it). -/
def runOne (t : Target) (i : Input) (random full : Bool) : Outcome :=
  let s := i.s
  let bound := t.spec.cuBound s
  if !(decide (CallEntry t.prog s)) || s.pc != t.entry then
    { err := some "not a call entry at the builtin's entry" } else
  if !(@decide _ (t.decPre s)) then
    if random then { rejected := true } else { err := some "pre does not hold" } else
  if s.cu < bound then { err := some "entry CU below the bound" } else
  match runRet t.prog 1000000 s with
  | .exit s' =>
    let used := s.cu - s'.cu
    let o : Outcome := { used, bound }
    if !(@decide _ (t.decPost s s')) then
      { o with err := some s!"post fails, r0 = {hex (s'.regs 0)}" }
    else if t.harness && used > bound then { o with err := some s!"{used} CUs > bound {bound}" }
    else if !(decide (AbiRest s s')) then
      { o with err := some "frames/pc/r6..r10/regions/return data not restored" }
    else if !(@memScan (t.spec.writes s) (t.decWrites s) s s'
        (if full then scanRanges s else nearRanges s)) then
      { o with err := some "memory changed outside writes and the stack scratch" }
    else if t.harness && t.tight == .exact && used != bound then
      { o with err := some s!"{used} CUs, not exactly the bound {bound}" }
    else o
  | .fault f => { err := some s!"fault {repr f}" }
  | .next _ => { err := some "out of fuel" }

/-- Run one target: its fixed inputs and `n` random draws from `g`. Returns the failure
count and the next generator state. -/
def check (t : Target) (n : Nat) (g : Rng) (maxFails : Nat := 10) : IO (Nat × Rng) := do
  let t0 ← IO.monoMsNow
  let mut bad := 0
  let say (m : String) : IO Unit := IO.println s!"  {t.name}: {m}"
  if t.harness && (Builtins.Generated.entry t.name).isNone then
    say "no entry in Builtins.Generated.entry"; return (1, g)
  let (rand, g') := (List.range n).mapM (fun _ => t.gen) |>.run g
  let inputs := t.fixed.map (·, false) ++ rand.map (·, true)
  let mut fails := 0
  let mut runs := 0
  let mut rejected := 0
  let mut maxCu := 0
  let mut wit := ""
  -- bound and the best CU per length (`r3`), for `Tight.perLen`; syscall costs seen
  let mut perLen : Std.HashMap Nat (Nat × Nat) := {}
  let mut sysSeen : Std.HashMap Nat Nat := {}
  let mut reached := false
  let mut idx := 0
  let mut fullScans := 0
  for (i, random) in inputs do
    let full := i.full || (random && idx < t.fixed.length + t.fullDraws)
    let o := runOne t i random full
    idx := idx + 1
    if o.rejected then rejected := rejected + 1; continue
    runs := runs + 1
    if full then fullScans := fullScans + 1
    if o.used > maxCu then maxCu := o.used; wit := i.label
    if o.used == o.bound then reached := true
    let len := (i.s.regs 3).toNat
    if !random then
      let (b, u) := perLen.getD len (o.bound, 0)
      perLen := perLen.insert len (b, max u o.used)
    else if let some (b, u) := perLen[len]? then
      perLen := perLen.insert len (b, max u o.used)
    let sc := t.sysCost i.s
    sysSeen := sysSeen.insert sc (max o.bound (sysSeen.getD sc 0))
    if let some m := o.err then
      if fails < maxFails then say s!"{i.label}: {m}"
      fails := fails + 1
  bad := bad + fails
  -- inputs the pre must exclude
  let mut excl := 0
  for i in t.excluded do
    if !(decide (CallEntry t.prog i.s)) || i.s.pc != t.entry then
      say s!"{i.label}: not a call entry at the builtin's entry"; bad := bad + 1
    else if @decide _ (t.decPre i.s) then
      say s!"{i.label}: the pre admits a pointer into the stack scratch"; bad := bad + 1
    else excl := excl + 1
  -- the CU bound is the harness build's: another program's copy is checked against the
  -- semantics only (pre, post, footprint, ABI)
  let mut lp := ""
  let mut tight := "CU not checked (another build)"
  if t.harness then
    -- longest path
    if t.loops then
      match longestPath t.prog t.entry 0 with
      | .error e => lp := s!"no longest path ({e})"
      | .ok l => say s!"expected a loop, but the longest path is {l}"; bad := bad + 1
    else
      for (sc, b) in sysSeen.toList do
        match longestPath t.prog t.entry sc with
        | .error e => say s!"longest path: {e}"; bad := bad + 1
        | .ok l =>
          unless b ≤ l do say s!"cuBound {b} > longest path {l} (syscall cost {sc})"; bad := bad + 1
          if sysSeen.size == 1 then lp := s!"longest path {l}"
      if sysSeen.size > 1 then lp := s!"bound ≤ longest path at {sysSeen.size} syscall costs"
    -- the bound is reached
    tight ← match t.tight with
      | .const | .exact =>
        if reached then pure (if t.tight == .exact then "every run exactly cuBound" else "cuBound reached")
        else do
          say s!"no input uses exactly cuBound (max {maxCu})"; bad := bad + 1; pure "cuBound not reached"
      | .perLen => do
        let miss := perLen.toList.filter fun (_, (b, u)) => u != b
        for (len, (b, u)) in miss.take 5 do say s!"n = {len}: no input uses cuBound {b} (max {u})"
        bad := bad + miss.length
        pure s!"cuBound reached at {perLen.size - miss.length}/{perLen.size} lengths"
  let bounds := perLen.toList.map (·.2.1)
  let bmax := bounds.foldl max 0
  let bstr := if !t.harness then s!"harness cuBound ≤ {bmax}"
    else if bounds.all (· == bmax) then s!"cuBound {bmax}" else s!"cuBound ≤ {bmax}"
  let rej := if rejected > 0 then s!" ({rejected} draws rejected by pre)" else ""
  let ex := if t.excluded.isEmpty then "" else s!", {excl}/{t.excluded.length} scratch inputs excluded by pre"
  let scans := s!"full memory scan on {fullScans}"
  let lps := if lp.isEmpty then "" else s!", {lp}"
  IO.println s!"{t.name}: {runs} runs{rej}{ex}, {fails} failures, max CU {maxCu} at {wit}, {bstr}, {tight}{lps}, {scans} ({(← IO.monoMsNow) - t0} ms)"
  return (bad, g')

end SpecCheck

open SpecCheck in
def main (args : List String) : IO UInt32 := do
  -- `--program NAME:SLOT`: run the targets (`--only`) on the copy at SLOT of program NAME
  -- (`programs`) instead of the harness; `--fails N`: print up to N failures per target.
  let mut args := args
  let mut only : Option (List String) := none
  let mut at? : Option (Program × Nat) := none
  let mut maxFails := 10
  repeat
    match args with
    | "--only" :: names :: rest => only := some (names.splitOn ","); args := rest
    | "--fails" :: k :: rest => maxFails := k.toNat!; args := rest
    | "--program" :: ps :: rest =>
      let some (_, p) := programs.find? (·.1 == (ps.splitOn ":")[0]!)
        | IO.eprintln s!"spec-check: unknown program {ps}"; return 2
      let some e := (ps.splitOn ":")[1]? >>= String.toNat?
        | IO.eprintln s!"spec-check: --program NAME:SLOT"; return 2
      at? := some (p, e); args := rest
    | _ => break
  let rest := args
  -- Every builtin the extraction knows must have a target here (as in lean/CuBound.lean).
  for b in Builtins.Generated.builtins do
    unless targets.any (·.name == b) do
      IO.eprintln s!"spec-check: no target for builtin {b} (add it to `targets` in lean/SpecCheck.lean)"
      return 2
  let n? := rest[0]? >>= String.toNat?
  let seed := (rest[1]? >>= String.toNat?).getD 0x5bec
  let mut g : Rng := ⟨seed.toUInt64⟩
  let mut bad := 0
  for t in targets do
    if let some ns := only then
      unless ns.contains t.name do continue
    let t := match at? with
      | some (p, e) => retarget t p e
      | none => t
    let (b, g') ← check t (n?.getD t.draws) g maxFails
    g := g'
    bad := bad + b
  if bad = 0 then
    IO.println "spec-check: OK"
    return 0
  else
    IO.eprintln s!"spec-check: {bad} failures"
    return 1
