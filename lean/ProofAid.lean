import Std.Data.HashMap
import Std.Data.HashSet
import Sbpf.Main
import Sbpf.Check
import Sbpf.Triple
import Sbpf.Cfg
import Builtins.Generated.Program
import Builtins.Generated.Entries

/-!
# `lake exe proof-aid`: repair aids for the bytecode proofs

Tooling, not proof: nothing here is trusted, and it imports no proof module, so it builds
and runs while a proof is broken (the situation it is for). It reads the bytecode from
`Builtins.Generated.program` and runs it in the same model (`Sbpf.step`) the proofs
reason about, so the paths and costs it reports are the ones the proofs' symbolic
execution reaches.

```
proof-aid cfg <builtin> [--cuts K,..|--cuts-from FILE] [--max-paths N]
proof-aid cfg <builtin> --diff OLD [--old-entry N] [--cuts K,..|--cuts-from FILE]
proof-aid worst <builtin> [--seed S] [--evals N] [--bound N] [--len A..B]
```

* `cfg`: the function's control-flow graph from its entry (`Sbpf.funSlots`, `Sbpf.succs`,
  `Sbpf.loopHeaders` of `Sbpf/Cfg.lean`): basic blocks, join nodes, loop headers, the
  number of entry-to-exit paths and the longest path (CUs, an internal `call` costing its
  callee's longest path, as `SpecCheck.longest` counts). Then, for the given cut points
  (or proposed ones, at most `--max-paths` paths per obligation, default 16), each
  obligation's paths and longest cost to each next cut point, and the longest cost from
  each cut point to the exit. All offsets are entry-relative (`e + k`).
  `--diff OLD` aligns the function's instructions in an old text (an old `Program.lean`,
  whose `Entries.lean` beside it gives the old entry, or an old harness `.so`) with the
  current one and maps each old offset (the cut points, and with `--cuts-from FILE`
  every `e + k` in FILE) to the new bytecode.
* `worst`: seeded, deterministic search (random inputs biased toward the path classes,
  then hill climbing on the CU count) for the costliest input, against the spec's
  `cuBound`, read from the `cu-bound` executable next to this one (or `--bound`).
-/

open Sbpf

namespace ProofAid

/-! ## Small utilities -/

def hexN (n : Nat) : String := "0x" ++ String.ofList (Nat.toDigits 16 n)

def hexVal (c : Char) : Option Nat :=
  if '0' ≤ c ∧ c ≤ '9' then some (c.toNat - '0'.toNat)
  else if 'a' ≤ c ∧ c ≤ 'f' then some (c.toNat - 'a'.toNat + 10)
  else if 'A' ≤ c ∧ c ≤ 'F' then some (c.toNat - 'A'.toNat + 10)
  else none

/-- A decimal or `0x` hex number, `_` allowed. -/
def parseNat (s : String) : Option Nat :=
  let cs := (s.trimAscii.toString.toList.filter (· != '_'))
  match cs with
  | '0' :: x :: rest =>
    if x = 'x' ∨ x = 'X' then
      if rest.isEmpty then none
      else rest.foldl (fun acc c => acc.bind fun a => (hexVal c).map (a * 16 + ·)) (some 0)
    else String.toNat? (String.ofList cs)
  | _ => String.toNat? (String.ofList cs)

/-- `e + k` for an offset. -/
def off (k : Nat) : String := s!"e + {k}"

def padL (n : Nat) (s : String) : String := String.ofList (List.replicate (n - s.length) ' ') ++ s
def padR (n : Nat) (s : String) : String := s ++ String.ofList (List.replicate (n - s.length) ' ')

/-- Every number that follows a `+` in `s` (the offsets of `e + 50, e + 105, …`). -/
def offsetsIn (s : String) : List Nat := Id.run do
  let cs := s.toList.toArray
  let mut out := #[]
  let mut i := 0
  while i < cs.size do
    if cs[i]! = '+' then
      let mut j := i + 1
      while j < cs.size && cs[j]! = ' ' do j := j + 1
      let mut n := 0
      let mut any := false
      while j < cs.size && cs[j]!.isDigit do
        n := 10 * n + (cs[j]!.toNat - '0'.toNat); any := true; j := j + 1
      if any then out := out.push n
      i := j
    else i := i + 1
  return out.toList

/-- Cut offsets from `--cuts 50,105,e+113`. -/
def parseCuts (s : String) : Option (List Nat) :=
  (s.splitOn ",").filter (·.trimAscii.toString ≠ "") |>.mapM fun t =>
    let t := t.trimAscii.toString
    let t := if t.startsWith "e" then (t.drop 1).toString.trimAscii.toString else t
    let t := if t.startsWith "+" then (t.drop 1).toString else t
    parseNat t

/-- The cut list of the first `cuts := [...]` in `file`. -/
def cutsFromFile (file : String) : IO (List Nat) := do
  let txt ← IO.FS.readFile file
  match txt.splitOn "cuts :=" with
  | _ :: rest :: _ =>
    let body := (rest.splitOn "]").headD ""
    return offsetsIn body
  | _ => throw (IO.userError s!"{file}: no `cuts := [...]`")

/-- Every `e + k` / `e₀ + k` offset mentioned in `file`, sorted, deduplicated. -/
def allOffsetsInFile (file : String) : IO (List Nat) := do
  let txt ← IO.FS.readFile file
  let mut out : Std.HashSet Nat := {}
  for pre in ["e + ", "e₀ + ", "e+"] do
    for piece in (txt.splitOn pre).drop 1 do
      let ds := piece.toList.takeWhile Char.isDigit
      if !ds.isEmpty then out := out.insert (String.ofList ds).toNat!
  return out.toList.mergeSort

/-! ## Instructions -/

def insnAt (p : Program) (pc : Nat) : Option (Insn × Nat) := decode p.text pc

def isJump (i : Insn) : Bool :=
  match opcCls i.opc with
  | .jmp | .jmp32 => i.opc != 0x95 && i.opc != 0x85 && i.opc != 0x8d
  | _ => false

def isInternalCall (i : Insn) : Bool := i.opc = 0x85 && i.src.val = 1
def isSyscall (i : Insn) : Bool := i.opc = 0x85 && i.src.val = 0

/-- A short disassembly. -/
def showInsn (pc : Nat) (i : Insn) : String :=
  let m := (mnemonic i.opc).getD s!"op{hexN i.opc.toNat}"
  if i.opc = 0x18 then s!"{m} r{i.dst.val}, {hexN i.imm64.toNat}"
  else if i.opc = 0x95 then m
  else if isInternalCall i then s!"call {(pc : Int) + 1 + i.imm.toInt} (rel {i.imm.toInt})"
  else if isSyscall i then s!"syscall {hexN i.imm.toUInt32.toNat}"
  else if isJump i then
    let t := (pc : Int) + 1 + i.off.toInt
    if i.opc = 0x05 then s!"ja {t}" else
    if i.opc &&& 0x08 != 0 then s!"{m} r{i.dst.val}, r{i.src.val}, {t}"
    else s!"{m} r{i.dst.val}, {i.imm.toInt}, {t}"
  else match opcCls i.opc with
    | .ldx => s!"{m} r{i.dst.val}, [r{i.src.val}{if i.off.toInt < 0 then "" else "+"}{i.off.toInt}]"
    | .st => s!"{m} [r{i.dst.val}{if i.off.toInt < 0 then "" else "+"}{i.off.toInt}], {i.imm.toInt}"
    | .stx => s!"{m} [r{i.dst.val}{if i.off.toInt < 0 then "" else "+"}{i.off.toInt}], r{i.src.val}"
    | _ =>
      if i.opc &&& 0x08 != 0 then s!"{m} r{i.dst.val}, r{i.src.val}"
      else s!"{m} r{i.dst.val}, {i.imm.toInt}"

/-- An instruction with its code-address fields dropped (jump offsets, the relative
`call` immediate), for matching code that moved. -/
def normKey (i : Insn) : String :=
  let o := if isJump i then 0 else i.off.toInt
  let m := if isInternalCall i then 0 else i.imm.toInt
  s!"{i.opc}:{i.dst.val}:{i.src.val}:{o}:{m}:{i.immHi.toInt}"

/-! ## The function's CFG -/

structure Fn where
  p : Program
  entry : Nat
  /-- The slots of the function (instruction starts), sorted. -/
  slots : Array Nat
  succ : Std.HashMap Nat (List Nat)
  pred : Std.HashMap Nat (List Nat)
  /-- The first slot after the body. -/
  endSlot : Nat

def Fn.insn (f : Fn) (pc : Nat) : Option Insn := (insnAt f.p pc).map (·.1)
def Fn.succs (f : Fn) (pc : Nat) : List Nat := f.succ.getD pc []
def Fn.preds (f : Fn) (pc : Nat) : List Nat := f.pred.getD pc []
def Fn.mem (f : Fn) (pc : Nat) : Bool := f.succ.contains pc
def Fn.rel (f : Fn) (pc : Nat) : String := off (pc - f.entry)

def mkFn (p : Program) (entry : Nat) : Fn := Id.run do
  let slots := (funSlots p entry).toArray.qsort (· < ·)
  let mut succ : Std.HashMap Nat (List Nat) := {}
  let mut pred : Std.HashMap Nat (List Nat) := {}
  let mut endSlot := entry
  for pc in slots do
    match insnAt p pc with
    | some (i, k) =>
      let ss := (succs pc i k).eraseDups
      succ := succ.insert pc ss
      endSlot := max endSlot (pc + k)
      for t in ss do pred := pred.insert t (pc :: pred.getD t [])
    | none => succ := succ.insert pc []
  for pc in slots do pred := pred.insert pc ((pred.getD pc []).reverse)
  return { p, entry, slots, succ, pred, endSlot }

/-- `SpecCheck.longest`, generalized: the longest path (in CUs) from `pc` to its
function's `exit`, an internal call costing its callee's; `none` on a loop. A syscall
costs 1 here (its own cost depends on its arguments). -/
partial def longestFrom (p : Program) (memo : IO.Ref (Std.HashMap Nat (Option Nat)))
    (stack : List Nat) (pc : Nat) : IO (Option Nat) := do
  if let some v := (← memo.get)[pc]? then return v
  if stack.contains pc then return none
  let stack := pc :: stack
  let some (i, k) := insnAt p pc | return none
  let go (t : Int) : IO (Option Nat) :=
    if t < 0 then pure none else longestFrom p memo stack t.toNat
  let jt : Int := (pc : Int) + 1 + i.off.toInt
  let rest : Option Nat ← match opcCls i.opc with
    | .jmp | .jmp32 =>
      if i.opc = 0x95 then pure (some 0)
      else if isInternalCall i then do
        let c ← go ((pc : Int) + 1 + i.imm.toInt)
        let a ← go (pc + 1)
        pure (do pure ((← c) + (← a)))
      else if i.opc = 0x85 || i.opc = 0x8d then go (pc + 1)
      else if i.opc = 0x05 then go jt
      else do
        let a ← go jt
        let b ← go (pc + 1)
        pure (do pure (max (← a) (← b)))
    | _ => go (pc + k)
  let v := rest.map (· + 1)
  memo.modify (·.insert pc v)
  return v

/-- The CU cost of executing slot `pc` itself: 1, plus the callee's longest path for an
internal call (`none` if that has a loop). -/
def slotCost (f : Fn) (memo : IO.Ref (Std.HashMap Nat (Option Nat))) (pc : Nat) :
    IO (Option Nat) := do
  match f.insn pc with
  | some i =>
    if isInternalCall i then
      let t : Int := (pc : Int) + 1 + i.imm.toInt
      if t < 0 then return none
      return (← longestFrom f.p memo [] t.toNat).map (· + 1)
    else return some 1
  | none => return none

/-- DFS from the entry: postorder and back edges. -/
partial def dfsPost (f : Fn) : Array Nat × Std.HashSet (Nat × Nat) := Id.run do
  let rec go (v : Nat) (st : Std.HashSet Nat × Std.HashSet Nat × Array Nat × Std.HashSet (Nat × Nat)) :
      Std.HashSet Nat × Std.HashSet Nat × Array Nat × Std.HashSet (Nat × Nat) :=
    let (seen, onStack, post, back) := st
    let seen := seen.insert v
    let onStack := onStack.insert v
    let (seen, onStack, post, back) := (f.succs v).foldl (fun (seen, onStack, post, back) w =>
      if onStack.contains w then (seen, onStack, post, back.insert (v, w))
      else if seen.contains w then (seen, onStack, post, back)
      else go w (seen, onStack, post, back)) (seen, onStack, post, back)
    (seen, onStack.erase v, post.push v, back)
  let (_, _, post, back) := go f.entry ({}, {}, #[], {})
  return (post, back)

/-- Paths from each slot to an `exit` (back edges dropped), and longest cost. -/
def dagCounts (f : Fn) (post : Array Nat) (back : Std.HashSet (Nat × Nat))
    (cost : Nat → Nat) : Std.HashMap Nat Nat × Std.HashMap Nat Nat := Id.run do
  let mut paths : Std.HashMap Nat Nat := {}
  let mut lng : Std.HashMap Nat Nat := {}
  for v in post do
    let ss := (f.succs v).filter fun w => !back.contains (v, w)
    if ss.isEmpty then
      paths := paths.insert v (if (f.succs v).isEmpty then 1 else 0)
      lng := lng.insert v (cost v)
    else
      paths := paths.insert v (ss.foldl (fun a w => a + paths.getD w 0) 0)
      lng := lng.insert v (cost v + ss.foldl (fun a w => max a (lng.getD w 0)) 0)
  return (paths, lng)

/-! ### Obligations between cut points -/

/-- Where a path from a cut point stops: the next cut point, or the function's exit. -/
abbrev Stop := Option Nat

/-- For each stop, (number of paths, longest cost). -/
abbrev SegMap := Std.HashMap Stop (Nat × Nat)

def SegMap.merge (a b : SegMap) : SegMap :=
  b.fold (fun acc k (n, c) =>
    match acc[k]? with
    | some (n', c') => acc.insert k (n + n', max c c')
    | none => acc.insert k (n, c)) a

def SegMap.shift (a : SegMap) (d : Nat) : SegMap := a.fold (fun acc k (n, c) => acc.insert k (n, c + d)) {}

/-- The paths from `v` (not itself a stop) to the next stops. `Except` on a cycle that
meets no cut point. -/
partial def segFrom (f : Fn) (cuts : Std.HashSet Nat) (cost : Nat → Nat)
    (memo : IO.Ref (Std.HashMap Nat SegMap)) (stack : List Nat) (v : Nat) :
    ExceptT String IO SegMap := do
  if let some m := (← memo.get)[v]? then return m
  if stack.contains v then throw s!"a loop through {f.rel v} has no cut point"
  let ss := f.succs v
  let mut acc : SegMap := {}
  if ss.isEmpty then
    acc := acc.insert none (1, 0)
  for w in ss do
    if cuts.contains w then acc := acc.merge (({} : SegMap).insert (some w) (1, 0))
    else acc := acc.merge (← segFrom f cuts cost memo (v :: stack) w)
  let r := acc.shift (cost v)
  memo.modify (·.insert v r)
  return r

/-! ### Proposing cut points -/

/-- Paths from `v` to the next stops (`out`), for every slot, in postorder. -/
def outCounts (f : Fn) (post : Array Nat) (back : Std.HashSet (Nat × Nat))
    (cuts : Std.HashSet Nat) : Std.HashMap Nat Nat := Id.run do
  let mut out : Std.HashMap Nat Nat := {}
  for v in post do
    let ss := f.succs v
    if ss.isEmpty then out := out.insert v 1
    else
      out := out.insert v (ss.foldl (fun a w =>
        a + (if cuts.contains w then 1 else if back.contains (v, w) then 1 else out.getD w 0)) 0)
  return out

/-- Greedy cut points, bottom-up: the loop headers, then, whenever a slot has more than
`limit` paths to the next cut points, the slot below it (a join node if one helps) whose
cut removes the most paths. -/
def proposeCuts (f : Fn) (limit : Nat) : List Nat := Id.run do
  let (post, back) := dfsPost f
  let topo := post.reverse
  let mut cuts : Std.HashSet Nat := (loopHeaders f.p f.entry).foldl (·.insert ·) {}
  for v in post do
    let mut guard := 0
    while guard < 64 do
      guard := guard + 1
      let out := outCounts f post back cuts
      if out.getD v 0 ≤ limit then break
      -- paths from v to each slot below it, before the next cut points
      let mut cnt : Std.HashMap Nat Nat := ({} : Std.HashMap Nat Nat).insert v 1
      for x in topo do
        let c := cnt.getD x 0
        if c = 0 then continue
        if x != v && cuts.contains x then continue
        for w in f.succs x do
          if !back.contains (x, w) then cnt := cnt.insert w (cnt.getD w 0 + c)
      let mut best : Option (Nat × Nat × Bool) := none   -- slot, gain, join
      for (u, c) in cnt.toList do
        if u = v || cuts.contains u || (f.succs u).isEmpty then continue
        let gain := c * (out.getD u 0 - 1)
        if gain = 0 then continue
        let join := (f.preds u).length ≥ 2
        best := match best with
          | none => some (u, gain, join)
          | some (b, g, j) =>
            if (join && !j) || (join == j && (gain > g || (gain = g && u < b))) then
              some (u, gain, join) else some (b, g, j)
      match best with
      | some (u, _, _) => cuts := cuts.insert u
      | none => break
  return cuts.toList.mergeSort

/-! ### `cfg` report -/

def costFn (f : Fn) : IO (Nat → Nat) := do
  let memo ← IO.mkRef ({} : Std.HashMap Nat (Option Nat))
  let mut tbl : Std.HashMap Nat Nat := {}
  for pc in f.slots do
    tbl := tbl.insert pc ((← slotCost f memo pc).getD 1)
  return fun pc => tbl.getD pc 1

def basicBlocks (f : Fn) : Array (Nat × Nat) := Id.run do
  -- leaders: the entry, jump targets, slots after a branch, join nodes
  let mut leaders : Std.HashSet Nat := ({} : Std.HashSet Nat).insert f.entry
  for pc in f.slots do
    let ss := f.succs pc
    if ss.length ≠ 1 then for t in ss do leaders := leaders.insert t
    else
      for t in ss do
        if (f.preds t).length ≠ 1 then leaders := leaders.insert t
        match f.insn pc with
        | some i => if isJump i then leaders := leaders.insert t
        | none => pure ()
  let mut blocks := #[]
  let mut start : Option Nat := none
  let mut last := f.entry
  for pc in f.slots do
    if leaders.contains pc then
      if let some s := start then blocks := blocks.push (s, last)
      start := some pc
    last := pc
    if (f.succs pc).length ≠ 1 || (f.succs pc).any (fun t => leaders.contains t) then
      if let some s := start then blocks := blocks.push (s, pc)
      start := none
  if let some s := start then blocks := blocks.push (s, last)
  return blocks

def cfgReport (name : String) (f : Fn) (givenCuts : Option (List Nat)) (limit : Nat)
    (verbose : Bool) : IO UInt32 := do
  let cost ← costFn f
  let (post, back) := dfsPost f
  let (paths, lng) := dagCounts f post back cost
  let heads := loopHeaders f.p f.entry
  let joins := f.slots.filter fun pc => (f.preds pc).length ≥ 2
  let exits := f.slots.filter fun pc => (f.succs pc).isEmpty
  let calls := f.slots.filter fun pc => (f.insn pc).any isInternalCall
  let sys := f.slots.filter fun pc => (f.insn pc).any isSyscall
  let rel := fun pc => pc - f.entry
  IO.println s!"{name}: entry slot {f.entry}, {f.slots.size} instructions, body e + 0 .. {off (rel f.endSlot - 1)}, end slot {off (rel f.endSlot)}"
  IO.println s!"  exits: {exits.toList.map (off ∘ rel)}"
  unless calls.isEmpty do
    IO.println s!"  internal calls: {calls.toList.map fun pc => s!"{off (rel pc)} (cost {cost pc} with the callee)"}"
  unless sys.isEmpty do
    IO.println s!"  syscalls (counted as 1 CU here): {sys.toList.map (off ∘ rel)}"
  IO.println s!"  loop headers: {if heads.isEmpty then "none" else toString (heads.map (off ∘ rel))}"
  IO.println s!"  join nodes ({joins.size}): {String.intercalate ", " (joins.toList.map fun pc => s!"{rel pc}/{(f.preds pc).length}")}   (offset/preds)"
  let np := paths.getD f.entry 0
  IO.println s!"  paths entry -> exit: {np}{if heads.isEmpty then "" else " (back edges dropped)"}"
  IO.println s!"  longest path: {lng.getD f.entry 0} CUs{if heads.isEmpty then "" else " (loops not iterated)"}"
  let blocks := basicBlocks f
  IO.println s!"  basic blocks ({blocks.size}):"
  if verbose then
    for (a, b) in blocks do
      let ss := (f.succs b).map fun t => if f.mem t then off (rel t) else s!"{t}?"
      IO.println s!"    {padR 16 s!"{rel a} .. {rel b}"} -> {if ss.isEmpty then "exit" else String.intercalate ", " ss}"
  else
    IO.println s!"    {String.intercalate " " (blocks.toList.map fun (a, b) => s!"{rel a}-{rel b}")}   (--blocks for successors)"
  -- cut points
  let (cutsRel, how) := match givenCuts with
    | some cs => (cs, "given")
    | none => ((proposeCuts f limit).map rel, s!"proposed, at most {limit} paths per obligation")
  let cutSlots := cutsRel.map (f.entry + ·)
  IO.println s!"\ncut points ({how}): {cutsRel.map off}"
  let outside := cutSlots.filter fun c => !f.mem c
  for c in outside do
    IO.println s!"  {off (rel c)}: not in the function's CFG{if c = f.endSlot then " (the end slot: a `False` cut stopping dead fall-through)" else ""}"
  let notJoin := cutSlots.filter fun c => f.mem c && (f.preds c).length < 2
  unless notJoin.isEmpty do IO.println s!"  note: not join nodes: {notJoin.map (off ∘ rel)}"
  let cutSet : Std.HashSet Nat := cutSlots.foldl (·.insert ·) {}
  let memo ← IO.mkRef ({} : Std.HashMap Nat SegMap)
  let starts := f.entry :: (cutSlots.filter fun c => f.mem c && c != f.entry)
  let mut segs : Std.HashMap Nat SegMap := {}
  IO.println s!"  {padR 10 "from"} {padL 6 "paths"} {padL 8 "longest"}  next stops (paths, longest CUs)"
  let mut bad := false
  for c in starts do
    -- a cut point as a start is not a stop at depth 0
    let r ← (do
      let ss := f.succs c
      let mut acc : SegMap := {}
      if ss.isEmpty then acc := acc.insert none (1, 0)
      for w in ss do
        if cutSet.contains w then acc := acc.merge (({} : SegMap).insert (some w) (1, 0))
        else acc := acc.merge (← segFrom f cutSet cost memo [c] w)
      pure (acc.shift (cost c)) : ExceptT String IO SegMap).run
    match r with
    | .error e => IO.println s!"  {padR 10 (if c = f.entry then "entry" else off (rel c))} error: {e}"; bad := true
    | .ok m =>
      segs := segs.insert c m
      let total := m.fold (fun a _ (n, _) => a + n) 0
      let worst := m.fold (fun a _ (_, x) => max a x) 0
      let items := m.toList.mergeSort (fun a b => (a.1.getD 1000000000) ≤ (b.1.getD 1000000000))
      let shown := items.map fun (k, (n, x)) =>
        s!"{match k with | some t => off (rel t) | none => "exit"} ({n}, {x})"
      let flag := if total > limit then "  > limit" else ""
      IO.println s!"  {padR 10 (if c = f.entry then "entry" else off (rel c))} {padL 6 (toString total)} {padL 8 (toString worst)}  {String.intercalate ", " shown}{flag}"
  -- longest from each start to the exit over the obligation graph
  let rec toExit (fuel : Nat) (c : Nat) (stack : List Nat) : Option Nat :=
    match fuel with
    | 0 => none
    | fuel + 1 =>
      if stack.contains c then none else
      match segs[c]? with
      | none => none
      | some m => m.fold (fun acc k (_, x) =>
          match acc, k with
          | none, _ => none
          | some a, none => some (max a x)
          | some a, some t => (toExit fuel t (c :: stack)).map fun y => max a (x + y)) (some 0)
  IO.println s!"  longest to the exit (over the obligations):"
  let line := starts.map fun c =>
    s!"{if c = f.entry then "entry" else off (rel c)}: {match toExit (starts.length + 2) c [] with | some v => toString v | none => "loop"}"
  IO.println s!"    {String.intercalate ", " line}"
  return if bad then 1 else 0

/-! ## Old texts (`--diff`) -/

/-- The text of an old `Program.lean`. -/
def readProgramLean (file : String) : IO ByteArray := do
  let txt ← IO.FS.readFile file
  let size ← match (txt.splitOn "def textSize : Nat := ")[1]? with
    | some r => match ((r.splitOn "\n").headD "").trimAscii.toString.toNat? with
      | some n => pure n
      | none => throw (IO.userError s!"{file}: bad textSize")
    | none => throw (IO.userError s!"{file}: no textSize")
  let body ← match (txt.splitOn "def chunks : Array Nat := #[")[1]? with
    | some r => pure ((r.splitOn "]").headD "")
    | none => throw (IO.userError s!"{file}: no chunks")
  let chunks := ((body.splitOn ",").map (·.trimAscii.toString)).filter (· ≠ "") |>.map fun s =>
    (parseNat s).getD 0
  return ofChunks chunks.toArray 1024 size

def u16At (b : ByteArray) (o : Nat) : Nat := b[o]!.toNat + 256 * b[o + 1]!.toNat
def u32At (b : ByteArray) (o : Nat) : Nat := u16At b o + 65536 * u16At b (o + 2)
def u64At (b : ByteArray) (o : Nat) : Nat := u32At b o + 4294967296 * u32At b (o + 4)

/-- The text segment (`PF_X` program header) of an sBPF `.so`, as sbpf-lean's `conformance/src/elf.rs`. -/
def readSo (file : String) : IO ByteArray := do
  let b ← IO.FS.readBinFile file
  unless b.size ≥ 64 && b[0]! = 0x7f && b[1]! = 0x45 do throw (IO.userError s!"{file}: not an ELF")
  let phoff := u64At b 32
  let phnum := u16At b 56
  for k in [0:phnum] do
    let o := phoff + 56 * k
    if u32At b (o + 4) = 1 then
      let fo := u64At b (o + 8)
      let sz := u64At b (o + 32)
      return b.extract fo (fo + sz)
  throw (IO.userError s!"{file}: no PF_X segment")

/-- The entries of an `Entries.lean`. -/
def readEntries (file : String) : IO (String → Option Nat) := do
  let txt ← IO.FS.readFile file
  let mut m : Std.HashMap String Nat := {}
  for line in txt.splitOn "\n" do
    match line.splitOn "\" => some " with
    | [l, r] =>
      let nm := (l.splitOn "\"").getLast!
      let n := (r.toList.takeWhile Char.isDigit)
      if !n.isEmpty then m := m.insert nm (String.ofList n).toNat!
    | _ => pure ()
  return fun n => m[n]?

/-! ### Alignment -/

def keysOf (f : Fn) : Array (Nat × String) := Id.run do
  let mut out := #[]
  let mut pc := f.entry
  while pc < f.endSlot do
    match insnAt f.p pc with
    | some (i, k) => out := out.push (pc, normKey i); pc := pc + k
    | none => out := out.push (pc, s!"raw{pc}"); pc := pc + 1
  return out

/-- Longest common subsequence of two key sequences: the aligned index pairs. -/
def lcs (a b : Array String) : Array (Nat × Nat) := Id.run do
  let n := a.size
  let m := b.size
  let w := m + 1
  let mut t : Array Nat := Array.replicate ((n + 1) * w) 0
  for ii in [0:n] do
    let i := n - 1 - ii
    for jj in [0:m] do
      let j := m - 1 - jj
      let v := if a[i]! == b[j]! then t[(i + 1) * w + j + 1]! + 1
        else max t[(i + 1) * w + j]! t[i * w + j + 1]!
      t := t.set! (i * w + j) v
  let mut out := #[]
  let mut i := 0
  let mut j := 0
  while i < n && j < m do
    if a[i]! == b[j]! then out := out.push (i, j); i := i + 1; j := j + 1
    else if t[(i + 1) * w + j]! ≥ t[i * w + j + 1]! then i := i + 1
    else j := j + 1
  return out

/-- Find the old entry by matching the new function's first instructions. -/
def locate (old : Program) (newKeys : Array String) : Option Nat := Id.run do
  let k := min 24 newKeys.size
  let n := old.text.size / 8
  let mut best : Option (Nat × Nat) := none
  let mut ties := 0
  for pc in [0:n] do
    let mut sc := 0
    let mut q := pc
    for t in [0:k] do
      match insnAt old q with
      | some (i, w) => if normKey i == newKeys[t]! then sc := sc + 1
                       q := q + w
      | none => q := q + 1
    match best with
    | some (_, b) => if sc > b then best := some (pc, sc); ties := 0
                     else if sc = b then ties := ties + 1
    | none => best := some (pc, sc)
  match best with
  | some (pc, sc) => if ties = 0 && 2 * sc ≥ k then some pc else none
  | none => none

def diffReport (name : String) (f : Fn) (oldFile : String) (oldEntry? : Option Nat)
    (oldCuts : Option (List Nat)) (annotFile : Option String) : IO UInt32 := do
  let oldText ← if oldFile.endsWith ".so" then readSo oldFile else readProgramLean oldFile
  let old : Program := { text := oldText }
  let newKeys := keysOf f
  let oe ← match oldEntry? with
    | some e => pure (some e)
    | none =>
      let dir := (System.FilePath.mk oldFile).parent.getD "."
      let ef := dir / "Entries.lean"
      if !oldFile.endsWith ".so" && (← ef.pathExists) then pure ((← readEntries ef.toString) name)
      else pure (locate old (newKeys.map (·.2)))
  let some oe := oe | IO.eprintln "proof-aid: cannot find the old entry; pass --old-entry"; return 2
  let g := mkFn old oe
  let oldKeys := keysOf g
  IO.println s!"{name}: old entry {oe} ({g.slots.size} instructions, end {off (g.endSlot - oe)}), new entry {f.entry} ({f.slots.size} instructions, end {off (f.endSlot - f.entry)})"
  let al := lcs (oldKeys.map (·.2)) (newKeys.map (·.2))
  let mut o2n : Std.HashMap Nat Nat := {}
  for (i, j) in al do o2n := o2n.insert (oldKeys[i]!.1 - oe) (newKeys[j]!.1 - f.entry)
  -- the end slots correspond
  o2n := o2n.insert (g.endSlot - oe) (f.endSlot - f.entry)
  let changed := oldKeys.size + newKeys.size - 2 * al.size
  if changed = 0 then
    IO.println s!"  same instructions (up to code addresses){if oe = f.entry then "" else s!"; the entry moved by {(f.entry : Int) - oe}"}: entry-relative offsets are unchanged"
  IO.println s!"  aligned {al.size} instructions; {oldKeys.size - al.size} only in the old code, {newKeys.size - al.size} only in the new"
  -- hunks
  if changed > 0 then
    IO.println "  changes (old -> new):"
    let mut i := 0
    let mut j := 0
    let mut hunks := 0
    for (ai, bj) in al.push (oldKeys.size, newKeys.size) do
      if ai > i || bj > j then
        hunks := hunks + 1
        if hunks ≤ 40 then
          IO.println s!"    @@ old {off (oldKeys[i]?.map (·.1 - oe) |>.getD (g.endSlot - oe))} new {off (newKeys[j]?.map (·.1 - f.entry) |>.getD (f.endSlot - f.entry))}"
          for k in [i:ai] do
            let (pc, _) := oldKeys[k]!
            IO.println s!"    - {padR 8 (toString (pc - oe))} {(insnAt old pc).map (fun (x, _) => showInsn (pc - oe) x) |>.getD "?"}"
          for k in [j:bj] do
            let (pc, _) := newKeys[k]!
            IO.println s!"    + {padR 8 (toString (pc - f.entry))} {(insnAt f.p pc).map (fun (x, _) => showInsn (pc - f.entry) x) |>.getD "?"}"
      i := ai + 1
      j := bj + 1
    if hunks > 40 then IO.println s!"    … {hunks - 40} more hunks"
  -- mapping
  let mapOne := fun (k : Nat) =>
    match o2n[k]? with
    | some k' => (some k', if k' = k then "unchanged" else s!"moved {if k' ≥ k then "+" else "-"}{if k' ≥ k then k' - k else k - k'}")
    | none =>
      -- the slot itself changed: nearest aligned neighbours
      let before := (List.range (k + 1)).reverse.find? (o2n.contains ·)
      let after := (List.range 64).map (k + 1 + ·) |>.find? (o2n.contains ·)
      let guess := before.map fun b => o2n.getD b 0 + (k - b)
      let nb := fun (x : Option Nat) => (x.map fun b => s!"{off b} -> {off (o2n.getD b 0)}").getD "none"
      (guess, s!"CHANGED: this instruction is not in the new code; guess from the matched neighbours {nb before}, {nb after}")
  let isJoin := fun (k' : Nat) => (f.preds (f.entry + k')).length ≥ 2
  let wasJoin := fun (k : Nat) => (g.preds (oe + k)).length ≥ 2
  let showMap := fun (k : Nat) =>
    let (k', what) := mapOne k
    let extra := match k' with
      | some k' => if wasJoin k && f.mem (f.entry + k') && !isJoin k' then " (a join node before, not now)" else ""
      | none => ""
    s!"    {padR 10 (off k)} -> {padR 10 ((k'.map off).getD "?")} {what}{extra}"
  if let some cs := oldCuts then
    IO.println "  cut points:"
    for k in cs do IO.println (showMap k)
  if let some af := annotFile then
    let ks ← allOffsetsInFile af
    let moved := ks.filter fun k => (mapOne k).1 != some k
    IO.println s!"  offsets in {af}: {ks.length}, {moved.length} moved or changed"
    for k in moved do IO.println (showMap k)
  -- new loop headers / joins near the old cuts
  let heads := loopHeaders f.p f.entry
  IO.println s!"  new loop headers: {heads.map fun h => off (h - f.entry)}"
  return 0

/-! ## Running the model -/

/-- `argState`'s call entry (`Builtins.argState`, `Float.entryState`): one caller frame,
`r10` one frame up, the v3 regions (48-byte input), the arguments in `r1..`, every other
register zero, memory zero but for `mem`. -/
def callState (entry cu : Nat) (args : Array (BitVec 64)) (mem : Mem) : State :=
  let r10 := mmStackStart + BitVec.ofNat 64 (2 * stackFrameSize)
  Run.flatten
    { regs := fun r => if r.val = 10 then r10
        else if 1 ≤ r.val ∧ r.val ≤ args.size then args[r.val - 1]! else 0,
      pc := entry, mem,
      frames := [{ retPc := 0, savedRegs := fun _ => 0, savedFp := mmStackStart + 4096 }], cu,
      regions := v3Regions 48 }

/-- Run to the function's return: the CUs used, or `none` (fault or fuel). -/
partial def cuOf (p : Program) (s : State) : Option Nat :=
  let d := s.frames.length
  let rec go (fuel : Nat) (t : State) : Option Nat :=
    match fuel with
    | 0 => none
    | fuel + 1 =>
      match step p t with
      | .next t' => if t'.frames.length < d then some (s.cu - t'.cu) else go fuel (Run.flatten t')
      | .exit t' => some (s.cu - t'.cu)
      | .fault _ => none
  go (s.cu + 1) s

/-! ## `worst` -/

abbrev R := StateM UInt64

def next64 : R UInt64 := fun (s : UInt64) =>
  let s : UInt64 := s + 0x9e3779b97f4a7c15
  let z : UInt64 := (s ^^^ (s >>> 30)) * 0xbf58476d1ce4e5b9
  let z : UInt64 := (z ^^^ (z >>> 27)) * 0x94d049bb133111eb
  pure (z ^^^ (z >>> 31), s)

def below (n : Nat) : R Nat := do return (← next64).toNat % (max n 1)
def coin : R Bool := do return (← below 2) = 0

/-- A binary64 bit pattern, biased toward the classes the float code branches on:
zero and subnormals (with any number of leading zeros), the special exponents, the
exponents near the under- and overflow thresholds and near the bias, and mantissas
with few or many bits set. -/
def genF : R UInt64 := do
  let sign : UInt64 := if ← coin then 0 else 0x8000000000000000
  let m52 : UInt64 := 0xfffffffffffff
  let mant : UInt64 ← match ← below 6 with
    | 0 => pure ((← next64) &&& m52)
    | 1 => pure (((← next64) &&& m52) >>> (← below 53).toUInt64)
    | 2 => pure (← below 64).toUInt64
    | 3 => pure (m52 - (← below 16).toUInt64)
    | 4 => pure ((1 : UInt64) <<< (← below 52).toUInt64)
    | _ => pure 0
  let exp : UInt64 ← match ← below 8 with
    | 0 | 1 | 2 => pure 0
    | 3 => pure 0x7ff
    | 4 => pure (1 + (← below 64).toUInt64)
    | 5 => pure (0x7fe - (← below 64).toUInt64)
    | 6 => pure (1023 - 64 + (← below 128).toUInt64)
    | _ => pure (1 + (← below 2046).toUInt64)
  return sign ||| (exp <<< 52) ||| mant

def small : R UInt64 := do return (1 + (← below 16)).toUInt64

def mutF (x : UInt64) : R UInt64 := do
  match ← below 8 with
  | 0 => return x ^^^ ((1 : UInt64) <<< (← below 64).toUInt64)
  | 1 => return x ^^^ ((1 : UInt64) <<< (← below 8).toUInt64)
  | 2 => return x + (← small)
  | 3 => return x - (← small)
  | 4 => return x + ((← small) <<< 52)
  | 5 => return x - ((← small) <<< 52)
  | 6 => genF
  | _ => return x ^^^ 0x8000000000000000

def genF2 : R (Array UInt64) := do
  let a ← genF
  match ← below 5 with
  | 0 | 1 => return #[a, ← genF]
  | 2 =>
    let k := (← below 16).toUInt64
    let b := if ← coin then a + k else a - k
    let flip ← coin
    return #[a, if flip then b ^^^ 0x8000000000000000 else b]
  | 3 =>
    let b ← genF
    let k := (← below 8).toUInt64
    let e : UInt64 := (((a >>> 52) &&& 0x7ff) + k - 4) &&& 0x7ff
    let keep : UInt64 := 0x800fffffffffffff
    let b' : UInt64 := (b &&& keep) ||| (e <<< 52)
    return #[a, b']
  | _ =>
    let r ← next64
    let sh : UInt64 := 12 + (← below 53).toUInt64
    let hi : UInt64 := a &&& 0xfff0000000000000
    return #[a, hi ||| (r >>> sh)]

def mutF2 (x : Array UInt64) : R (Array UInt64) := do
  match ← below 6 with
  | 0 | 1 => return x.set! 0 (← mutF x[0]!)
  | 2 | 3 => return x.set! 1 (← mutF x[1]!)
  | 4 => return #[← mutF x[0]!, ← mutF x[1]!]
  | _ => return #[x[1]!, x[0]!]

/-- A 64-bit word by bit pattern: random, all ones with a few holes, a power of two
plus a little, or small. Quotient estimates overshoot most (and need the most
correction steps) for divisors whose top digit is just above a power of two and whose
low digits are nearly all ones. -/
def genWord : R Nat := do
  let r := (← next64).toNat
  match ← below 4 with
  | 0 => return r
  | 1 => let holes := (← next64).toNat &&& (← next64).toNat &&& (← next64).toNat
         return (2 ^ 64 - 1) ^^^ (holes >>> (← below 64))
  | 2 => return 2 ^ (← below 64) + r % 2 ^ (← below 20)
  | _ => return r % 2 ^ (← below 20)

/-- A 128-bit value by size class: zero, below `2^32`, below `2^64`, or full with a
chosen leading-zero count; and powers of two and all-ones patterns around them. -/
def gen128 : R Nat := do
  let r ← next64
  let r2 ← next64
  match ← below 7 with
  | 0 => return (← below 3)
  | 1 => return (r.toNat % 2 ^ 32)
  | 2 => return (r.toNat >>> (← below 64))
  | 3 =>
    let k ← below 64
    let hi := (r.toNat >>> k) ||| (2 ^ 63 >>> k)
    return hi * 2 ^ 64 + r2.toNat
  | 4 =>
    -- a top word just above a power of two (`2^j + small`) over a patterned low word
    let j ← below 64
    let hi := 2 ^ j + r.toNat % 2 ^ (min j (← below 24))
    return hi * 2 ^ 64 + (← genWord) % 2 ^ 64
  | 5 => let k ← below 128
         return (2 ^ k + (← below 16) - 8) % 2 ^ 128
  | _ => return (2 ^ 128 - 1) >>> (← below 128)

/-- `(n, d)` as the four argument words `n_lo, n_hi, d_lo, d_hi`. -/
def words (n d : Nat) : Array UInt64 :=
  #[(n % 2 ^ 64).toUInt64, (n / 2 ^ 64 % 2 ^ 64).toUInt64, (d % 2 ^ 64).toUInt64,
    (d / 2 ^ 64 % 2 ^ 64).toUInt64]

def ofWords (x : Array UInt64) : Nat × Nat :=
  (x[0]!.toNat + 2 ^ 64 * x[1]!.toNat, x[2]!.toNat + 2 ^ 64 * x[3]!.toNat)

/-- A division: `n = q·d + r` with `q`, `d` by size class and `r` random, `0` or `d - 1`
(the correction steps of the quotient estimate depend on how close `n` is to a multiple
of `d`), or `n` independent. -/
def genDiv : R (Array UInt64) := do
  let d ← gen128
  let z ← below 8
  let d1 ← below 1000
  let d := if d = 0 && z ≠ 0 then 1 + d1 else d
  if (← below 3) = 0 || d = 0 then return words (← gen128) d
  let q ← gen128
  let q := q % (2 ^ 128 / d + 1)
  let r ← match ← below 4 with
    | 0 => pure 0
    | 1 => pure (d - 1)
    | _ => do pure (((← next64).toNat * 2 ^ 64 + (← next64).toNat) % d)
  let n := q * d + r
  return words (if n < 2 ^ 128 then n else n % 2 ^ 128) d

def mutDiv (x : Array UInt64) : R (Array UInt64) := do
  let (n, d) := ofWords x
  match ← below 8 with
  | 0 | 1 => let w ← below 4
             return x.set! w (x[w]! ^^^ ((1 : UInt64) <<< (← below 64).toUInt64))
  | 2 => let w ← below 4
         return x.set! w (x[w]! ^^^ ((1 : UInt64) <<< (← below 8).toUInt64))
  | 3 => let w ← below 4
         let k ← small
         let up ← coin
         return x.set! w (if up then x[w]! + k else x[w]! - k)
  | 4 => -- move the remainder
    if d = 0 then return x
    let r ← match ← below 3 with
      | 0 => pure 0 | 1 => pure (d - 1)
      | _ => do pure (((← next64).toNat * 2 ^ 64 + (← next64).toNat) % d)
    let n' := n / d * d + r
    return words (if n' < 2 ^ 128 then n' else n) d
  | 5 => -- the next or previous multiple
    let n' := if ← coin then n + d else n - d
    return words (if n' < 2 ^ 128 then n' else n) d
  | 6 => return words n (if ← coin then d * 2 % 2 ^ 128 else d / 2)
  | _ => genDiv

/-- `v ≤ 2^127` as a two's complement 128-bit value, negated when `neg`. -/
def signed (v : Nat) (neg : Bool) : Nat := if neg then (2 ^ 128 - v) % 2 ^ 128 else v

/-- The magnitude and sign of a two's complement 128-bit value. -/
def unsigned (v : Nat) : Nat × Bool := if v < 2 ^ 127 then (v, false) else (2 ^ 128 - v, true)

/-- Magnitudes from `genDiv`/`mutDiv` that fit (at most `2^127`, halved otherwise), with signs:
`neg` for the dividend and divisor, kept where they are zero or `2^127`. -/
def sdivWords (x : Array UInt64) (na nb : Bool) : Array UInt64 :=
  let (n, d) := ofWords x
  let top := 2 ^ 127
  let (n, d) := if n ≤ top && d ≤ top then (n, d) else (n / 2, d / 2)
  words (signed n (n = top || na)) (signed d (d = top || nb))

/-- A signed division `a / b` (`__divti3`, `__modti3`), as the words of `a` and `b`. Their
`__udivti3`/`__umodti3` calls see magnitudes of at most `2^127`, so the costliest unsigned
path (64-bit quotient with `clz(d_hi) = 33`, which needs `n_hi ≥ 2^63`) only runs for
`a = i128::MIN`: half the draws are that dividend over a divisor near `2^127 / q`, `q` a
33-bit quotient, whose remainder is below `q`. -/
def genSDiv : R (Array UInt64) := do
  if (← below 2) = 0 then
    let q := 2 ^ 32 + (← next64).toNat % 2 ^ 33
    let d := 2 ^ 127 / q - (← below 64)
    return words (2 ^ 127) (signed d (← coin))
  return sdivWords (← genDiv) (← coin) (← coin)

def mutSDiv (x : Array UInt64) : R (Array UInt64) := do
  let (a, b) := ofWords x
  let (n, na) := unsigned a
  let (d, nb) := unsigned b
  match ← below 4 with
  | 0 => return words (signed n (n = 2 ^ 127 || !na)) b
  | 1 => return words a (signed d (d = 2 ^ 127 || !nb))
  | _ => return sdivWords (← mutDiv (words n d)) na nb

def gen64s (k : Nat) : R (Array UInt64) := do
  let mut out := #[]
  for _ in [0:k] do
    let c ← coin
    let r ← next64
    let sh ← below 64
    out := out.push (if c then r else r >>> sh.toUInt64)
  return out

def mut64s (x : Array UInt64) : R (Array UInt64) := do
  let w ← below x.size
  match ← below 3 with
  | 0 => return x.set! w (x[w]! ^^^ ((1 : UInt64) <<< (← below 64).toUInt64))
  | 1 => return x.set! w (x[w]! + (← small))
  | _ => return x.set! w (← next64)

/-- An f32 operand, zero-extended: random bits, a subnormal of a few significant bits, an
exponent near the subnormal range or the bias, with either sign. -/
def mulsfGenF32 : R UInt64 := do
  let sign : UInt64 := if ← coin then 0 else 0x80000000
  let mant : UInt64 ← match ← below 4 with
    | 0 => pure ((← next64) &&& 0x7fffff)
    | 1 => pure (((← next64) &&& 0x7fffff) >>> (← below 24).toUInt64)
    | 2 => pure (← below 8).toUInt64
    | _ => pure (0x7fffff - (← below 8).toUInt64)
  let exp : UInt64 ← match ← below 4 with
    | 0 => pure 0
    | 1 => pure (← below 256).toUInt64
    | 2 => pure (← below 32).toUInt64
    | _ => pure (112 + (← below 32).toUInt64)
  return sign ||| (exp <<< 23) ||| mant

def mulsfMutF32 (x : Array UInt64) : R (Array UInt64) := do
  let w ← below x.size
  match ← below 4 with
  | 0 => return x.set! w ((x[w]! ^^^ ((1 : UInt64) <<< (← below 32).toUInt64)) &&& 0xffffffff)
  | 1 => return x.set! w ((x[w]! + (← small)) &&& 0xffffffff)
  | 2 => return x.set! w ((x[w]! - (← small)) &&& 0xffffffff)
  | _ => return x.set! w (← mulsfGenF32)

/-- How `worst` explores a builtin with register arguments only. -/
structure Space where
  gen : R (Array UInt64)
  mutate : Array UInt64 → R (Array UInt64)

/-- A `powi` exponent: many bits set (the most products), its negation, or any `i32`. -/
def genPowiExp : R UInt64 := do
  match ← below 4 with
  | 0 => pure 0x7fffffff
  | 1 => pure 0x80000001
  | 2 => pure ((0xffffffff : UInt64) >>> (← below 32).toUInt64)
  | _ => pure ((← next64) &&& 0xffffffff)

/-- Flip a bit of a `powi` exponent (the low half of the second argument). -/
def mutPowiExp (x : Array UInt64) : R (Array UInt64) := do
  return x.set! 1 ((x[1]! ^^^ ((1 : UInt64) <<< (← below 32).toUInt64)) &&& 0xffffffff)

/-- `__powisf2`: an f32 base near 1 (long chains that stay finite) or from `mulsfGenF32`, and
an exponent from `genPowiExp`. -/
def genPowisf : R (Array UInt64) := do
  let a ← match ← below 3 with
    | 0 => mulsfGenF32
    | _ => do
      let d := ((← next64) &&& 0x7fffff) >>> (← below 23).toUInt64
      let one : UInt64 := 0x3f800000
      let m := if ← coin then one + d else one - d
      pure (if ← coin then m ||| 0x80000000 else m)
  return #[a, ← genPowiExp]

def mutPowisf (x : Array UInt64) : R (Array UInt64) := do
  match ← below 4 with
  | 0 | 1 => return x.set! 0 (x[0]! ^^^ ((1 : UInt64) <<< (← below 23).toUInt64))
  | 2 => return x.set! 0 (← mulsfGenF32)
  | _ => mutPowiExp x

/-- `__powidf2`: a base near 1 (long chains that stay finite) or from `genF`, and an
exponent from `genPowiExp`. -/
def genPowi : R (Array UInt64) := do
  let a ← match ← below 3 with
    | 0 => genF
    | _ => do
      let d := (← next64) >>> (12 + (← below 52).toUInt64)
      let one : UInt64 := 0x3ff0000000000000
      let m := if ← coin then one + d else one - d
      pure (if ← coin then m ||| 0x8000000000000000 else m)
  return #[a, ← genPowiExp]

def mutPowi (x : Array UInt64) : R (Array UInt64) := do
  match ← below 4 with
  | 0 | 1 => return x.set! 0 (x[0]! ^^^ ((1 : UInt64) <<< (← below 52).toUInt64))
  | 2 => return x.set! 0 (← mutF x[0]!)
  | _ => mutPowiExp x

def spaceOf : String → Option Space
  | "powidf2" => some ⟨genPowi, mutPowi⟩
  | "adddf3" | "subdf3" | "muldf3" | "divdf3" | "gedf2" | "gtdf2" | "ledf2" | "ltdf2"
  | "eqdf2" | "nedf2" | "unorddf2" => some ⟨genF2, mutF2⟩
  | "fdim" | "fminimum_num" | "fmaximum_num" | "fminimum" | "fmaximum" => some ⟨genF2, mutF2⟩
  | "negdf2" | "fixunsdfdi" =>
    some ⟨do return #[← genF], fun x => do return #[← mutF x[0]!]⟩
  | "floatundidf" => some ⟨gen64s 1, mut64s⟩
  | "udivti3" | "umodti3" => some ⟨genDiv, mutDiv⟩
  | "divti3" | "modti3" => some ⟨genSDiv, mutSDiv⟩
  | "multi3" => some ⟨gen64s 4, mut64s⟩
  | "sqrt" => some ⟨do return #[← genF], fun x => do return #[← mutF x[0]!]⟩
  | "sqrtf" => some ⟨gen64s 1, mut64s⟩
  | "mulsf3" => some ⟨do return #[← mulsfGenF32, ← mulsfGenF32], mulsfMutF32⟩
  | "powisf2" => some ⟨genPowisf, mutPowisf⟩
  | "cbrtf" => some ⟨gen64s 1, mut64s⟩
  | "cbrt" => some ⟨gen64s 1, mut64s⟩
  | "fmaf" => some ⟨gen64s 3, mut64s⟩
  | "fma" => some ⟨gen64s 3, mut64s⟩
  | _ => none

def memBuiltins : List String := ["memcpy", "memmove", "memset", "memcmp", "bcmp"]

/-- The spec's bound from the `cu-bound` executable next to this one: `(bound, cu)` per
scenario (one process call for all). -/
def cuBoundOf (name : String) (scs : Array Lean.Json) : IO (Option (Array (Nat × Nat))) := do
  let exe := ((← IO.appPath).parent.getD ".") / "cu-bound"
  unless ← exe.pathExists do return none
  let out ← IO.Process.output { cmd := exe.toString, args := #[name, "-"] }
    (some (Lean.Json.arr scs).compress)
  if out.exitCode ≠ 0 then return none
  let lines := (out.stdout.splitOn "\n").filter (· ≠ "")
  let mut res := #[]
  for l in lines do
    match Lean.Json.parse l with
    | .ok j =>
      match (j.getObjValAs? Nat "bound").toOption, (j.getObjValAs? Nat "cu").toOption with
      | some b, some left => res := res.push (b, Sbpf.Check.defaultCu - left)
      | _, _ => return none
    | .error _ => return none
  return some res

def scenarioOf (args : Array UInt64) (heap : Option (Array UInt8)) : Lean.Json :=
  let base := [("args", Lean.toJson (args.map (·.toNat)))]
  let regions := match heap with
    | some h => [("regions", Lean.Json.arr #[Lean.Json.mkObj [("vaddr", Lean.toJson mmHeapStart.toNat),
        ("len", Lean.toJson (32 * 1024)), ("writable", Lean.toJson true),
        ("data", Lean.toJson (String.join (h.toList.map fun b =>
          let s := String.ofList (Nat.toDigits 16 b.toNat)
          if s.length = 1 then "0" ++ s else s)))]])]
    | none => []
  Lean.Json.mkObj (base ++ regions)

def fmtArgs (x : Array UInt64) : String := String.intercalate " " (x.toList.map fun w => hexN w.toNat)

structure SearchResult where
  best : Array UInt64
  cu : Nat
  evals : Nat
  foundAt : Nat
  foundMs : Nat

/-- Random restarts with hill climbing (accepting equal cost, to cross plateaus), until
`target` is reached or `budget` evaluations are spent. -/
def search (p : Program) (entry : Nat) (sp : Space) (seed : UInt64) (budget : Nat)
    (target : Option Nat) (climb : Nat) (t0 : Nat) : IO SearchResult := do
  let cost := fun (x : Array UInt64) =>
    (cuOf p (callState entry 100000 (x.map fun w => BitVec.ofNat 64 w.toNat) (fun _ => 0))).getD 0
  let mut g := seed
  let mut best : Array UInt64 := #[]
  let mut bestCu := 0
  let mut evals := 0
  let mut foundAt := 0
  let mut foundMs := 0
  while evals < budget do
    let (x0, g') := sp.gen.run g
    g := g'
    let mut x := x0
    let mut c := cost x
    evals := evals + 1
    let mut stale := 0
    while stale < climb && evals < budget do
      let (y, g') := (sp.mutate x).run g
      g := g'
      let cy := cost y
      evals := evals + 1
      if cy > c then stale := 0 else stale := stale + 1
      if cy ≥ c then x := y; c := cy
      if c > bestCu then
        best := x; bestCu := c; foundAt := evals; foundMs := (← IO.monoMsNow) - t0
      if target.any (c ≥ ·) then break
    if c > bestCu then
      best := x; bestCu := c; foundAt := evals; foundMs := (← IO.monoMsNow) - t0
    if target.any (bestCu ≥ ·) then break
  return ⟨best, bestCu, evals, foundAt, foundMs⟩

/-- Memory builtins: per length, the costliest of a few data layouts (equal buffers, a
first difference at each position, overlapping pointers for `memmove`), against the
bound at that length. -/
def worstMem (name : String) (entry : Nat) (lo hi : Nat) (seed : UInt64) : IO UInt32 := do
  let p := Builtins.Generated.program
  let heap := mmHeapStart.toNat
  let mut g := seed
  let mut rows : Array (Nat × Nat × Array UInt64 × Array UInt8) := #[]
  for n in [lo:hi + 1] do
    let mut bestCu := 0
    let mut bestX : Array UInt64 := #[]
    let mut bestH : Array UInt8 := #[]
    -- compares: every first-difference position (`n` = equal buffers), aligned and at
    -- two random alignments; the others: 16 random alignments (and overlaps)
    let cmp := name = "memcmp" || name = "bcmp"
    let tries := if cmp then 3 * (n + 1) else 16
    for t in [0:tries] do
      let (layout, g') := (do
        let a ← below 64
        let b ← below 64
        let c ← below 256
        pure (a, b, c)).run g
      g := g'
      let (a, b, c) := layout
      let (a, b) := if cmp && t ≤ n then (0, 0) else (a, b)
      let pos := if cmp then t % (n + 1) else n
      -- buffers: src/a at heap + a, dst/b at heap + 4096 + b (disjoint), or overlapping
      let aAddr := heap + a
      let bAddr := if name = "memmove" && t % 2 = 1 then heap + b else heap + 4096 + b
      let mut h : Array UInt8 := Array.replicate 8192 0
      for k in [0:n] do
        h := h.set! (a + k) ((k * 7 + 1) % 256).toUInt8
        h := h.set! (4096 + b + k) ((k * 7 + 1) % 256).toUInt8
      if pos < n then h := h.set! (4096 + b + pos) (h[4096 + b + pos]! + 1)
      let args : Array UInt64 := match name with
        | "memset" => #[aAddr.toUInt64, c.toUInt64, n.toUInt64]
        | "memcpy" | "memmove" => #[bAddr.toUInt64, aAddr.toUInt64, n.toUInt64]
        | _ => #[aAddr.toUInt64, bAddr.toUInt64, n.toUInt64]
      let hm := h
      let mem : Mem := fun x =>
        let x := x.toNat
        if heap ≤ x ∧ x < heap + hm.size then BitVec.ofNat 8 hm[x - heap]!.toNat else 0
      let cu := (cuOf p (callState entry 100000 (args.map fun w => BitVec.ofNat 64 w.toNat) mem)).getD 0
      if cu > bestCu then bestCu := cu; bestX := args; bestH := h
    rows := rows.push (n, bestCu, bestX, bestH)
  let bounds ← cuBoundOf name (rows.map fun (_, _, x, h) => scenarioOf x (some h))
  IO.println s!"{name}: lengths {lo}..{hi}, costliest layout per length (cu-bound: {if bounds.isSome then "found" else "not found; build it with `lake build cu-bound`"})"
  IO.println s!"  {padL 5 "n"} {padL 6 "cu"} {padL 6 "bound"} {padL 6 "slack"}"
  let mut bad := false
  for h : i in [0:rows.size] do
    let (n, cu, _, _) := rows[i]
    let b := bounds.bind (·[i]?) |>.map (·.1)
    let slack := b.map fun b => if b ≥ cu then s!"{b - cu}" else s!"-{cu - b} OVER"
    if b.any (· < cu) then bad := true
    IO.println s!"  {padL 5 (toString n)} {padL 6 (toString cu)} {padL 6 ((b.map toString).getD "?")} {padL 6 (slack.getD "?")}"
  let loose := (List.range rows.size).filter fun i =>
    match bounds.bind (·[i]?) with
    | some (b, _) => rows[i]!.2.1 < b
    | none => false
  if bounds.isSome then
    IO.println (if bad then "  SOME LENGTH EXCEEDS ITS BOUND"
      else if loose.isEmpty then "  every length reaches its bound"
      else s!"  bound not reached at n = {loose.map (rows[·]!.1)}")
  return if bad then 1 else 0

def worstMain (name : String) (seed : UInt64) (budget : Nat) (boundArg : Option Nat)
    (lenRange : Nat × Nat) (climb : Nat) : IO UInt32 := do
  let some entry := Builtins.Generated.entry name | IO.eprintln s!"unknown builtin {name}"; return 2
  if memBuiltins.contains name then return ← worstMem name entry lenRange.1 lenRange.2 seed
  let some sp := spaceOf name | IO.eprintln s!"proof-aid: no search space for {name}"; return 2
  -- the bound, from cu-bound on any input (these bounds do not depend on the input)
  let bound ← match boundArg with
    | some b => pure (some b)
    | none => do
      let r ← cuBoundOf name #[scenarioOf #[0, 0, 0, 0] none]
      pure (r.bind (·[0]?) |>.map (·.1))
  let t0 ← IO.monoMsNow
  let res ← search Builtins.Generated.program entry sp seed budget bound climb t0
  let t1 ← IO.monoMsNow
  IO.println s!"{name}: best {res.cu} CUs at args {fmtArgs res.best}"
  IO.println s!"  found after {res.foundAt} runs, {res.foundMs} ms; searched {res.evals} runs in {t1 - t0} ms (seed {seed}, climb {climb})"
  -- cross-check in cu-bound
  let chk ← cuBoundOf name #[scenarioOf res.best none]
  match bound with
  | some b =>
    let tight := if res.cu = b then "exact: the bound is reached"
      else if res.cu < b then s!"below the bound by {b - res.cu} (not tight, or the search missed it)"
      else s!"ABOVE the bound by {res.cu - b}: the spec is wrong or the bytecode changed"
    IO.println s!"  cuBound {b}: {tight}"
  | none => IO.println "  cuBound unknown (build `lake build cu-bound`, or pass --bound N)"
  if let some #[(_, cu)] := chk then
    IO.println s!"  cu-bound run of the same input: {cu} CUs{if cu = res.cu then "" else " (MISMATCH)"}"
  return if bound.any (res.cu > ·) then 1 else 0

/-! ## Command line -/

def usage : String := "usage:
  proof-aid cfg <builtin> [--cuts K,..|--cuts-from FILE] [--max-paths N] [--blocks]
  proof-aid cfg <builtin> --diff OLD(.so|Program.lean) [--old-entry N] [--cuts K,..|--cuts-from FILE]
  proof-aid worst <builtin> [--seed S] [--evals N] [--bound N] [--climb N] [--len A..B]
Offsets K are entry-relative (`e + K`)."

structure Opts where
  pos : Array String := #[]
  flags : Std.HashMap String (Array String) := {}

def parseOpts (args : List String) : Opts := Id.run do
  let boolFlags := ["--blocks"]
  let mut o : Opts := {}
  let mut rest := args
  while !rest.isEmpty do
    match rest with
    | a :: tl =>
      if a.startsWith "--" then
        if boolFlags.contains a then
          o := { o with flags := o.flags.insert a #["1"] }; rest := tl
        else match tl with
          | v :: tl' => o := { o with flags := o.flags.insert a ((o.flags.getD a #[]).push v) }; rest := tl'
          | [] => o := { o with flags := o.flags.insert a #[] }; rest := []
      else
        o := { o with pos := o.pos.push a }; rest := tl
    | [] => pure ()
  return o

def Opts.get? (o : Opts) (k : String) : Option String := (o.flags.getD k #[]).back?
def Opts.has (o : Opts) (k : String) : Bool := o.flags.contains k

def cutsOf (o : Opts) : IO (Option (List Nat)) := do
  if let some s := o.get? "--cuts" then
    match parseCuts s with
    | some cs => return some cs
    | none => throw (IO.userError s!"bad --cuts {s}")
  if let some f := o.get? "--cuts-from" then return some (← cutsFromFile f)
  return none

def main (args : List String) : IO UInt32 := do
  let o := parseOpts args
  match o.pos.toList with
  | ["cfg", name] =>
    let some entry := Builtins.Generated.entry name
      | IO.eprintln s!"proof-aid: unknown builtin {name} (known: {Builtins.Generated.builtins})"; return 2
    let f := mkFn Builtins.Generated.program entry
    let cuts ← cutsOf o
    match o.get? "--diff" with
    | some old =>
      diffReport name f old ((o.get? "--old-entry").bind parseNat) cuts (o.get? "--cuts-from")
    | none =>
      let limit := ((o.get? "--max-paths").bind parseNat).getD 16
      cfgReport name f cuts limit (o.has "--blocks")
  | ["worst", name] =>
    let seed := ((o.get? "--seed").bind parseNat).getD 1
    let budget := ((o.get? "--evals").bind parseNat).getD 2000000
    let climb := ((o.get? "--climb").bind parseNat).getD 300
    let len := match (o.get? "--len").map (·.splitOn "..") with
      | some [a, b] => ((parseNat a).getD 0, (parseNat b).getD 40)
      | _ => (0, 40)
    worstMain name seed.toUInt64 budget ((o.get? "--bound").bind parseNat) len climb
  | _ => IO.eprintln usage; return 2

end ProofAid

def main (args : List String) : IO UInt32 := ProofAid.main args
