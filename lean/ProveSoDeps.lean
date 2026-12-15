import Lean

/-!
# What a builtin's `_correct_at` theorem needs (for `xtask prove-so`)

`lake env lean --run ProveSoDeps.lean <module> <theorem>` loads the built `<module>` (a
builtin's `General` module, `Builtins.Float.Fmod.General`) and prints, for every module
`Builtins.*` it imports (itself included), each declaration with its source range and whether
`<theorem>` (`Builtins.Float.fmod_correct_at`) uses it, transitively, through its statement or
proof:

```
M <module>
D <module> <used 0|1> <code 0|1> <line> <col> <endLine> <endCol> <name>
```

(lines from 1, columns in characters from 0), where `code` says whether the declaration uses
a builtin's code (`Builtins.Generated.Code.*`), transitively. `xtask prove-so` re-elaborates the modules a
differing copy's proof needs with the copy's code substituted (`xtask/src/prove_so.rs`,
"Re-running a builtin's proof on a copy"): it leaves out the theorems that use the code but not
`<theorem>`, so that the no-vacuity and witness theorems of the harness's code, which another
copy need not meet, are not re-run. Not part of a library; nothing imports it.
-/

open Lean

namespace ProveSoDeps

def inProject (env : Environment) (n : Name) : Option Name := do
  let i ← env.getModuleIdxFor? n
  let m := env.header.moduleNames[i.toNat]!
  if (`Builtins).isPrefixOf m then some m else none

/-- The constants of the project that `root` uses, transitively (types and values). -/
partial def closure (env : Environment) (root : Name) : NameSet := Id.run do
  let mut seen : NameSet := {}
  let mut todo := #[root]
  while h : 0 < todo.size do
    let n := todo.back
    todo := todo.pop
    if seen.contains n then continue
    seen := seen.insert n
    let some ci := env.find? n | continue
    for c in ci.getUsedConstantsAsSet do
      if !seen.contains c && (inProject env c).isSome then
        todo := todo.push c
  return seen

/-- Whether `n` uses, transitively, a constant of `Builtins.Generated.Code.*` (a builtin's
code), memoized (a constant on the current path counts as not, which cuts cycles). -/
partial def codeDep (env : Environment) (n : Name) : StateM (Std.HashMap Name Bool) Bool := do
  if let some b := (← get)[n]? then return b
  modify (·.insert n false)
  let m := (inProject env n).getD .anonymous
  let mut b := (`Builtins.Generated.Code).isPrefixOf m
  if !b then
    if let some ci := env.find? n then
      for d in ci.getUsedConstantsAsSet do
        if (inProject env d).isSome && (← codeDep env d) then
          b := true
          break
  modify (·.insert n b)
  return b

end ProveSoDeps

open ProveSoDeps in
unsafe def main (args : List String) : IO UInt32 := do
  let [modS, thmS] := args
    | IO.eprintln "usage: lake env lean --run ProveSoDeps.lean <module> <theorem>"; return 2
  initSearchPath (← findSysroot)
  let toName (s : String) : Name := s.splitOn "." |>.foldl (fun n c => Name.str n c) .anonymous
  let mod := toName modS
  let thm := toName thmS
  let env ← importModules #[{ module := mod }] {}
  if (env.find? thm).isNone then
    IO.eprintln s!"{thm}: no such constant in {mod}"; return 1
  let used := closure env thm
  let mut memo : Std.HashMap Name Bool := {}
  let mut out := ""
  for m in env.header.moduleNames do
    if (`Builtins).isPrefixOf m then out := out ++ s!"M {m}\n"
  for (n, _) in env.constants.map₁.toList do
    let some m := inProject env n | continue
    let some r := declRangeExt.find? env n | continue
    let u := if used.contains n then 1 else 0
    let (isC, memo') := (codeDep env n).run memo
    memo := memo'
    let c := if isC then 1 else 0
    out := out ++ s!"D {m} {u} {c} {r.range.pos.line} {r.range.pos.column} {r.range.endPos.line} \
      {r.range.endPos.column} {n}\n"
  IO.print out
  return 0
