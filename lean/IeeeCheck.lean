import Ieee754.Gen

/-!
# `lake exe ieee-check`: the binary64 model against the host's `Float`

Runs every operation of `Ieee754.Binary64` on random bit patterns and compares it with
the host's IEEE-754 double (`Float`, the C `double` operations):

* `add`, `sub`, `mul`, `div`, `ofNat64`: bit-exact, except that a NaN result only
  needs a NaN on the other side (`AgreesNaN`, the builtin contract);
* `toNat64Sat`: equal to `Float.toUInt64`, which saturates like Rust's `as u64`
  (NaN and negatives to 0, `≥ 2^64` to `u64::MAX`);
* `ge`, `gt` (and `le`, `lt`, `eq`): equal to the host's `≥`, `>`, `≤`, `<`, `==`;
  `unord`: either is NaN on the host.

Our builtins match the host bit for bit (`program-test`), so the host is the oracle.
Operands are biased toward specials, subnormals, binade edges, sparse significands
(exact results and rounding ties), cancellation and subnormal/overflowing results.

Usage: `ieee-check [N] [SEED]`, `N` draws per operation (default `10^6`). Exits 1 on
any mismatch, printing the first few.
-/

open Ieee754.Binary64 Ieee754.Gen

namespace IeeeCheck

/-! ## Host side -/

def toHost (x : Bits) : Float := Float.ofBits x.toNat.toUInt64

def ofHost (f : Float) : Bits := BitVec.ofNat 64 f.toBits.toNat

/-! ## The check -/

structure Tally where
  name : String
  runs : Nat := 0
  bad : Nat := 0
  shown : Array String := #[]

def Tally.record (t : Tally) (ok : Bool) (msg : Unit → String) : Tally :=
  if ok then { t with runs := t.runs + 1 }
  else
    { t with runs := t.runs + 1, bad := t.bad + 1,
             shown := if t.shown.size < 10 then t.shown.push (msg ()) else t.shown }

def binOp (name : String) (model : Bits → Bits → Bits) (host : Float → Float → Float)
    (n : Nat) : Gen Tally := do
  let mut t : Tally := { name }
  for _ in [0:n] do
    let (a, b) ← pair
    let m := model a b
    let h := ofHost (host (toHost a) (toHost b))
    t := t.record (decide (AgreesNaN m h)) fun _ =>
      s!"{name} {hex a} {hex b}: model {hex m}, host {hex h}"
  return t

def cmpOp (name : String) (model : Bits → Bits → Bool) (host : Float → Float → Bool)
    (n : Nat) : Gen Tally := do
  let mut t : Tally := { name }
  for _ in [0:n] do
    let (a, b) ← pair
    let m := model a b
    let h := host (toHost a) (toHost b)
    t := t.record (m == h) fun _ => s!"{name} {hex a} {hex b}: model {m}, host {h}"
  return t

def ofNatOp (n : Nat) : Gen Tally := do
  let mut t : Tally := { name := "ofNat64" }
  for _ in [0:n] do
    let u ← u64Arg
    let m := ofNat64 u
    let h := ofHost u.toNat.toUInt64.toFloat
    t := t.record (m == h) fun _ => s!"ofNat64 {hex u}: model {hex m}, host {hex h}"
  return t

def toNatOp (n : Nat) : Gen Tally := do
  let mut t : Tally := { name := "toNat64Sat" }
  for _ in [0:n] do
    let a ← fixArg
    let m := toNat64Sat a
    let h := BitVec.ofNat 64 (toHost a).toUInt64.toNat
    t := t.record (m == h) fun _ => s!"toNat64Sat {hex a}: model {hex m}, host {hex h}"
  return t

def checks (n : Nat) : List (Gen Tally) :=
  [binOp "add" add (· + ·) n, binOp "sub" sub (· - ·) n, binOp "mul" mul (· * ·) n,
   binOp "div" div (· / ·) n, ofNatOp n, toNatOp n,
   cmpOp "ge" ge (fun x y => decide (x ≥ y)) n, cmpOp "gt" gt (fun x y => decide (x > y)) n,
   cmpOp "le" le (fun x y => decide (x ≤ y)) n, cmpOp "lt" lt (fun x y => decide (x < y)) n,
   cmpOp "eq" eq (fun x y => x == y) n, cmpOp "unord" unord (fun x y => x.isNaN || y.isNaN) n]

end IeeeCheck

open IeeeCheck in
def main (args : List String) : IO UInt32 := do
  let n := (args[0]? >>= String.toNat?).getD 1000000
  let seed := (args[1]? >>= String.toNat?).getD 0x1eee754
  let mut g : Rng := ⟨seed.toUInt64⟩
  let mut bad := 0
  for c in checks n do
    let (t, g') := c.run g
    g := g'
    IO.println s!"{t.name}: {t.runs} draws, {t.bad} mismatches"
    for m in t.shown do IO.println s!"  {m}"
    bad := bad + t.bad
  if bad = 0 then
    IO.println "ieee-check: OK"
    return 0
  else
    IO.eprintln s!"ieee-check: {bad} mismatches"
    return 1
