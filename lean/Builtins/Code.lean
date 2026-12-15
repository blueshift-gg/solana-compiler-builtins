import Sbpf.Chunks
import Sbpf.State

/-!
# A function's code

`xtask extract` writes each builtin's code into a module of its own
(`Builtins/Generated/Code/<Name>.lean`, which imports only this file): its slots, with the
`imm` of every internal call set to `0` (the one field the layout decides), and nothing about
where the harness put it. So the module, and everything proved from it, stays the same when
anything else in the harness changes.

* `Code`: the bytes (one little-endian `Nat`) and the length in slots; `Code.prog` is the
  program that holds just that code, at slot 0, where a leaf's proofs run.
* `Code.local main callees sites`: the local program of a function that calls others: `main`
  at slot 0, then each callee, the internal call at slot `k` of `main` (`(k, j)` in `sites`)
  set to the start of `callees[j]`.

Where a program holds a code, and how proofs move there: `Builtins/Contains.lean`.
-/

namespace Sbpf

/-- A function's code: `len` slots, byte `i` being byte `i` of the little-endian `bytes`. -/
structure Code where
  bytes : Nat
  len : Nat

/-- The text of the code alone. -/
def Code.text (c : Code) : ByteArray := ofChunks #[c.bytes] (8 * c.len) (8 * c.len)

/-- The program that holds just the code, from slot 0. -/
def Code.prog (c : Code) : Program := { text := c.text }

/-- The starts of the callees in `Code.local main cs`: one after another, after `main`. -/
def Code.starts (main : Code) (cs : List Code) : List Nat :=
  (cs.foldl (fun (acc : List Nat × Nat) c => (acc.1 ++ [acc.2], acc.2 + c.len)) ([], main.len)).1

/-- The length in slots of `Code.local main cs`. -/
def Code.localLen (main : Code) (cs : List Code) : Nat := main.len + (cs.map Code.len).sum

/-- The bytes of `Code.local main cs sites`: `main` with the `imm` of the call at slot `k` set
to reach the start of callee `j` (for `(k, j)` in `sites`; `main`'s own `imm` there is `0`),
then the callees. -/
def Code.localBytes (main : Code) (cs : List Code) (sites : List (Nat × Nat)) : Nat :=
  let st := Code.starts main cs
  let patched := sites.foldl (fun n (s : Nat × Nat) =>
    n + ((Int32.ofInt ((st.getD s.2 0 : Int) - (s.1 + 1))).toUInt32.toNat <<< (64 * s.1 + 32)))
    main.bytes
  (cs.zip st).foldl (fun n (x : Code × Nat) => n + (x.1.bytes <<< (64 * x.2))) patched

/-- The local program of `main` and the functions it calls (see the module doc). -/
def Code.local (main : Code) (cs : List Code) (sites : List (Nat × Nat)) : Program :=
  { text := ofChunks #[Code.localBytes main cs sites] (8 * Code.localLen main cs)
      (8 * Code.localLen main cs) }

end Sbpf
