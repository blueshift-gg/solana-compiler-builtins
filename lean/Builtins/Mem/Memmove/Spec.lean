import Builtins.Mem.Common

/-!
# `memmove`: spec

The spec of `memmove`, in a module of its own (the proof is
`Builtins/Mem/Memmove/General.lean`), so that `lake exe spec-check` can test the spec against the
bytecode without building any proof.
-/

namespace Builtins.Mem

open Sbpf

def memmoveSpec : Spec where
  pre s := V3 s ∧ Writable s (s.regs 1) (s.regs 3).toNat ∧ Readable s (s.regs 2) (s.regs 3).toNat ∧
    StackOk s ∧ OffScratch s (s.regs 1) (s.regs 3).toNat ∧ OffScratch s (s.regs 2) (s.regs 3).toNat
  post s s' := s'.regs 0 = s.regs 1 ∧ Copied s'.mem s.mem (s.regs 1) (s.regs 2) (s.regs 3).toNat
  writes s x := (x - s.regs 1).toNat < (s.regs 3).toNat
  cuBound s :=
    let n := (s.regs 3).toNat
    if 2 < n then 6 + memOpCost n else if n = 0 then 6 else if n = 1 then 10 else 21

end Builtins.Mem
