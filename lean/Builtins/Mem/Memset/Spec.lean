import Builtins.Mem.Common

/-!
# `memset`: spec

The spec of `memset`, in a module of its own (the proof is
`Builtins/Mem/Memset/General.lean`), so that `lake exe spec-check` can test the spec against the
bytecode without building any proof.
-/

namespace Builtins.Mem

open Sbpf

def memsetSpec : Spec where
  pre s := V3 s ∧ Writable s (s.regs 1) (s.regs 3).toNat ∧ StackOk s ∧
    OffScratch s (s.regs 1) (s.regs 3).toNat
  post s s' := s'.regs 0 = s.regs 1 ∧ Filled s'.mem (s.regs 1) (s.regs 3).toNat ((s.regs 2).setWidth 8)
  writes s x := (x - s.regs 1).toNat < (s.regs 3).toNat
  cuBound s := if 2 < (s.regs 3).toNat then 7 + memOpCost (s.regs 3).toNat else 5 + 2 * (s.regs 3).toNat

end Builtins.Mem
