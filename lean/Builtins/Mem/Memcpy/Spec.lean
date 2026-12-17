import Builtins.Mem.Common

/-!
# `memcpy`: spec

The spec of `memcpy`, in a module of its own (the proof is
`Builtins/Mem/Memcpy/General.lean`), so that `lake exe spec-check` can test the spec against the
bytecode without building any proof.
-/

namespace Builtins.Mem

open Sbpf

/-- The CUs of `memcpy`. -/
def memcpyCost (n : Nat) : Nat :=
  if 2 < n then 8 + memOpCost n else 5 + 3 * n

def memcpySpec : Spec where
  pre s := V3 s ∧ Writable s (s.regs 1) (s.regs 3).toNat ∧ Readable s (s.regs 2) (s.regs 3).toNat ∧
    (Disjoint (s.regs 1) (s.regs 2) (s.regs 3).toNat ∨ s.regs 1 = s.regs 2) ∧
    StackOk s ∧ OffScratch s (s.regs 1) (s.regs 3).toNat ∧ OffScratch s (s.regs 2) (s.regs 3).toNat
  post s s' := s'.regs 0 = s.regs 1 ∧ Copied s'.mem s.mem (s.regs 1) (s.regs 2) (s.regs 3).toNat
  writes s x := (x - s.regs 1).toNat < (s.regs 3).toNat
  cuBound s := if s.regs 1 = s.regs 2 then 3 else memcpyCost (s.regs 3).toNat

end Builtins.Mem
