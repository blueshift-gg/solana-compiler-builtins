import Builtins.Mem.Memcmp.Annot

/-!
# `bcmp`: spec

The spec of `bcmp`, in a module of its own (the proof is
`Builtins/Mem/Bcmp/General.lean`), so that `lake exe spec-check` can test the spec against the
bytecode without building any proof.
-/

namespace Builtins.Mem

open Sbpf

def bcmpSpec : Spec :=
  { memcmpSpec with
    post := fun s s' => memcmpSpec.post s s' ∧
      ((s'.regs 0).setWidth 32 = 0 ↔ PrefixEq s.mem (s.regs 1) (s.regs 2) (s.regs 3).toNat) }

end Builtins.Mem
