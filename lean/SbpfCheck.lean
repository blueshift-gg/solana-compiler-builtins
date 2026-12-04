import Sbpf.Check
import Builtins.Generated.Program
import Builtins.Generated.Entries

/-! `sbpf-check`: see `Sbpf/Check.lean`. -/

def main (args : List String) : IO UInt32 :=
  Sbpf.Check.main
    { program := Builtins.Generated.program, entry := Builtins.Generated.entry,
      builtins := Builtins.Generated.builtins, soSha256 := Builtins.Generated.soSha256 }
    args
