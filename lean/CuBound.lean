import Sbpf.Check
import Builtins.Generated.Program
import Builtins.Generated.Entries
import Builtins.Divti3
import Builtins.Modti3
import Builtins.Multi3
import Builtins.Udivti3
import Builtins.Umodti3
import Builtins.Mem.Memcpy
import Builtins.Mem.Memmove
import Builtins.Mem.Memset
import Builtins.Mem.Memcmp
import Builtins.Mem.Bcmp
import Builtins.Float.Negdf2
import Builtins.Float.Adddf3
import Builtins.Float.Subdf3
import Builtins.Float.Muldf3
import Builtins.Float.Divdf3
import Builtins.Float.Floatundidf
import Builtins.Float.Fixunsdfdi
import Builtins.Float.Gedf2
import Builtins.Float.Gtdf2

/-! `cu-bound`: `sbpf-check` plus each builtin's spec CU bound (see `Sbpf/Check.lean`).
Used by `scripts/cu-bounds.sh` (`xtask cu-bounds`). Whether a spec is proved is
`lean/proved.txt`'s business, not this file's: the float specs other than `negdf2` are
pending (`sorry`), and their bounds are checked against the longest path by
`spec-check` instead. The `divti3` and `modti3` specs are pending too. -/

open Sbpf Builtins

/-- A builtin's spec together with its `Verified` theorem at the builtin's extracted entry.
The entry is computed from the registry name, so pairing a name with another builtin's
spec or theorem does not type-check (the two entries differ). The float specs other
than `negdf2` are pending: their theorems' `sat` is `sorry`. -/
structure SpecOf (name : String) where
  spec : Spec
  verified : Verified Builtins.Generated.program ((Builtins.Generated.entry name).getD 0) spec

/-- The spec of every builtin, by `program-test` registry name. -/
def specOf : (name : String) → Option (SpecOf name)
  | "multi3" => some ⟨_, multi3_verified⟩
  | "udivti3" => some ⟨_, udivti3_verified⟩
  | "umodti3" => some ⟨_, umodti3_verified⟩
  | "divti3" => some ⟨_, divti3_verified⟩
  | "modti3" => some ⟨_, modti3_verified⟩
  | "memcpy" => some ⟨_, Mem.memcpy_verified⟩
  | "memmove" => some ⟨_, Mem.memmove_verified⟩
  | "memset" => some ⟨_, Mem.memset_verified⟩
  | "memcmp" => some ⟨_, Mem.memcmp_verified⟩
  | "bcmp" => some ⟨_, Mem.bcmp_verified⟩
  | "negdf2" => some ⟨_, Float.negdf2_verified⟩
  | "adddf3" => some ⟨_, Float.adddf3_verified⟩
  | "subdf3" => some ⟨_, Float.subdf3_verified⟩
  | "muldf3" => some ⟨_, Float.muldf3_verified⟩
  | "divdf3" => some ⟨_, Float.divdf3_verified⟩
  | "floatundidf" => some ⟨_, Float.floatundidf_verified⟩
  | "fixunsdfdi" => some ⟨_, Float.fixunsdfdi_verified⟩
  | "gedf2" => some ⟨_, Float.gedf2_verified⟩
  | "gtdf2" => some ⟨_, Float.gtdf2_verified⟩
  | _ => none

def main (args : List String) : IO UInt32 := do
  -- Every builtin the extraction knows must have a spec here.
  for b in Builtins.Generated.builtins do
    if (specOf b).isNone then
      IO.eprintln s!"cu-bound: no spec for builtin {b} (add it to lean/CuBound.lean)"
      return 2
  Sbpf.Check.main
    { program := Builtins.Generated.program, entry := Builtins.Generated.entry,
      builtins := Builtins.Generated.builtins, soSha256 := Builtins.Generated.soSha256,
      bound := fun n => (specOf n).map (·.spec.cuBound) }
    args
