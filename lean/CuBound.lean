import Sbpf.Check
import Builtins.Generated.Program
import Builtins.Generated.Entries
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
import Builtins.Float.Ledf2
import Builtins.Float.Ltdf2
import Builtins.Float.Eqdf2
import Builtins.Float.Nedf2
import Builtins.Float.Unorddf2

/-! `cu-bound`: `sbpf-check` plus each builtin's spec CU bound (see `Sbpf/Check.lean`).
Used by `scripts/cu-bounds.sh` (`xtask cu-bounds`). Whether a spec is proved is
`lean/proved.txt`'s business, not this file's. -/

open Sbpf Builtins

/-- A builtin's semantics (`SemSpec`, `Builtins/Correct.lean`) and harness bound, with its
`Verified` theorem at the builtin's extracted entry for the semantics at that bound, and its
`Correct` theorem (the build-independent statement every build must meet). The entry is
computed from the registry name, so pairing a name with another builtin's spec or theorem
does not type-check (the two entries differ). `xtask libcall-check` requires both theorems
in `lean/proved.txt`. -/
structure SpecOf (name : String) where
  sem : SemSpec
  bound : State → Nat
  verified : Verified Builtins.Generated.program ((Builtins.Generated.entry name).getD 0)
    (sem.withBound bound)
  correct : Correct Builtins.Generated.program ((Builtins.Generated.entry name).getD 0) sem

/-- The spec of every builtin, by `program-test` registry name. -/
def specOf : (name : String) → Option (SpecOf name)
  | "multi3" => some ⟨_, _, multi3_verified, multi3_correct⟩
  | "udivti3" => some ⟨_, _, udivti3_verified, udivti3_correct⟩
  | "umodti3" => some ⟨_, _, umodti3_verified, umodti3_correct⟩
  | "memcpy" => some ⟨_, _, Mem.memcpy_verified, Mem.memcpy_correct⟩
  | "memmove" => some ⟨_, _, Mem.memmove_verified, Mem.memmove_correct⟩
  | "memset" => some ⟨_, _, Mem.memset_verified, Mem.memset_correct⟩
  | "memcmp" => some ⟨_, _, Mem.memcmp_verified, Mem.memcmp_correct⟩
  | "bcmp" => some ⟨_, _, Mem.bcmp_verified, Mem.bcmp_correct⟩
  | "negdf2" => some ⟨_, _, Float.negdf2_verified, Float.negdf2_correct⟩
  | "adddf3" => some ⟨_, _, Float.adddf3_verified, Float.adddf3_correct⟩
  | "subdf3" => some ⟨_, _, Float.subdf3_verified, Float.subdf3_correct⟩
  | "muldf3" => some ⟨_, _, Float.muldf3_verified, Float.muldf3_correct⟩
  | "divdf3" => some ⟨_, _, Float.divdf3_verified, Float.divdf3_correct⟩
  | "floatundidf" => some ⟨_, _, Float.floatundidf_verified, Float.floatundidf_correct⟩
  | "fixunsdfdi" => some ⟨_, _, Float.fixunsdfdi_verified, Float.fixunsdfdi_correct⟩
  | "gedf2" => some ⟨_, _, Float.gedf2_verified, Float.gedf2_correct⟩
  | "gtdf2" => some ⟨_, _, Float.gtdf2_verified, Float.gtdf2_correct⟩
  | "ledf2" => some ⟨_, _, Float.ledf2_verified, Float.ledf2_correct⟩
  | "ltdf2" => some ⟨_, _, Float.ltdf2_verified, Float.ltdf2_correct⟩
  | "eqdf2" => some ⟨_, _, Float.eqdf2_verified, Float.eqdf2_correct⟩
  | "nedf2" => some ⟨_, _, Float.nedf2_verified, Float.nedf2_correct⟩
  | "unorddf2" => some ⟨_, _, Float.unorddf2_verified, Float.unorddf2_correct⟩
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
      bound := fun n => (specOf n).map (·.bound) }
    args
