import Sbpf.Check
import Builtins.Generated.Program
import Builtins.Generated.Entries
import Builtins.Multi3
import Builtins.Udivti3
import Builtins.Umodti3
import Builtins.Divti3
import Builtins.Modti3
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
import Builtins.Float.Fixdfdi
import Builtins.Float.Floatdidf
import Builtins.Float.Floatsidf
import Builtins.Float.Floatunsidf
import Builtins.Float.Floor
import Builtins.Float.Ceil
import Builtins.Float.Trunc
import Builtins.Float.RoundAway
import Builtins.Float.Rint
import Builtins.Float.Fdim
import Builtins.Float.Powidf2
import Builtins.Float.FminimumNum
import Builtins.Float.FmaximumNum
import Builtins.Float.Fminimum
import Builtins.Float.Fmaximum
import Builtins.Float.Gesf2
import Builtins.Float.Gtsf2
import Builtins.Float.Lesf2
import Builtins.Float.Ltsf2
import Builtins.Float.Eqsf2
import Builtins.Float.Nesf2
import Builtins.Float.Unordsf2
import Builtins.Float.Extendsfdf2
import Builtins.Float.Truncdfsf2
import Builtins.Float.Fixunssfdi
import Builtins.Float.Fixsfdi
import Builtins.Float.Floatundisf
import Builtins.Float.Floatdisf
import Builtins.Float.Floatunsisf
import Builtins.Float.Floatsisf
import Builtins.Float.Fixunsdfti
import Builtins.Float.Fixdfti
import Builtins.Float.Fixunssfti
import Builtins.Float.Fixsfti
import Builtins.Float.Floatuntidf
import Builtins.Float.Floattidf
import Builtins.Float.Floatuntisf
import Builtins.Float.Floattisf
import Builtins.Float.FminimumNumf
import Builtins.Float.FmaximumNumf
import Builtins.Float.Fminimumf
import Builtins.Float.Fmaximumf
import Builtins.Float.Floorf
import Builtins.Float.Ceilf
import Builtins.Float.Truncf
import Builtins.Float.Roundf
import Builtins.Float.Rintf
import Builtins.Float.Fmod
import Builtins.Float.Fmodf
import Builtins.Float.Sqrt
import Builtins.Float.Sqrtf
import Builtins.Float.Divsf3
import Builtins.Float.Mulsf3
import Builtins.Float.Addsf3
import Builtins.Float.Subsf3
import Builtins.Float.Fdimf
import Builtins.Float.Cbrtf
import Builtins.Float.Powisf2
import Builtins.Float.Cbrt
import Builtins.Float.Fmaf
import Builtins.Float.Fma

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
  | "divti3" => some ⟨_, _, divti3_verified, divti3_correct⟩
  | "modti3" => some ⟨_, _, modti3_verified, modti3_correct⟩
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
  | "fixdfdi" => some ⟨_, _, Float.fixdfdi_verified, Float.fixdfdi_correct⟩
  | "floatdidf" => some ⟨_, _, Float.floatdidf_verified, Float.floatdidf_correct⟩
  | "floatsidf" => some ⟨_, _, Float.floatsidf_verified, Float.floatsidf_correct⟩
  | "floatunsidf" => some ⟨_, _, Float.floatunsidf_verified, Float.floatunsidf_correct⟩
  | "floor" => some ⟨_, _, Float.floor_verified, Float.floor_correct⟩
  | "ceil" => some ⟨_, _, Float.ceil_verified, Float.ceil_correct⟩
  | "trunc" => some ⟨_, _, Float.trunc_verified, Float.trunc_correct⟩
  | "round" => some ⟨_, _, Float.round_verified, Float.round_correct⟩
  | "rint" => some ⟨_, _, Float.rint_verified, Float.rint_correct⟩
  | "fdim" => some ⟨_, _, Float.fdim_verified, Float.fdim_correct⟩
  | "powidf2" => some ⟨_, _, Float.powidf2_verified, Float.powidf2_correct⟩
  | "fminimum_num" => some ⟨_, _, Float.fminimum_num_verified, Float.fminimum_num_correct⟩
  | "fmaximum_num" => some ⟨_, _, Float.fmaximum_num_verified, Float.fmaximum_num_correct⟩
  | "fminimum" => some ⟨_, _, Float.fminimum_verified, Float.fminimum_correct⟩
  | "fmaximum" => some ⟨_, _, Float.fmaximum_verified, Float.fmaximum_correct⟩
  | "gesf2" => some ⟨_, _, Float.gesf2_verified, Float.gesf2_correct⟩
  | "gtsf2" => some ⟨_, _, Float.gtsf2_verified, Float.gtsf2_correct⟩
  | "lesf2" => some ⟨_, _, Float.lesf2_verified, Float.lesf2_correct⟩
  | "ltsf2" => some ⟨_, _, Float.ltsf2_verified, Float.ltsf2_correct⟩
  | "eqsf2" => some ⟨_, _, Float.eqsf2_verified, Float.eqsf2_correct⟩
  | "nesf2" => some ⟨_, _, Float.nesf2_verified, Float.nesf2_correct⟩
  | "unordsf2" => some ⟨_, _, Float.unordsf2_verified, Float.unordsf2_correct⟩
  | "extendsfdf2" => some ⟨_, _, Float.extendsfdf2_verified, Float.extendsfdf2_correct⟩
  | "truncdfsf2" => some ⟨_, _, Float.truncdfsf2_verified, Float.truncdfsf2_correct⟩
  | "fixunssfdi" => some ⟨_, _, Float.fixunssfdi_verified, Float.fixunssfdi_correct⟩
  | "fixsfdi" => some ⟨_, _, Float.fixsfdi_verified, Float.fixsfdi_correct⟩
  | "floatundisf" => some ⟨_, _, Float.floatundisf_verified, Float.floatundisf_correct⟩
  | "floatdisf" => some ⟨_, _, Float.floatdisf_verified, Float.floatdisf_correct⟩
  | "floatunsisf" => some ⟨_, _, Float.floatunsisf_verified, Float.floatunsisf_correct⟩
  | "floatsisf" => some ⟨_, _, Float.floatsisf_verified, Float.floatsisf_correct⟩
  | "fixunsdfti" => some ⟨_, _, Float.fixunsdfti_verified, Float.fixunsdfti_correct⟩
  | "fixdfti" => some ⟨_, _, Float.fixdfti_verified, Float.fixdfti_correct⟩
  | "fixunssfti" => some ⟨_, _, Float.fixunssfti_verified, Float.fixunssfti_correct⟩
  | "fixsfti" => some ⟨_, _, Float.fixsfti_verified, Float.fixsfti_correct⟩
  | "floatuntidf" => some ⟨_, _, Float.floatuntidf_verified, Float.floatuntidf_correct⟩
  | "floattidf" => some ⟨_, _, Float.floattidf_verified, Float.floattidf_correct⟩
  | "floatuntisf" => some ⟨_, _, Float.floatuntisf_verified, Float.floatuntisf_correct⟩
  | "floattisf" => some ⟨_, _, Float.floattisf_verified, Float.floattisf_correct⟩
  | "fminimum_numf" => some ⟨_, _, Float.fminimum_numf_verified, Float.fminimum_numf_correct⟩
  | "fmaximum_numf" => some ⟨_, _, Float.fmaximum_numf_verified, Float.fmaximum_numf_correct⟩
  | "fminimumf" => some ⟨_, _, Float.fminimumf_verified, Float.fminimumf_correct⟩
  | "fmaximumf" => some ⟨_, _, Float.fmaximumf_verified, Float.fmaximumf_correct⟩
  | "floorf" => some ⟨_, _, Float.floorf_verified, Float.floorf_correct⟩
  | "ceilf" => some ⟨_, _, Float.ceilf_verified, Float.ceilf_correct⟩
  | "truncf" => some ⟨_, _, Float.truncf_verified, Float.truncf_correct⟩
  | "roundf" => some ⟨_, _, Float.roundf_verified, Float.roundf_correct⟩
  | "rintf" => some ⟨_, _, Float.rintf_verified, Float.rintf_correct⟩
  | "fmod" => some ⟨_, _, Float.fmod_verified, Float.fmod_correct⟩
  | "fmodf" => some ⟨_, _, Float.fmodf_verified, Float.fmodf_correct⟩
  | "sqrt" => some ⟨_, _, Float.sqrt_verified, Float.sqrt_correct⟩
  | "sqrtf" => some ⟨_, _, Float.sqrtf_verified, Float.sqrtf_correct⟩
  | "divsf3" => some ⟨_, _, Float.divsf3_verified, Float.divsf3_correct⟩
  | "mulsf3" => some ⟨_, _, Float.mulsf3_verified, Float.mulsf3_correct⟩
  | "addsf3" => some ⟨_, _, Float.addsf3_verified, Float.addsf3_correct⟩
  | "subsf3" => some ⟨_, _, Float.subsf3_verified, Float.subsf3_correct⟩
  | "fdimf" => some ⟨_, _, Float.fdimf_verified, Float.fdimf_correct⟩
  | "cbrtf" => some ⟨_, _, Float.cbrtf_verified, Float.cbrtf_correct⟩
  | "powisf2" => some ⟨_, _, Float.powisf2_verified, Float.powisf2_correct⟩
  | "cbrt" => some ⟨_, _, Float.cbrt_verified, Float.cbrt_correct⟩
  | "fmaf" => some ⟨_, _, Float.fmaf_verified, Float.fmaf_correct⟩
  | "fma" => some ⟨_, _, Float.fma_verified, Float.fma_correct⟩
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
