import Sbpf.VcgenTac
import Builtins.Float.Fmod.Annot

/-!
# `fmod`, layer 1: the tail's obligation

The cut point `e + 73` of `fmodAnnot` (`Builtins/Float/Fmod/Annot.lean`): the last step
`(r << d) mod my` (`fmodReduce_last`), the zero test and the 128 paths of the
normalization, each `fmodNorm`'s branch on its tests, at most `3 + fmodNormMax ey` CUs
(`fmodNormMax_cases`). A module of its own, so that no module of the proof needs more than
about 3 GB.
-/

namespace Builtins.Float

open Sbpf

set_option maxHeartbeats 4000000

theorem fmod_vc_73 :
    CutVC Generated.program fmodEntry fmodImplSpec (fmodAnnot fmodEntry) (fmodEntry + 73) := by
  vc_run [fmodImplSpec, fmodSpec, fmodAnnot, fmodEntry, fmodRest, fmodV73]
  rename_i s0 hpre hpc s hinv
  obtain ⟨h4, h5, hr⟩ := hinv
  rw [fmodReduce_last (by bv_omega) (by bv_omega)] at hr
  rw [← hr]
  generalize s.regs 3 <<< ((s.regs 4).toNat % 64) % s.regs 5 = q at *
  clear hr
  have hnm := fmodNormMax_cases (s.regs 1).toNat
  all_goals vcgen_split
  all_goals vcgen_destruct
  all_goals vcgen_canon
  all_goals first
    | (simp_all; done)
    | bv_omega
    | ((try simp only [← BitVec.not_lt] at *); simp [fmodTail, fmodNorm, *]; done)

end Builtins.Float
