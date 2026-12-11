import Builtins.Example.Annot

namespace Builtins.Example

open Sbpf Builtins.Mem

set_option maxHeartbeats 2000000 in
theorem vc_word_ne :
    CutVCIf Builtins.Example.program entry exMemcmpSpec (exAnnot entry) (entry + 6)
      (fun s0 s => ¬ ExWordsEq s0 s) := by
  ex_run
  rename_i s0 hpre _ s hQ hinv
  obtain ⟨⟨len, hlen, hreg⟩, hra, hrb, ⟨hs1, hs2, hs3⟩, -, -⟩ := hpre
  obtain ⟨h2, h3, hsp, hres, h5, hi, hn, hfd⟩ := hinv
  have hle := firstDiff_le s.mem (s0.regs 1) (s0.regs 2) (s0.regs 3).toNat
  have hA := (s0.regs 1).isLt
  have hB := (s0.regs 2).isLt
  have hI := (s.regs 1).isLt
  rw [hreg, accOk_v3Regions] at hra hrb
  simp only [h2, h3, h5, hsp, hreg, ← hres, memcmpResult_eq]
  rcases word_step s.mem (s0.regs 1) (s0.regs 2) (s.regs 1) _ hi hfd with ⟨hw, hfd8⟩ | ⟨hw, hfd8⟩
  all_goals try first | exact absurd hQ hw | exact absurd hw hQ
  all_goals simp only [wordAt] at hw
  all_goals vcgen_split
  all_goals vcgen_destruct
  all_goals vcgen_canon
  all_goals vcgen_solve

end Builtins.Example
