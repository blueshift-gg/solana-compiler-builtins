import Builtins.Example.Annot

namespace Builtins.Example

open Sbpf Builtins.Mem

set_option maxHeartbeats 1000000 in
theorem vc_byte :
    CutVC Builtins.Example.program entry exMemcmpSpec (exAnnot entry) (entry + 61) := by
  ex_run
  rename_i s0 hpre _ s hinv
  obtain ⟨⟨len, hlen, hreg⟩, hra, hrb, -, -, -⟩ := hpre
  obtain ⟨h2, h3, h7, hres, h0, hi, hn, hfd⟩ := hinv
  have hle := firstDiff_le s.mem (s0.regs 1) (s0.regs 2) (s0.regs 3).toNat
  have hA := (s0.regs 1).isLt
  have hB := (s0.regs 2).isLt
  have hI := (s.regs 1).isLt
  rw [hreg, accOk_v3Regions] at hra hrb
  simp only [h2, h3, h7, h0, hreg, ← hres, memcmpResult_eq]
  rcases byte_step s.mem (s0.regs 1) (s0.regs 2) (s.regs 1) _ hi hfd with ⟨hb, hfd1⟩ | ⟨hb, hfd1⟩
  all_goals vcgen_split
  all_goals vcgen_destruct
  all_goals vcgen_canon
  all_goals vcgen_solve

end Builtins.Example
