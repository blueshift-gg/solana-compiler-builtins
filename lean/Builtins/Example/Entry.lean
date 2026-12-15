import Builtins.Example.Annot

namespace Builtins.Example

open Sbpf Builtins.Mem

set_option maxHeartbeats 1000000 in
theorem vc_entry : EntryVC Builtins.Example.program entry exMemcmpSpec (exAnnot entry) := by
  ex_run
  rename_i s0 hpre _
  obtain ⟨⟨len, hlen, hreg⟩, hra, hrb, ⟨hs1, hs2, hs3⟩, hsa, hsb⟩ := hpre
  have hfd := firstDiff_le s0.mem (s0.regs 1) (s0.regs 2) (s0.regs 3).toNat
  have hfd16 := firstDiff_le (writeLE s0.mem (s0.regs 10 + 18446744073709551600#64) 8 (s0.regs 1))
    (s0.regs 1) (s0.regs 2) (s0.regs 3).toNat
  have hA := (s0.regs 1).isLt
  have hB := (s0.regs 2).isLt
  rw [hreg, accOk_v3Regions] at hra hrb
  have hres : memcmpResult (writeLE s0.mem (s0.regs 10 + 18446744073709551612#64) 4 0#64)
      (s0.regs 1) (s0.regs 2) (s0.regs 3).toNat =
      memcmpResult s0.mem (s0.regs 1) (s0.regs 2) (s0.regs 3).toNat := by
    apply memcmpResult_writeLE <;> (try simp only [toNat_add', BitVec.toNat_ofNat]) <;> omega
  have hres16 : memcmpResult (writeLE s0.mem (s0.regs 10 + 18446744073709551600#64) 8 (s0.regs 1))
      (s0.regs 1) (s0.regs 2) (s0.regs 3).toNat =
      memcmpResult s0.mem (s0.regs 1) (s0.regs 2) (s0.regs 3).toNat := by
    apply memcmpResult_writeLE <;> (try simp only [toNat_add', BitVec.toNat_ofNat]) <;> omega
  have htr (st : Bool) : translate s0.regions st (s0.regs 10 + 18446744073709551612#64) 4 =
      .ok { start := mmStackStart, len := maxCallDepth * stackFrameSize, writable := true } := by
    rw [hreg]; apply translate_v3_stack <;> (try simp only [toNat_add', BitVec.toNat_ofNat]) <;> omega
  simp only [hres, hres16, htr, Except.ok.injEq, exists_eq_left', setWidth32_ofInt64]
  all_goals vcgen_split
  all_goals vcgen_destruct
  all_goals vcgen_canon
  all_goals first | vcgen_solve | (simp [mmStackStart]; omega)

end Builtins.Example
