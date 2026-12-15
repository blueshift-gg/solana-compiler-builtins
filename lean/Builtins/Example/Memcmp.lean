import Builtins.Example.Entry
import Builtins.Example.Byte
import Builtins.Example.WordEq
import Builtins.Example.WordNe
import Builtins.Mem.Memcmp.General
import Builtins.Mem.Bcmp.General

/-!
# A second build: the example program's `bcmp`/`memcmp` meets the harness's semantics

`Builtins/Example/Program.lean` is the text of another program built against this crate
(`xtask verify-so --lean`); its copy of `memcmp`'s body (one function for both `memcmp` and
`bcmp`) is at slot 123 and differs from the harness's (`Example/Annot.lean`: the CFG, the
invariants, the cost).

It meets the same semantics as the harness build, `memcmpSem` and `bcmpSem`
(`memcmp_correct`, `bcmp_correct`, against `Builtins.Mem.memcmp_correct` and
`Builtins.Mem.bcmp_correct`), within its own bound `exBound` (`memcmp_verified`,
`bcmp_verified`), not the harness's (`Example/Refute.lean`). Two compilations, one semantic
spec.
-/

namespace Builtins.Example

open Sbpf Builtins.Mem

theorem memcmp_sat : Satisfies Builtins.Example.program entry exMemcmpSpec :=
  vcgen_sound_split (by simp only [CutsAnnotated, exAnnot]; decide) @vc_entry
    ⟨@CutVC.of_cases _ _ _ _ _ ExWordsEq @vc_word_eq @vc_word_ne, @vc_byte⟩

theorem memcmp_feasible : exMemcmpSpec.Feasible Builtins.Example.program entry :=
  feasible_of_memEntry (cu := 30) (r1 := 0x300000000) (r2 := 0x300000010) (r3 := 2) (r4 := 0)
    (by mem_feasible [exMemcmpSpec, memcmpSpec, V3]) (by mem_feasible [exMemcmpSpec, exBound, exCost])

/-- The copy at slot 123 meets `memcmpSem` within its own bound `exBound`. -/
theorem memcmp_verified :
    Verified Builtins.Example.program entry (memcmpSem.withBound exBound) :=
  show Verified _ _ exMemcmpSpec from ⟨memcmp_sat, memcmp_feasible, fun _ _ => rfl⟩

/-- The copy at slot 123 meets `memcmpSem`, the semantics the harness build meets
(`Builtins.Mem.memcmp_correct`). -/
theorem memcmp_correct : Correct Builtins.Example.program entry memcmpSem :=
  memcmp_verified.correct

/-- The copy at slot 123, as `bcmp`, meets `bcmpSem` within `exBound`. -/
theorem bcmp_verified : Verified Builtins.Example.program entry (bcmpSem.withBound exBound) := by
  show Verified _ _ exBcmpSpec
  refine ⟨?_, memcmp_feasible, fun _ _ => rfl⟩
  refine memcmp_sat.mono (fun _ h => h) ?_ (fun _ _ _ h => h) (fun _ _ => Nat.le_refl _)
  intro s s' _ h
  refine ⟨h, ?_⟩
  rw [← memcmpResult_eq_zero_iff]
  have ht := memcmp_toInt h
  constructor
  · intro h0; rw [h0] at ht; simpa using ht.symm
  · intro h0
    rw [h0] at ht
    exact BitVec.eq_of_toInt_eq (by simpa using ht)

/-- The copy at slot 123, as `bcmp`, meets `bcmpSem`, the semantics the harness build meets
(`Builtins.Mem.bcmp_correct`). -/
theorem bcmp_correct : Correct Builtins.Example.program entry bcmpSem :=
  bcmp_verified.correct

end Builtins.Example
