import Builtins.Float.Muldf3.Entry
import Builtins.Float.Muldf3.Norm
import Builtins.Float.Muldf3.Join

/-!
# `__muldf3`, layer 1: the bytecode computes `muldf3Impl` (proved)

`muldf3_impl`: the shipped bytecode of `__muldf3` returns `muldf3Impl a b`
(`Builtins/Float/Muldf3/Impl.lean`, a `BitVec 64` transcription of `src/float/muldf3.rs`)
for `a = r1`, `b = r2`, in `r0`, with no stores, within 195 CUs (`muldf3ImplSpec`, the
worst feasible path; tight by `muldf3_not_cu194`). The annotation (seven cut points and a final `False` one, with
variants split by whether both operands are subnormal, `bothSub`) and how the proof goes
are in `Builtins/Float/Muldf3/Annot.lean`; each obligation is two theorems, one per case
(`Builtins/Float/Muldf3/{Entry,Norm,Join}.lean`), joined by `EntryVC.of_cases` and
`CutVC.of_cases` and assembled here by `vcgen_sound_split`.

Relating `muldf3Impl` to `Ieee754.Binary64.mul` (and so proving `muldf3_verified` in
`Builtins/Float/Muldf3.lean`) is the separate, pure-math layer 2.
-/

open Sbpf

namespace Builtins.Float.Muldf3

-- The extraction found the entry (otherwise the proofs would be about slot 0, the `getD`
-- default).
#guard (Builtins.Generated.entry "muldf3").isSome

/-- The cut point after the function: its invariant is `False`. -/
theorem vc_278 : CutVC Builtins.Generated.program e₀ muldf3ImplSpec (ann e₀) (e₀ + 278) := by
  intro s0 _ _ s hinv
  simp [Annot.invAt, ann] at hinv

/-- `__muldf3` computes `muldf3Impl` of its operands, within 195 CUs. -/
theorem muldf3_impl :
    Satisfies Builtins.Generated.program ((Builtins.Generated.entry "muldf3").getD 0)
      muldf3ImplSpec :=
  vcgen_sound_split (by simp only [Sbpf.CutsAnnotated, ann]; decide)
    (@EntryVC.of_cases _ _ _ _ _ @vc_entry_bs @vc_entry_nbs)
    ⟨@CutVC.of_cases _ _ _ _ _ _ @vc_26_bs @vc_26_nbs,
     @CutVC.of_cases _ _ _ _ _ _ @vc_77_bs @vc_77_nbs,
     @CutVC.of_cases _ _ _ _ _ _ @vc_95_bs @vc_95_nbs,
     @CutVC.of_cases _ _ _ _ _ _ @vc_167_bs @vc_167_nbs,
     @CutVC.of_cases _ _ _ _ _ _ @vc_214_bs @vc_214_nbs,
     @CutVC.of_cases _ _ _ _ _ _ @vc_224_bs @vc_224_nbs,
     @CutVC.of_cases _ _ _ _ _ _ @vc_269_bs @vc_269_nbs,
     @vc_278⟩

end Builtins.Float.Muldf3
