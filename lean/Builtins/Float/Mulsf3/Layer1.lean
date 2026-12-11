import Builtins.Float.Mulsf3.Entry
import Builtins.Float.Mulsf3.Norm

/-!
# `__mulsf3`, layer 1: the bytecode computes `mulsf3Impl` (proved)

`mulsf3_impl`: the shipped bytecode of `__mulsf3` returns `mulsf3Impl a b`
(`Builtins/Float/Mulsf3/Impl.lean`, a `BitVec 64` transcription of `src/float/mulsf3.rs`)
for `a = r1`, `b = r2`, in `r0`, with no stores, within 89 CUs (`mulsf3ImplSpec`, the worst
feasible path; tight by `mulsf3_not_cu88`). The annotation is `mulsf3Annot`
(`Builtins/Float/Mulsf3/Annot.lean`), its obligations `Builtins/Float/Mulsf3/{Entry,Norm}.lean`,
assembled here by `vcgen_sound_split`.
-/

open Sbpf

namespace Builtins.Float

set_option maxRecDepth 100000 in
/-- `__mulsf3` computes `mulsf3Impl` of its operands, within 89 CUs. -/
theorem mulsf3_impl : Satisfies Generated.program mulsf3Entry mulsf3ImplSpec :=
  vcgen_sound_split
    (by simp only [Sbpf.CutsAnnotated, mulsf3Annot, mulsf3Entry, Sbpf.reduceClosedGetD]; decide)
    @mulsf_vc_entry
    ⟨@mulsf_vc_40, @mulsf_vc_99, @mulsf_vc_117, @mulsf_vc_161⟩

end Builtins.Float
