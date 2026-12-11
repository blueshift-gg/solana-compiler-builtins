import Builtins.Generated.Program
import Sbpf.Cfg

/-!
# The link layer's view of the harness program

The `TextView` of the harness text (`Builtins/Generated/Program.lean`), read a few bytes at a
time: with it `decide +kernel` checks that the harness holds a builtin's code at its entry
(`contains_of_view`), its calls' targets (`callsTo_of_view`), and runs the model on a
concrete entry (`runDepth_eq_runDepthV`). Only the link modules (`Builtins/Float/Fmod.lean`
and the like, which state each builtin's theorems about the harness) and the proofs not yet
moved to their own code import it.
-/

namespace Builtins

open Sbpf

/-- The text read a few bytes at a time (`runDepth_eq_runDepthV`). -/
instance : TextView Builtins.Generated.program.text := TextView.ofChunks _ _ _

end Builtins
