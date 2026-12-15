import Ieee754.Binary32
import Builtins.Float.CmpSpec

/-!
# The results of the f32 comparison libcalls, in terms of the reference model

What the specs of `__gesf2` … `__unordsf2` say, stated with the IEEE predicates of
`Ieee754.Binary32` and nothing about the bytecode (the proofs are
`Builtins/Float/CmpSf.lean`). A spec module may import this one: it holds definitions
only.

An f32 argument travels in a 64-bit register, its bits in the low half (`f32Arg`). LLVM's
callers zero-extend it (a softened `float` libcall argument is `zeroext`), but the specs
assume nothing about the high half: every build of these libcalls must ignore it.

The values are compiler-builtins' (`float/cmp.rs`), as for the f64 comparisons
(`CmpSpec.lean`): `__lesf2`, `__ltsf2`, `__eqsf2` and `__nesf2` return
`to_default_cmp_result` (`-1`, `0`, `1` for `<`, `=`, `>`, and `1` when unordered),
`__unordsf2` `1` or `0`, as an `i64` (`CmpResult = isize`). Callers read it as the f64
ones do: the sign of the low 32 bits for `<`, `≤`, `>`, `≥` (`lo32`), the whole register
against 0 for `==`, `!=` and the NaN tests.
-/

namespace Builtins.Float

open Ieee754

/-- The f32 an argument register holds: its low 32 bits. -/
def f32Arg (r : BitVec 64) : Binary32.Bits := r.setWidth 32

/-- `to_default_cmp_result` of the f32 comparison of `a` and `b`: `-1` if `a < b`, `0`
if `a = b` (`-0 = +0`), and `1` if `a > b` or either is NaN. -/
def leResultSf (a b : Binary32.Bits) : BitVec 64 :=
  if Binary32.lt a b then -1 else if Binary32.eq a b then 0 else 1

/-- `__unordsf2`'s result: `1` if either operand is NaN, else `0`. -/
def unordResultSf (a b : Binary32.Bits) : BitVec 64 :=
  if Binary32.unord a b then 1 else 0

end Builtins.Float
