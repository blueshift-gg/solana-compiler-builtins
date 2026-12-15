import Ieee754.Binary64

/-!
# The results of the f64 comparison libcalls, in terms of the reference model

What the specs of `__ledf2`, `__ltdf2`, `__eqdf2`, `__nedf2` and `__unorddf2` say the
result is, stated with the IEEE predicates of `Ieee754.Binary64` and nothing about the
bytecode (the proofs are `Builtins/Float/Cmp.lean`). A spec module may import this one:
it holds definitions only.

The values are compiler-builtins' (`float/cmp.rs`): `__ledf2`, `__ltdf2`, `__eqdf2` and
`__nedf2` all return `to_default_cmp_result` of the three-way comparison (`-1`, `0`, `1`
for `<`, `=`, `>`, and `1` when unordered), `__unorddf2` returns `1` or `0`. The return
type there is `CmpResult = isize`, an `i64` on sBPF, so the value is the whole register.

LLVM's sBPF callers read the result two ways (`libcall-probe`'s assembly): for `<`, `≤`
and `>` they sign-extend the low 32 bits (`r0 <<= 32; r0 s>>= 32`, or only `r0 <<= 32`
for a sign test), for `==`, `!=` and the NaN tests they compare all 64 bits with 0
(`if r0 == 0`). `lo32` is the first view; the specs state the predicate in both.
-/

namespace Builtins.Float

open Ieee754.Binary64

/-- `to_default_cmp_result` of the comparison of `a` and `b`: `-1` if `a < b`, `0` if
`a = b` (`-0 = +0`), and `1` if `a > b` or either is NaN. -/
def leResult (a b : Bits) : BitVec 64 :=
  if lt a b then -1 else if eq a b then 0 else 1

/-- `__unorddf2`'s result: `1` if either operand is NaN, else `0`. -/
def unordResult (a b : Bits) : BitVec 64 :=
  if unord a b then 1 else 0

/-- The low 32 bits of a register, read as an `i32` (the caller's sign-extended view). -/
def lo32 (r : BitVec 64) : Int := (r.setWidth 32).toInt

end Builtins.Float
