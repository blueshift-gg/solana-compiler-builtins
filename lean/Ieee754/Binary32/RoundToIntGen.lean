import Ieee754.Gen32

/-!
# Random operands for the binary32 `roundToIntegral`

`roundArg32`: mostly values whose binade is around the integers (`2^-4 ≤ |x| < 2^26`),
with the fraction shapes of `Gen32.frac` (sparse top bits make exact integers and exact
halves, the ties) moved by up to one ulp; else any `Gen32.f32` (specials, subnormals,
huge values). Shared by `lake exe ieee-check` and `lake exe spec-check`.
-/

open Ieee754.Gen

namespace Ieee754.Gen32

def roundArg32 : Gen Binary32.Bits := do
  match ← below 4 with
  | 0 => f32
  | _ =>
    let x := mk (← bool) (123 + (← below 30)) (← frac)
    match ← below 3 with
    | 0 => return x + 1
    | 1 => return x - 1
    | _ => return x

end Ieee754.Gen32
