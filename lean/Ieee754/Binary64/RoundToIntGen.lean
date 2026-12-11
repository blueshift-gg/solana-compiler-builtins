import Ieee754.Gen

/-!
# Random operands for `roundToIntegral`

`roundArg`: mostly values whose binade is around the integers (`2^-5 ≤ |x| < 2^56`),
with the fraction shapes of `Gen.frac` (sparse top bits make exact integers and exact
halves, the ties) moved by up to one ulp; else any `Gen.f64` (specials, subnormals,
huge values). Shared by `lake exe ieee-check` and `lake exe spec-check`.
-/

open Ieee754.Binary64

namespace Ieee754.Gen

def roundArg : Gen Bits := do
  match ← below 4 with
  | 0 => f64
  | _ =>
    let x := mk (← bool) (1018 + (← below 61)) (← frac)
    match ← below 3 with
    | 0 => return x + 1
    | 1 => return x - 1
    | _ => return x

end Ieee754.Gen
