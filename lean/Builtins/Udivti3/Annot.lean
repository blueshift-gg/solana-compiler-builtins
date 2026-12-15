import Builtins.Udivmod128.Mag
import Builtins.Generated.Code.Udivti3

/-!
# `__udivti3`: u128 division, the spec and the annotation

The shipped bytecode of `__udivti3` (`Builtins.Generated.Code.udivti3`, from slot `e = 0` of
its code alone, `Code.udivti3.prog`), proved against `spec` by `vcgen_sound_split` with 26 cut points
(`udivti3_verified_at` in `Builtins/Udivti3/General.lean`; each obligation is a theorem of its own, in
`Builtins/Udivti3/{Entry,Q33,D64,Q64}.lean`). Every slot below, and every cut point
in `ann`, is relative to `e` (`e + 35`), and the invariants are named by that offset
(`I35`), so a build that moves the function but leaves its bytes alone needs no change
here.

**ABI** (from the harness call sites): `n = r2:r1` (hi:lo), `d = r4:r3`, quotient in `r2:r0`.
`udivmod128` is fully inlined: the function makes no calls, and uses the stack scratch
`r10 - 0x38 .. r10 - 0x8` only.

**Paths** (`Udivmod128` has the lemma library):
* `d_hi ≠ 0`, `n < d`: 0. `d = 0`: 0 (`d_lo = 0` early exit).
* `d_hi ≠ 0`, 33-bit quotient (`clz(n_hi)` within 32 of `clz(d_hi)`): `q̂ = nt / (dt + 1)` from
  the top 64 bits (cut `e + 220`, `q33_est`: `q̂ ≤ q ≤ q̂ + 4`), then the correction loop at
  `e + 231` (variant `V231`, at most 4 iterations).
* `d_hi ≠ 0`, 64-bit quotient: Hacker's Delight `divlu` of `n/2` by `v1 = d >> (64 - s)`
  with two `divlu_norm` digit loops (`e + 367`, `e + 389`; each at most 2 corrections, `kle`),
  the estimate `q0 ∈ {q, q + 1}` (`qu64_est`) and one final correction (`e + 450 .. e + 544`).
* `d_hi = 0`, `d_lo < 2^32`: two native 64-bit divisions (`div_small_core`).
* `d_hi = 0`, `d_lo ≥ 2^32`: `r2 = n_hi / d_lo`, then `divlu_norm` of the remainder:loword
  by `d_lo` (loops `e + 302`/`e + 332`).

clz chains are cut every 3 levels (`ClzMid`) so that symbolic execution stays small.
The `goto` at `e + 554` falls through into the next function (`__umodti3` today) in the
not-taken continuation; `e + 555` is a cut point with invariant `False`.

**CU bound** (244, tight): the variants are CU potentials that charge only the costs a path
can still meet (`### CU potentials` below). The longest syntactic path (283) combines loop
iterations and branches no input takes; what rules them out:
* the close-operands test (`Close`, about 10 CUs at the entry) never runs before the 64-bit
  quotient path (`q64_not_close`), and gives the 33-bit path a quotient at most 3
  (`close_div_le`);
* the 64-bit quotient path has `d_hi < 2^31` (`Hi`, `norm_hi`), so `clz(d_hi)` skips its first
  level and its last three levels cannot all fail (`V65`'s top-bit term);
* in a `divlu_norm` digit loop the second of two corrections always ends the loop, as does
  the only one when `rhat ≥ 2^31` (`LCost`, `lcost_step`): 22 and 25 CUs, not 33 and 38;
* the 64-bit estimate is never 0 there (`e + 486`), and the final correction's costliest exit
  (`r_hi = d_hi`, `r_lo ≥ d_lo`) with no borrow from `n_lo - p_lo` needs `¬ Lo`, which saved
  the entry's CU (`V544`, `not_lo_of_nb`);
* the 33-bit correction loop costs 8 per step, plus 3 once when the next-to-last step leaves
  `r_hi = d_hi` (then one step is left, `div_le_of_hi`; `RCost`).

The worst path is the 64-bit quotient path with `clz(d_hi) = 33`, two corrections in each
digit loop and that final exit: 17 + 46 + 12 + 40 + 22 + 14 + 25 + 12 + 44 + 12 = 244 with
`¬ Lo` and no borrow (16 + … + 45 + 12), or with `Lo` and a borrow (17 + … + 44 + 12). The
33-bit path's potentials stay within the bound (at most 241), the small-divisor paths' at
most 164.

The potentials also charge less where `__divti3` needs it (`specMag`, `Builtins/Udivti3/Mag.lean`):
`ml` charges the first digit loop's second correction only for `n_hi > 2^63` (`kle1`), so on
magnitudes of `i128` values the bound is 241; and `W` charges `Close` operands one
correction of the 33-bit path (`q33_close`), not three.

**No vacuity** (`Builtins/Udivti3Worst.lean`): the quotient plus one is refuted, and an input
that runs out of 243 CUs (`Builtins/Udivti3/Worst.lean`, run in the kernel) refutes the bound
minus one (`udivti3_not_cu_243`).
-/

open Sbpf Builtins.Udivmod128
set_option linter.unusedSimpArgs false

namespace Builtins.Udivti3

/-- The spec of `__udivti3`: `n = r2:r1`, `d = r4:r3`, quotient `r2:r0 = n / d` as
`BitVec 128` (so `0` for `d = 0`, `udivti3_div_zero`); the stack scratch only; at most
244 CUs (tight, `udivti3_not_cu_243`). -/
def spec : Spec where
  pre := DivPre
  post s s' := s'.regs 2 ++ s'.regs 0 = (s.regs 2 ++ s.regs 1) / (s.regs 4 ++ s.regs 3)
  writes _ _ := False
  cuBound _ := 244

/-- The `d_hi ≠ 0` paths. -/
def CtxQ (s0 : State) : Prop := s0.regs 4 ≠ 0 ∧ s0.regs 4 ≤ s0.regs 2 ∧ Dv s0 ≤ Nv s0
/-- The `d_hi = 0`, `d_lo ≥ 2^32` path. -/
def CtxD (s0 : State) : Prop := s0.regs 4 = 0 ∧ 2 ^ 32 ≤ (s0.regs 3).toNat

/-- The 33-bit path's condition, in the form its estimate needs. -/
def Q33C (nh dh : BitVec 64) : Prop := ∀ k, 2 ^ 63 ≤ nh.toNat * 2 ^ k → 2 ^ 31 ≤ dh.toNat * 2 ^ k

/-! ### CU potentials

The variant at a cut point bounds the CUs still needed from there; they add up to 244,
which `Builtins/Udivti3Worst.lean` shows tight. Each charges only the costs a path can
still meet, by the classes of the entry state (`Lo`, `Close`, `Hi`,
`Builtins/Udivmod128.lean`) and, in the loops, by the corrections left. The atoms below are
irreducible, so that `dsolve` leaves them alone; the obligations that need their value
rewrite with the `_eq` lemmas.
-/

/-- `1` unless `n_lo < d_lo`: the entry's `jge r1, r9` falls through on `Lo` (1 CU more),
and only `¬ Lo` pays for the final correction's costliest exit (`V544`). -/
@[irreducible] def dl (s0 : State) : Nat := if Lo s0 then 0 else 1

/-- `8·min(4, n / d)`: the 33-bit path's corrections (at most 4, and at most the quotient),
8 CUs each; for `Close` operands (quotient at most 3) at most 1 (`q33_close`). -/
@[irreducible] def W (s0 : State) : Nat := 8 * min (if Close s0 then 1 else 4) (Nv s0 / Dv s0)

/-- `3` unless `n_hi ≤ 2^63`: only a dividend above `2^127 + 2^64` can take two
corrections in the 64-bit path's first digit loop (`kle1`), 3 CUs more than one. Every
magnitude of an `i128` has `n_hi ≤ 2^63` (`specMag`, `Builtins/Udivti3/Mag.lean`). -/
@[irreducible] def ml (s0 : State) : Nat := if (s0.regs 2).toNat ≤ 2 ^ 63 then 0 else 3

/-- At `e + 35`: at most 26 CUs spent on `Close` operands, 16 or 17 otherwise. -/
@[irreducible] def B35 (s0 : State) : Nat := if Close s0 then 202 else dl s0 + ml s0 + 224

/-- At `e + 65` (plus `V65`'s top-bit term): the 64-bit quotient path needs `Hi`
and `¬ Close`. -/
@[irreducible] def B65 (s0 : State) : Nat :=
  if Hi s0 ∧ ¬ Close s0 then dl s0 + ml s0 + 199 else if Hi s0 then W s0 + 167 else W s0 + 160

/-- At `e + 89`. -/
@[irreducible] def B89 (s0 : State) : Nat :=
  if Hi s0 ∧ ¬ Close s0 then dl s0 + ml s0 + 178 else if Hi s0 then W s0 + 145 else W s0 + 138

theorem dl_le (s0 : State) : dl s0 ≤ 1 := by unfold dl; split <;> omega
theorem dl_lo {s0 : State} (h : Lo s0) : dl s0 = 0 := by unfold dl; simp [h]
theorem dl_nlo {s0 : State} (h : ¬ Lo s0) : dl s0 = 1 := by unfold dl; simp [h]
theorem W_eq (s0 : State) : W s0 = 8 * min (if Close s0 then 1 else 4) (Nv s0 / Dv s0) := by
  unfold W; rfl
theorem W_le (s0 : State) : W s0 ≤ 32 := by unfold W; split <;> omega
theorem W_close {s0 : State} (h : Close s0) : W s0 ≤ 8 := by
  unfold W; simp only [h, ↓reduceIte]; omega
theorem W_nclose {s0 : State} (h : ¬ Close s0) : W s0 = 8 * min 4 (Nv s0 / Dv s0) := by
  unfold W; simp only [h, ↓reduceIte]
theorem ml_le (s0 : State) : ml s0 ≤ 3 := by unfold ml; split <;> omega
theorem ml_mag {s0 : State} (h : (s0.regs 2).toNat ≤ 2 ^ 63) : ml s0 = 0 := by unfold ml; simp [h]
theorem ml_nmag {s0 : State} (h : ¬ (s0.regs 2).toNat ≤ 2 ^ 63) : ml s0 = 3 := by
  unfold ml; simp [h]
theorem B35_eq (s0 : State) : B35 s0 = if Close s0 then 202 else dl s0 + ml s0 + 224 := by
  unfold B35; rfl
theorem B65_eq (s0 : State) : B65 s0 =
    if Hi s0 ∧ ¬ Close s0 then dl s0 + ml s0 + 199 else if Hi s0 then W s0 + 167 else W s0 + 160 := by
  unfold B65; rfl
theorem B89_eq (s0 : State) : B89 s0 =
    if Hi s0 ∧ ¬ Close s0 then dl s0 + ml s0 + 178 else if Hi s0 then W s0 + 145 else W s0 + 138 := by
  unfold B89; rfl

theorem B35_close {s0 : State} (h : Close s0) : B35 s0 = 202 := by rw [B35_eq]; simp [h]
theorem B35_nclose {s0 : State} (h : ¬ Close s0) : B35 s0 = dl s0 + ml s0 + 224 := by
  rw [B35_eq]; simp [h]

/-- `e + 35 → e + 65`: what `B35` leaves for `B65`. The first case is the 64-bit quotient
path's (whose `clz` skips its first level); `Close` operands have `n / d ≤ 3`. -/
theorem b35_b65 (s0 : State) (_h4 : ¬ s0.regs 4 = 0#64) :
    (Hi s0 ∧ ¬ Close s0 ∧ B65 s0 + 25 = B35 s0) ∨ (Hi s0 ∧ B65 s0 + 26 ≤ B35 s0) ∨
      B65 s0 + 28 ≤ B35 s0 := by
  rw [B35_eq, B65_eq]
  have hW := W_le s0
  have hd := dl_le s0
  have hm := ml_le s0
  by_cases hh : Hi s0 <;> by_cases hc : Close s0 <;> simp [hh, hc] <;>
    first | omega | (have := W_close hc; omega)

/-- `e + 65 → e + 89`. -/
theorem b65_b89 (s0 : State) : B89 s0 + 21 ≤ B65 s0 := by
  rw [B65_eq, B89_eq]; split <;> (try split) <;> omega

theorem B89_lo (s0 : State) : W s0 + 138 ≤ B89 s0 := by
  rw [B89_eq]; have := W_le s0; split <;> (try split) <;> omega

theorem B89_hi {s0 : State} (h : Hi s0) : W s0 + 145 ≤ B89 s0 := by
  rw [B89_eq]; have := W_le s0; have := dl_le s0; by_cases hc : Close s0 <;> simp [h, hc] <;> omega

theorem B89_q64 {s0 : State} (h : Hi s0) (hc : ¬ Close s0) : B89 s0 = dl s0 + ml s0 + 178 := by
  rw [B89_eq]; simp [h, hc]

/-- At `e + 65`: `B65` plus 1 when `r0` (the shifted `d_hi`) has its top bit set. With
`Hi`, the clear top bit is what keeps the last three `clz` levels from all failing. -/
def V65 (s0 s : State) : Nat := cuv ((s.regs 0).toNat / 2 ^ 63 + B65 s0)

/-- At `e + 178` and `e + 220`: `c = n / d - q̂ ≤ 4` corrections ahead. -/
def V178 (s0 s : State) : Nat := cuv (8 * min 4 (Nv s0 / Dv s0 - (s.regs 0).toNat) + 61)
def V220 (s0 s : State) : Nat := cuv (8 * min 4 (Nv s0 / Dv s0 - (s.regs 0).toNat) + 19)

/-! ### 33-bit path -/

def I35 (s0 s : State) : Prop :=
  s.regs 1 = s0.regs 1 ∧ s.regs 7 = s0.regs 2 ∧ s.regs 6 = s0.regs 2 ∧ s.regs 4 = s0.regs 4 ∧
  s.regs 9 = s0.regs 3 ∧ readLE s.mem (s0.regs 10 + 18446744073709551600#64) 8 = s0.regs 3 ∧
  CtxQ s0

def I65 (s0 s : State) : Prop :=
  s.regs 1 = s0.regs 1 ∧ s.regs 7 = s0.regs 2 ∧ s.regs 6 = s0.regs 2 ∧ s.regs 4 = s0.regs 4 ∧
  readLE s.mem (s0.regs 10 + 18446744073709551600#64) 8 = s0.regs 3 ∧
  readLE s.mem (s0.regs 10 + 18446744073709551592#64) 8 = s0.regs 3 ∧
  CtxQ s0 ∧ ClzMid (s0.regs 4) (s.regs 5) (s.regs 0)

def I89 (s0 s : State) : Prop :=
  s.regs 1 = s0.regs 1 ∧ s.regs 7 = s0.regs 2 ∧ s.regs 6 = s0.regs 2 ∧ s.regs 4 = s0.regs 4 ∧
  readLE s.mem (s0.regs 10 + 18446744073709551600#64) 8 = s0.regs 3 ∧
  readLE s.mem (s0.regs 10 + 18446744073709551592#64) 8 = s0.regs 3 ∧
  CtxQ s0 ∧ Norm (s0.regs 4) (s.regs 8).toNat

def I101 (s0 s : State) : Prop :=
  s.regs 1 = s0.regs 1 ∧ s.regs 7 = s0.regs 2 ∧ s.regs 6 = s0.regs 2 ∧ s.regs 4 = s0.regs 4 ∧
  readLE s.mem (s0.regs 10 + 18446744073709551600#64) 8 = s0.regs 3 ∧
  readLE s.mem (s0.regs 10 + 18446744073709551592#64) 8 = s0.regs 3 ∧
  CtxQ s0 ∧ Q33C (s0.regs 2) (s0.regs 4)

def I130 (s0 s : State) : Prop := I101 s0 s ∧ ClzMid (s0.regs 2) (s.regs 5) (s.regs 0)

def I154 (s0 s : State) : Prop := I101 s0 s ∧ Norm (s0.regs 2) (s.regs 5).toNat

/-- After the shifts: `r6 = nt`, `r8 = dt`, the top 64 bits of the operands shifted by
`k = r3` (so that `nt`'s top bit is set). -/
def I173 (s0 s : State) : Prop :=
  s.regs 1 = s0.regs 1 ∧ s.regs 7 = s0.regs 2 ∧ s.regs 4 = s0.regs 4 ∧
  readLE s.mem (s0.regs 10 + 18446744073709551600#64) 8 = s0.regs 3 ∧
  readLE s.mem (s0.regs 10 + 18446744073709551592#64) 8 = s0.regs 3 ∧
  CtxQ s0 ∧ (s.regs 3).toNat < 64 ∧
  (s.regs 6).toNat = Nv s0 / 2 ^ (64 - (s.regs 3).toNat) ∧
  (s.regs 8).toNat = Dv s0 / 2 ^ (64 - (s.regs 3).toNat) ∧ 2 ^ 31 ≤ (s.regs 8).toNat

def I178 (s0 s : State) : Prop :=
  s.regs 1 = s0.regs 1 ∧ s.regs 7 = s0.regs 2 ∧ s.regs 4 = s0.regs 4 ∧
  readLE s.mem (s0.regs 10 + 18446744073709551600#64) 8 = s0.regs 3 ∧
  readLE s.mem (s0.regs 10 + 18446744073709551592#64) 8 = s0.regs 3 ∧
  CtxQ s0 ∧ (s.regs 0).toNat * Dv s0 ≤ Nv s0 ∧ Nv s0 / Dv s0 ≤ (s.regs 0).toNat + 4

def I220 (s0 s : State) : Prop :=
  s.regs 1 = s0.regs 1 ∧ s.regs 7 = s0.regs 2 - s.regs 2 ∧ s.regs 4 = s0.regs 4 ∧
  readLE s.mem (s0.regs 10 + 18446744073709551600#64) 8 = s0.regs 3 ∧
  readLE s.mem (s0.regs 10 + 18446744073709551592#64) 8 = s0.regs 3 ∧
  CtxQ s0 ∧ (s.regs 0).toNat * Dv s0 ≤ Nv s0 ∧ Nv s0 / Dv s0 ≤ (s.regs 0).toNat + 4 ∧
  (s.regs 2).toNat * 2 ^ 64 + (s.regs 8).toNat = (s.regs 0).toNat * Dv s0

/-- The correction loop of the 33-bit path: `-r0` is the quotient so far, `r7:r1` the
remainder, still at least the divisor. -/
def I231 (s0 s : State) : Prop :=
  s.regs 4 = s0.regs 4 ∧ s.regs 2 = s0.regs 3 ∧ s.regs 5 = s0.regs 3 ∧ CtxQ s0 ∧
  Nv s0 = (-s.regs 0).toNat * Dv s0 + ((s.regs 7).toNat * 2 ^ 64 + (s.regs 1).toNat) ∧
  Dv s0 ≤ (s.regs 7).toNat * 2 ^ 64 + (s.regs 1).toNat ∧
  Nv s0 / Dv s0 ≤ (-s.regs 0).toNat + 4

/-- `c = n / d - q` corrections left (at least 1 here): 8 CUs each, but the last two
cost 26 when the next-to-last leaves `r_hi = d_hi` (then `c = 2`, `div_le_of_hi`), and
the last alone 15. -/
def V231 (s0 s : State) : Nat :=
  cuv (RCost 7 8 3 (Nv s0 / Dv s0 - (-s.regs 0).toNat))

/-! ### 64-bit divisor, `d ≥ 2^32` -/

def I283 (s0 s : State) : Prop :=
  s.regs 1 = s0.regs 1 ∧ s.regs 7 = s0.regs 2 ∧ s.regs 5 = s0.regs 3 ∧ s.regs 9 = s0.regs 3 ∧
  CtxD s0

def I302 (s0 s : State) : Prop :=
  s.regs 1 = s0.regs 1 ∧ s.regs 7 = s0.regs 2 ∧ s.regs 2 = s0.regs 3 ∧ CtxD s0 ∧
  ClzMid (s0.regs 3) (s.regs 3) (s.regs 4)

def I332 (s0 s : State) : Prop :=
  s.regs 1 = s0.regs 1 ∧ s.regs 2 = s0.regs 3 ∧ s.regs 5 = s0.regs 3 ∧
  (s.regs 7).toNat = (s0.regs 2).toNat % (s0.regs 3).toNat ∧
  readLE s.mem (s0.regs 10 + 18446744073709551608#64) 8 = s0.regs 2 / s0.regs 3 ∧
  CtxD s0 ∧ Norm (s0.regs 3) (s.regs 4).toNat

/-- After normalizing: `r5 = v = d_lo << s` (top bit set) and `r7:r1 = (r_hi:n_lo) << s`
(`r7 < v`), so the low quotient word is `(r7:r1) / v`. -/
def I346 (s0 s : State) : Prop :=
  readLE s.mem (s0.regs 10 + 18446744073709551608#64) 8 = s0.regs 2 / s0.regs 3 ∧ CtxD s0 ∧
  2 ^ 63 ≤ (s.regs 5).toNat ∧ (s.regs 7).toNat < (s.regs 5).toNat ∧
  Nv s0 / Dv s0 = (s0.regs 2 / s0.regs 3).toNat * 2 ^ 64 +
    ((s.regs 7).toNat * 2 ^ 64 + (s.regs 1).toNat) / (s.regs 5).toNat

/-- `v = vn1·2^32 + vn0` normalized, the digits below `2^32`. -/
abbrev Dig (v vn1 vn0 : Nat) : Prop :=
  v = vn1 * 2 ^ 32 + vn0 ∧ 2 ^ 31 ≤ vn1 ∧ vn1 < 2 ^ 32 ∧ vn0 < 2 ^ 32

/-- A `divlu_norm` correction loop: the estimate `q` with `rhat = ut - q·vn1`, at least
the digit and at most 2 above it. -/
abbrev Loop (ut un v vn1 q rhat : Nat) : Prop :=
  ut < v ∧ un < 2 ^ 32 ∧ rhat + q * vn1 = ut ∧ rhat < 2 ^ 32 ∧
  (ut * 2 ^ 32 + un) / v ≤ q ∧ q ≤ (ut * 2 ^ 32 + un) / v + 2

def I367 (s0 s : State) : Prop :=
  readLE s.mem (s0.regs 10 + 18446744073709551608#64) 8 = s0.regs 2 / s0.regs 3 ∧
  s.regs 9 = 4294967295#64 ∧ CtxD s0 ∧
  Dig (readLE s.mem (s0.regs 10 + 18446744073709551600#64) 8).toNat (s.regs 6).toNat (s.regs 5).toNat ∧
  (s.regs 1).toNat < 2 ^ 32 ∧
  Loop (s.regs 7).toNat (s.regs 0).toNat (readLE s.mem (s0.regs 10 + 18446744073709551600#64) 8).toNat
    (s.regs 6).toNat (s.regs 4).toNat (s.regs 2).toNat ∧
  Nv s0 / Dv s0 = (s0.regs 2 / s0.regs 3).toNat * 2 ^ 64 +
    ((s.regs 7).toNat * 2 ^ 64 + (s.regs 0).toNat * 2 ^ 32 + (s.regs 1).toNat) /
      (readLE s.mem (s0.regs 10 + 18446744073709551600#64) 8).toNat

def V367 (s0 s : State) : Nat :=
  10 * ((s.regs 4).toNat - ((s.regs 7).toNat * 2 ^ 32 + (s.regs 0).toNat) /
    (readLE s.mem (s0.regs 10 + 18446744073709551600#64) 8).toNat) + 58

/-- After the first `divlu_norm` loop: `r4 = q1` is the first quotient digit, exactly. -/
def I374 (s0 s : State) : Prop :=
  readLE s.mem (s0.regs 10 + 18446744073709551608#64) 8 = s0.regs 2 / s0.regs 3 ∧ CtxD s0 ∧
  Dig (readLE s.mem (s0.regs 10 + 18446744073709551600#64) 8).toNat (s.regs 6).toNat (s.regs 5).toNat ∧
  (s.regs 1).toNat < 2 ^ 32 ∧ (s.regs 0).toNat < 2 ^ 32 ∧
  (s.regs 7).toNat < (readLE s.mem (s0.regs 10 + 18446744073709551600#64) 8).toNat ∧
  (s.regs 4).toNat = ((s.regs 7).toNat * 2 ^ 32 + (s.regs 0).toNat) /
    (readLE s.mem (s0.regs 10 + 18446744073709551600#64) 8).toNat ∧
  Nv s0 / Dv s0 = (s0.regs 2 / s0.regs 3).toNat * 2 ^ 64 +
    ((s.regs 7).toNat * 2 ^ 64 + (s.regs 0).toNat * 2 ^ 32 + (s.regs 1).toNat) /
      (readLE s.mem (s0.regs 10 + 18446744073709551600#64) 8).toNat

def I389 (s0 s : State) : Prop :=
  readLE s.mem (s0.regs 10 + 18446744073709551608#64) 8 = s0.regs 2 / s0.regs 3 ∧
  s.regs 3 = 4294967295#64 ∧ s.regs 8 = 4294967296#64 ∧ CtxD s0 ∧
  Dig (readLE s.mem (s0.regs 10 + 18446744073709551600#64) 8).toNat (s.regs 6).toNat (s.regs 5).toNat ∧
  (s.regs 4).toNat < 2 ^ 32 ∧
  Loop ((s.regs 7).toNat + (s.regs 0).toNat * (s.regs 6).toNat) (s.regs 1).toNat
    (readLE s.mem (s0.regs 10 + 18446744073709551600#64) 8).toNat
    (s.regs 6).toNat (s.regs 0).toNat (s.regs 7).toNat ∧
  Nv s0 / Dv s0 = (s0.regs 2 / s0.regs 3).toNat * 2 ^ 64 + (s.regs 4).toNat * 2 ^ 32 +
    (((s.regs 7).toNat + (s.regs 0).toNat * (s.regs 6).toNat) * 2 ^ 32 + (s.regs 1).toNat) /
      (readLE s.mem (s0.regs 10 + 18446744073709551600#64) 8).toNat

def V389 (s0 s : State) : Nat :=
  10 * ((s.regs 0).toNat -
    (((s.regs 7).toNat + (s.regs 0).toNat * (s.regs 6).toNat) * 2 ^ 32 + (s.regs 1).toNat) /
      (readLE s.mem (s0.regs 10 + 18446744073709551600#64) 8).toNat) + 15

/-! ### 64-bit quotient path -/

def I406 (s0 s : State) : Prop :=
  s.regs 1 = s0.regs 1 ∧ s.regs 7 = s0.regs 2 ∧ s.regs 4 = s0.regs 4 ∧
  readLE s.mem (s0.regs 10 + 18446744073709551600#64) 8 = s0.regs 3 ∧
  readLE s.mem (s0.regs 10 + 18446744073709551592#64) 8 = s0.regs 3 ∧
  CtxQ s0 ∧ Norm (s0.regs 4) (s.regs 8).toNat ∧ 32 < (s.regs 8).toNat

/-- After the shifts of the 64-bit path: `r5 = v1`, the divisor's top 64 bits (`s` in
the slot at `r10 - 0x20`), and `n_hi >> 1 : r3` the halved dividend. -/
def I424 (s0 s : State) : Prop :=
  s.regs 1 = s0.regs 1 ∧ s.regs 7 = s0.regs 2 ∧ s.regs 4 = s0.regs 4 ∧
  readLE s.mem (s0.regs 10 + 18446744073709551600#64) 8 = s0.regs 3 ∧
  readLE s.mem (s0.regs 10 + 18446744073709551592#64) 8 = s0.regs 3 ∧
  CtxQ s0 ∧ Norm (s0.regs 4) (readLE s.mem (s0.regs 10 + 18446744073709551584#64) 8).toNat ∧
  32 < (readLE s.mem (s0.regs 10 + 18446744073709551584#64) 8).toNat ∧
  (s.regs 5).toNat =
    Dv s0 / 2 ^ (64 - (readLE s.mem (s0.regs 10 + 18446744073709551584#64) 8).toNat) ∧
  2 ^ 63 ≤ (s.regs 5).toNat ∧
  (s0.regs 2).toNat / 2 * 2 ^ 64 + (s.regs 3).toNat = Nv s0 / 2

/-- What the 64-bit path keeps from the entry: the operands, `d_lo` in two slots, and
the shift `s` (normalizing `d_hi`) in a third. -/
def KeepU (s0 s : State) : Prop :=
  s.regs 1 = s0.regs 1 ∧ s.regs 7 = s0.regs 2 ∧ s.regs 4 = s0.regs 4 ∧
  readLE s.mem (s0.regs 10 + 18446744073709551600#64) 8 = s0.regs 3 ∧
  readLE s.mem (s0.regs 10 + 18446744073709551592#64) 8 = s0.regs 3 ∧
  CtxQ s0 ∧ Norm (s0.regs 4) (readLE s.mem (s0.regs 10 + 18446744073709551584#64) 8).toNat ∧
  32 < (readLE s.mem (s0.regs 10 + 18446744073709551584#64) 8).toNat

/-- `v1 = M48`: the top 64 bits of the normalized divisor. -/
def V1ok (s0 s : State) : Prop :=
  (readLE s.mem (s0.regs 10 + 18446744073709551568#64) 8).toNat =
    Dv s0 / 2 ^ (64 - (readLE s.mem (s0.regs 10 + 18446744073709551584#64) 8).toNat)

def I450 (s0 s : State) : Prop :=
  KeepU s0 s ∧ V1ok s0 s ∧ s.regs 5 = 4294967295#64 ∧
  Dig (readLE s.mem (s0.regs 10 + 18446744073709551568#64) 8).toNat (s.regs 9).toNat
    (readLE s.mem (s0.regs 10 + 18446744073709551608#64) 8).toNat ∧
  (readLE s.mem (s0.regs 10 + 18446744073709551576#64) 8).toNat < 2 ^ 32 ∧
  Loop (readLE s.mem (s0.regs 10 + 18446744073709551560#64) 8).toNat (s.regs 2).toNat
    (readLE s.mem (s0.regs 10 + 18446744073709551568#64) 8).toNat
    (s.regs 9).toNat (s.regs 8).toNat (s.regs 6).toNat ∧
  (readLE s.mem (s0.regs 10 + 18446744073709551560#64) 8).toNat * 2 ^ 64 +
    (s.regs 2).toNat * 2 ^ 32 + (readLE s.mem (s0.regs 10 + 18446744073709551576#64) 8).toNat =
    Nv s0 / 2

def V450 (s0 s : State) : Nat :=
  cuv (LCost 8 3 8 ((s.regs 8).toNat -
    ((readLE s.mem (s0.regs 10 + 18446744073709551560#64) 8).toNat * 2 ^ 32 + (s.regs 2).toNat) /
      (readLE s.mem (s0.regs 10 + 18446744073709551568#64) 8).toNat) (s.regs 6).toNat + dl s0 + 107)

/-- After the first loop of the 64-bit path: `r8 = q1`, the first digit of
`(n >> 1) / v1`, exactly. -/
def I458 (s0 s : State) : Prop :=
  KeepU s0 s ∧ V1ok s0 s ∧
  Dig (readLE s.mem (s0.regs 10 + 18446744073709551568#64) 8).toNat (s.regs 9).toNat
    (readLE s.mem (s0.regs 10 + 18446744073709551608#64) 8).toNat ∧
  (readLE s.mem (s0.regs 10 + 18446744073709551576#64) 8).toNat < 2 ^ 32 ∧ (s.regs 2).toNat < 2 ^ 32 ∧
  (readLE s.mem (s0.regs 10 + 18446744073709551560#64) 8).toNat <
    (readLE s.mem (s0.regs 10 + 18446744073709551568#64) 8).toNat ∧
  (s.regs 8).toNat = ((readLE s.mem (s0.regs 10 + 18446744073709551560#64) 8).toNat * 2 ^ 32 +
    (s.regs 2).toNat) / (readLE s.mem (s0.regs 10 + 18446744073709551568#64) 8).toNat ∧
  (readLE s.mem (s0.regs 10 + 18446744073709551560#64) 8).toNat * 2 ^ 64 +
    (s.regs 2).toNat * 2 ^ 32 + (readLE s.mem (s0.regs 10 + 18446744073709551576#64) 8).toNat =
    Nv s0 / 2

def I473 (s0 s : State) : Prop :=
  KeepU s0 s ∧ V1ok s0 s ∧ 4294967295 ≤ (s.regs 3).toNat ∧ (s.regs 3).toNat ≤ 4294967296 ∧
  Dig (readLE s.mem (s0.regs 10 + 18446744073709551568#64) 8).toNat (s.regs 9).toNat
    (readLE s.mem (s0.regs 10 + 18446744073709551608#64) 8).toNat ∧
  (s.regs 8).toNat < 2 ^ 32 ∧
  Loop ((s.regs 2).toNat + (s.regs 0).toNat * (s.regs 9).toNat) (s.regs 6).toNat
    (readLE s.mem (s0.regs 10 + 18446744073709551568#64) 8).toNat
    (s.regs 9).toNat (s.regs 0).toNat (s.regs 2).toNat ∧
  (s.regs 8).toNat * 2 ^ 32 +
    (((s.regs 2).toNat + (s.regs 0).toNat * (s.regs 9).toNat) * 2 ^ 32 + (s.regs 6).toNat) /
      (readLE s.mem (s0.regs 10 + 18446744073709551568#64) 8).toNat =
    Nv s0 / 2 / (readLE s.mem (s0.regs 10 + 18446744073709551568#64) 8).toNat

def V473 (s0 s : State) : Nat :=
  cuv (LCost 8 4 9 ((s.regs 0).toNat -
    (((s.regs 2).toNat + (s.regs 0).toNat * (s.regs 9).toNat) * 2 ^ 32 + (s.regs 6).toNat) /
      (readLE s.mem (s0.regs 10 + 18446744073709551568#64) 8).toNat) (s.regs 2).toNat + dl s0 + 68)

def I486 (s0 s : State) : Prop :=
  KeepU s0 s ∧ V1ok s0 s ∧ (s.regs 8).toNat < 2 ^ 32 ∧ (s.regs 0).toNat < 2 ^ 32 ∧
  (s.regs 8).toNat * 2 ^ 32 + (s.regs 0).toNat =
    Nv s0 / 2 / (readLE s.mem (s0.regs 10 + 18446744073709551568#64) 8).toNat

def I499 (s0 s : State) : Prop :=
  s.regs 1 = s0.regs 1 ∧ s.regs 7 = s0.regs 2 ∧ s.regs 4 = s0.regs 4 ∧ s.regs 6 = s0.regs 3 ∧
  readLE s.mem (s0.regs 10 + 18446744073709551592#64) 8 = s0.regs 3 ∧ CtxQ s0 ∧
  (s.regs 0).toNat * Dv s0 ≤ Nv s0 ∧ Nv s0 < (s.regs 0).toNat * Dv s0 + 2 * Dv s0

def I544 (s0 s : State) : Prop :=
  s.regs 1 = s0.regs 1 ∧ s.regs 7 = s0.regs 2 ∧ s.regs 4 = s0.regs 4 ∧
  readLE s.mem (s0.regs 10 + 18446744073709551592#64) 8 = s0.regs 3 ∧ CtxQ s0 ∧
  (s.regs 0).toNat * Dv s0 ≤ Nv s0 ∧ Nv s0 < (s.regs 0).toNat * Dv s0 + 2 * Dv s0 ∧
  (s.regs 2).toNat * 2 ^ 64 + (s.regs 8).toNat = (s.regs 0).toNat * Dv s0 ∧
  BorrowOf (s.regs 5) (s.regs 1) (s.regs 8)

/-- At `e + 544`: `r5` is the borrow of `n_lo - p_lo`. The final correction's exit with
`r_hi = d_hi` and `r_lo ≥ d_lo` costs 12, the others at most 9; with no borrow it
needs `¬ Lo` (`not_lo_of_nb`). -/
def V544 (s0 s : State) : Nat := cuv ((s.regs 5).toNat + dl s0 + 11)

/-! ### The annotation

The last cut point, `e + 555`, is not part of `__udivti3`: it is the slot right after
its last instruction, the `goto` at `e + 554` (the next function's entry, `__umodti3`
today). It is the end of this function's bytes, so it moves with them, whatever follows. `simp` simplifies the
not-taken continuation of a `goto` before it discards it (its path condition is
`true = false`), which would execute the next function symbolically; the cut point
stops it there, with invariant `False` (so its own obligation is vacuous). -/

def ann (e : Nat) : Annot Builtins.Generated.Code.udivti3.prog where
  cuts := [e + 35, e + 65, e + 89, e + 101, e + 130, e + 154, e + 173, e + 178, e + 220, e + 231,
           e + 283, e + 302, e + 332, e + 346, e + 367, e + 374, e + 389,
           e + 406, e + 424, e + 450, e + 458, e + 473, e + 486, e + 499, e + 544, e + 555]
  inv := fun j =>
    if j = e + 35 then some I35 else if j = e + 65 then some I65
    else if j = e + 89 then some I89 else if j = e + 101 then some I101
    else if j = e + 130 then some I130 else if j = e + 154 then some I154
    else if j = e + 173 then some I173
    else if j = e + 178 then some I178 else if j = e + 220 then some I220
    else if j = e + 231 then some I231
    else if j = e + 283 then some I283 else if j = e + 302 then some I302
    else if j = e + 332 then some I332 else if j = e + 346 then some I346
    else if j = e + 367 then some I367 else if j = e + 374 then some I374
    else if j = e + 389 then some I389
    else if j = e + 406 then some I406 else if j = e + 424 then some I424
    else if j = e + 450 then some I450 else if j = e + 458 then some I458
    else if j = e + 473 then some I473 else if j = e + 486 then some I486
    else if j = e + 499 then some I499 else if j = e + 544 then some I544
    else if j = e + 555 then some (fun _ _ => False)
    else none
  variant := fun j =>
    if j = e + 35 then some (fun s0 _ => cuv (B35 s0)) else if j = e + 65 then some V65
    else if j = e + 89 then some (fun s0 _ => cuv (B89 s0))
    else if j = e + 101 then some (fun s0 _ => cuv (W s0 + 133))
    else if j = e + 130 then some (fun s0 _ => cuv (W s0 + 107))
    else if j = e + 154 then some (fun s0 _ => cuv (W s0 + 85))
    else if j = e + 173 then some (fun s0 _ => cuv (W s0 + 66))
    else if j = e + 178 then some V178 else if j = e + 220 then some V220
    else if j = e + 231 then some V231
    else if j = e + 283 then some (fun _ _ => 154) else if j = e + 302 then some (fun _ _ => 137)
    else if j = e + 332 then some (fun _ _ => 109) else if j = e + 346 then some (fun _ _ => 95)
    else if j = e + 367 then some V367 else if j = e + 374 then some (fun _ _ => 48)
    else if j = e + 389 then some V389
    else if j = e + 406 then some (fun s0 _ => cuv (dl s0 + ml s0 + 166))
    else if j = e + 424 then some (fun s0 _ => cuv (dl s0 + ml s0 + 148))
    else if j = e + 450 then some V450 else if j = e + 458 then some (fun s0 _ => cuv (dl s0 + 107))
    else if j = e + 473 then some V473 else if j = e + 486 then some (fun s0 _ => cuv (dl s0 + 68))
    else if j = e + 499 then some (fun s0 _ => cuv (dl s0 + 56)) else if j = e + 544 then some V544
    else if j = e + 555 then some (fun _ _ => 0)
    else none


/-! ### Tactics for the obligations

`div_exec [extra]` is `vcgen_exec` with this file's spec, annotation and invariants
(plus `extra`); `div_cut [extra]` adds the common clean-up (split the paths,
destructure, close what `dsolve` can before and after substituting the register
equations). The `_entry` forms are for the entry obligation. -/

scoped syntax "div_exec" (" [" Lean.Parser.Tactic.simpArg,* "]")? : tactic
scoped syntax "div_exec_entry" (" [" Lean.Parser.Tactic.simpArg,* "]")? : tactic
scoped syntax "div_cut" (" [" Lean.Parser.Tactic.simpArg,* "]")? : tactic
scoped syntax "div_cut_entry" (" [" Lean.Parser.Tactic.simpArg,* "]")? : tactic

macro_rules
  | `(tactic| div_exec $[[$args,*]]?) => do
    let args := args.map (·.getElems) |>.getD #[]
    `(tactic| vcgen_exec [spec, ann, DivPre, CtxQ, CtxD, I35, I65, I89, I101, I130, I154, I173, I178, I220, I231, V65, V178, V220, V231, V544, I283, I302, I332, I346, I367, V367, I374, I389, V389, I406, I424, KeepU, V1ok, I450, V450, I458, I473, V473, I486, I499, I544, $args,*])
  | `(tactic| div_exec_entry $[[$args,*]]?) => do
    let args := args.map (·.getElems) |>.getD #[]
    `(tactic| vcgen_exec_entry [spec, ann, DivPre, CtxQ, CtxD, I35, I65, I89, I101, I130, I154, I173, I178, I220, I231, V65, V178, V220, V231, V544, I283, I302, I332, I346, I367, V367, I374, I389, V389, I406, I424, KeepU, V1ok, I450, V450, I458, I473, V473, I486, I499, I544, $args,*])
  | `(tactic| div_cut $[[$args,*]]?) =>
    `(tactic| (
  div_exec $[[$args,*]]?
  all_goals vsplit
  all_goals vcgen_destruct
  all_goals vcgen_canon
  all_goals try (not_cu; dsolve)
  all_goals regs_subst
  all_goals try dsolve))
  | `(tactic| div_cut_entry $[[$args,*]]?) =>
    `(tactic| (
  div_exec_entry $[[$args,*]]?
  all_goals vsplit
  all_goals vcgen_destruct
  all_goals vcgen_canon
  all_goals try (not_cu; dsolve)
  all_goals regs_subst
  all_goals try dsolve))

/-- The entry slot (`e` above), short for the obligations' statements: the code alone, from
slot 0 (`Code.udivti3.prog`). -/
scoped notation "e₀" => (0 : Nat)

end Builtins.Udivti3
