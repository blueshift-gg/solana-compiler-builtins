import Builtins.Udivmod128

/-!
# `__umodti3`: u128 remainder, the spec and the annotation

The shipped bytecode of `__umodti3` (entry slot `e = Generated.entry "umodti3"`), proved
against `spec` by `vcgen_sound_split` with 26 cut points (`umodti3_verified` in
`Builtins/Umodti3.lean`; each obligation is a theorem of its own, in
`Builtins/Umodti3/{Entry,Q33,D64,Q64}.lean`). As in `__udivti3`, every slot below
and every cut point in `ann` is relative to `e`, and the invariants are named by that
offset.

**ABI** (from the harness call site at slot 3018): `n = r2:r1` (hi:lo), `d = r4:r3`,
remainder in `r2:r0`. `udivmod128` is fully inlined: no calls; the stack scratch
`r10 - 0x30 .. r10 - 0x8` only.

**Paths** (the lemma library is `Udivmod128`):
* `d = 0`: `n` (`d_lo = 0` early exit; `umodti3_mod_zero`). `n < d`: `n`. `d ≤ n < 2d` with
  `n_hi - d_hi ≤ d_hi + 1`: `n - d`, at the entry.
* `d_hi = 0`, `d_lo < 2^32`: four 32-bit `%` steps (`mod_small_core`); `n_hi = 0`: one `%`.
* `d_hi ≠ 0`, 33-bit quotient: `q̂ = nt / (dt + 1)` (`q33_est`, `q̂ ≤ q ≤ q̂ + 4`), then
  `P = q̂·d` (cut `e + 223`: `P ≤ n < P + 5d`, `d ∣ P`; the quotient itself is not kept), the
  remainder `R = n - P` (`R128_sub`) and the correction loop at `e + 236` (`R ≡ n mod d`,
  `d ≤ R < 5d`; variant `14·(R / d) + 2`).
* `d_hi ≠ 0`, 64-bit quotient: as in `__udivti3` (two `divlu_norm` loops at `e + 438`/`e + 460`, the
  estimate `q0 ∈ {q, q + 1}`, `qu64_est`), then `P = q0·d` (cut `e + 528`) and one final
  correction (`umod_post_rem*`).
* `d_hi = 0`, `d_lo ≥ 2^32`: `r = n_hi % d_lo`, both normalized by `s = clz(d_lo)`, and
  `divlu_norm` keeping the remainders (`RemD`: `(n mod d)·2^s` is the remainder of the
  normalized digits by `v`); the last remainder shifted back (`du_mod_post`).

The 128-bit remainders stay folded as `R128 h l` so that `simp` keeps the word
subtractions intact. `e + 550`, the first slot after the function (the `goto` at `e + 549` falls
through into it in `simp`'s not-taken continuation), is a cut point with invariant `False`.

**CU bound** (253, tight): the variants are CU potentials that charge only the costs a path
can still meet (`### CU potentials` below), as in `__udivti3` (`Builtins/Udivti3/Annot.lean`
lists what rules out the longest syntactic path, here 287). The differences: the entry's
low-word test costs 3 CUs on `Lo` (`dm`); the final correction's costliest exit (`r_hi = d_hi`,
`r_lo ≥ d_lo`) costs 18 from `e + 534`, and with no borrow from `n_lo - p_lo` needs `¬ Lo`
(`e + 528`); the second digit loop costs 14 per correction (28 for two); the 33-bit
correction loop costs 7 per step, plus 7 once when the next-to-last step leaves `r_hi = d_hi`.

The worst path is the 64-bit quotient path with `clz(d_hi) = 33`, two corrections in each
digit loop and that final exit after a borrow, with `Lo`:
16 + 48 + 12 + 40 + 22 + 13 + 28 + 11 + 40 + 23 = 253. The 33-bit path's potentials stay
within the bound, the `d_hi = 0` paths' at most 162.

**No vacuity** (`Builtins/Umodti3Worst.lean`): the remainder plus one is refuted, and an input
that runs out of 252 CUs (`Builtins/Umodti3/Worst.lean`, run in the kernel) refutes the bound
minus one (`umodti3_not_cu_252`).
-/

open Sbpf Builtins.Udivmod128
set_option linter.unusedSimpArgs false

namespace Builtins.Umodti3

/-- The spec of `__umodti3`: `n = r2:r1`, `d = r4:r3`, remainder `r2:r0 = n % d` as
`BitVec 128` (so `n` for `d = 0`); the stack scratch only; at most 253 CUs
(tight, `umodti3_not_cu_252`). -/
def spec : Spec where
  pre := DivPre
  post s s' := s'.regs 2 ++ s'.regs 0 = (s.regs 2 ++ s.regs 1) % (s.regs 4 ++ s.regs 3)
  writes _ _ := False
  cuBound _ := 253

/-- The `d_hi ≠ 0` paths. -/
def CtxQ (s0 : State) : Prop := s0.regs 4 ≠ 0 ∧ s0.regs 4 ≤ s0.regs 2 ∧ Dv s0 ≤ Nv s0
/-- The `d_hi = 0`, `d_lo ≥ 2^32` path. -/
def CtxD (s0 : State) : Prop := s0.regs 4 = 0 ∧ 2 ^ 32 ≤ (s0.regs 3).toNat

/-- The 33-bit path's condition, in the form its estimate needs. -/
def Q33C (nh dh : BitVec 64) : Prop := ∀ k, 2 ^ 63 ≤ nh.toNat * 2 ^ k → 2 ^ 31 ≤ dh.toNat * 2 ^ k

/-! ### CU potentials

The variant at a cut point bounds the CUs still needed from there; they add up to 253,
which `Builtins/Umodti3Worst.lean` shows tight. Each charges only the costs a path can
still meet, by the classes of the entry state (`Lo`, `Close`, `Hi`,
`Builtins/Udivmod128.lean`) and, in the loops, by the corrections left. The atoms below are
irreducible, so that `dsolve` leaves them alone; the obligations that need their value
rewrite with the `_eq` lemmas.
-/

/-- `3` unless `n_lo < d_lo`: the entry's `jge r1, r3` falls through on `Lo` (3 CUs more),
and only `¬ Lo` pays for the final correction's costliest exit (`e + 528`). -/
@[irreducible] def dm (s0 : State) : Nat := if Lo s0 then 0 else 3

/-- `7·min(4, n / d)`: the 33-bit path's subtractions (at most 4, and at most the
quotient), 7 CUs each. -/
@[irreducible] def W (s0 : State) : Nat := 7 * min 4 (Nv s0 / Dv s0)

/-- At `e + 37`: at most 26 CUs spent on `Close` operands, 13 or 16 otherwise. -/
@[irreducible] def B37 (s0 : State) : Nat := if Close s0 then 227 else dm s0 + 237

/-- At `e + 67` (plus `V67`'s top-bit term): the 64-bit quotient path needs `Hi`
and `¬ Close`. -/
@[irreducible] def B67 (s0 : State) : Nat :=
  if Hi s0 ∧ ¬ Close s0 then dm s0 + 212 else if Hi s0 then W s0 + 172 else W s0 + 165

/-- At `e + 93`. -/
@[irreducible] def B93 (s0 : State) : Nat :=
  if Hi s0 ∧ ¬ Close s0 then dm s0 + 189 else if Hi s0 then W s0 + 148 else W s0 + 141

theorem dm_le (s0 : State) : dm s0 ≤ 3 := by unfold dm; split <;> omega
theorem dm_lo {s0 : State} (h : Lo s0) : dm s0 = 0 := by unfold dm; simp [h]
theorem dm_nlo {s0 : State} (h : ¬ Lo s0) : dm s0 = 3 := by unfold dm; simp [h]
theorem W_eq (s0 : State) : W s0 = 7 * min 4 (Nv s0 / Dv s0) := by unfold W; rfl
theorem W_le (s0 : State) : W s0 ≤ 28 := by unfold W; omega
theorem B37_eq (s0 : State) : B37 s0 = if Close s0 then 227 else dm s0 + 237 := by unfold B37; rfl
theorem B67_eq (s0 : State) : B67 s0 =
    if Hi s0 ∧ ¬ Close s0 then dm s0 + 212 else if Hi s0 then W s0 + 172 else W s0 + 165 := by
  unfold B67; rfl
theorem B93_eq (s0 : State) : B93 s0 =
    if Hi s0 ∧ ¬ Close s0 then dm s0 + 189 else if Hi s0 then W s0 + 148 else W s0 + 141 := by
  unfold B93; rfl

theorem B37_close {s0 : State} (h : Close s0) : B37 s0 = 227 := by rw [B37_eq]; simp [h]
theorem B37_nclose {s0 : State} (h : ¬ Close s0) : B37 s0 = dm s0 + 237 := by rw [B37_eq]; simp [h]

/-- `e + 37 → e + 67`: what `B37` leaves for `B67`. The first case is the 64-bit quotient
path's (whose `clz` skips its first level). -/
theorem b37_b67 (s0 : State) :
    (Hi s0 ∧ ¬ Close s0 ∧ B67 s0 + 25 = B37 s0) ∨ (Hi s0 ∧ B67 s0 + 26 ≤ B37 s0) ∨
      B67 s0 + 28 ≤ B37 s0 := by
  rw [B37_eq, B67_eq]
  have hW := W_le s0
  have hd := dm_le s0
  by_cases hh : Hi s0 <;> by_cases hc : Close s0 <;> simp [hh, hc] <;> omega

/-- `e + 67 → e + 93`. -/
theorem b67_b93 (s0 : State) : B93 s0 + 23 ≤ B67 s0 := by
  rw [B67_eq, B93_eq]; split <;> (try split) <;> omega

theorem B93_lo (s0 : State) : W s0 + 141 ≤ B93 s0 := by
  rw [B93_eq]; have := W_le s0; split <;> (try split) <;> omega

theorem B93_hi {s0 : State} (h : Hi s0) : W s0 + 148 ≤ B93 s0 := by
  rw [B93_eq]; have := W_le s0; have := dm_le s0; by_cases hc : Close s0 <;> simp [h, hc] <;> omega

theorem B93_q64 {s0 : State} (h : Hi s0) (hc : ¬ Close s0) : B93 s0 = dm s0 + 189 := by
  rw [B93_eq]; simp [h, hc]

/-- At `e + 67`: `B67` plus 1 when `r7` (the shifted `d_hi`) has its top bit set. With
`Hi`, the clear top bit is what keeps the last three `clz` levels from all failing. -/
def V67 (s0 s : State) : Nat := cuv ((s.regs 7).toNat / 2 ^ 63 + B67 s0)

/-- At `e + 183`: `c = n / d - q̂ ≤ 4` subtractions ahead. At `e + 223`: the same `c`,
read off `P = q̂·d`. -/
def V183 (s0 s : State) : Nat := cuv (7 * min 4 (Nv s0 / Dv s0 - (s.regs 0).toNat) + 63)
def V223 (s0 s : State) : Nat := cuv (7 * min 4 ((Nv s0 - R128 (s.regs 6) (s.regs 7)) / Dv s0) + 23)

/-! ### 33-bit path -/

def I37 (s0 s : State) : Prop :=
  s.regs 1 = s0.regs 1 ∧ s.regs 9 = s0.regs 2 ∧ s.regs 6 = s0.regs 2 ∧ s.regs 4 = s0.regs 4 ∧
  s.regs 3 = s0.regs 3 ∧ CtxQ s0

def I67 (s0 s : State) : Prop :=
  s.regs 1 = s0.regs 1 ∧ s.regs 9 = s0.regs 2 ∧ s.regs 6 = s0.regs 2 ∧ s.regs 4 = s0.regs 4 ∧
  readLE s.mem (s0.regs 10 + 18446744073709551608#64) 8 = s0.regs 3 ∧
  CtxQ s0 ∧ ClzMid (s0.regs 4) (s.regs 0) (s.regs 7)

def I93 (s0 s : State) : Prop :=
  s.regs 1 = s0.regs 1 ∧ s.regs 9 = s0.regs 2 ∧ s.regs 6 = s0.regs 2 ∧ s.regs 4 = s0.regs 4 ∧
  s.regs 8 = s0.regs 3 ∧ readLE s.mem (s0.regs 10 + 18446744073709551608#64) 8 = s0.regs 3 ∧
  CtxQ s0 ∧ Norm (s0.regs 4) (s.regs 5).toNat

def I105 (s0 s : State) : Prop :=
  s.regs 1 = s0.regs 1 ∧ s.regs 9 = s0.regs 2 ∧ s.regs 6 = s0.regs 2 ∧ s.regs 4 = s0.regs 4 ∧
  readLE s.mem (s0.regs 10 + 18446744073709551608#64) 8 = s0.regs 3 ∧
  CtxQ s0 ∧ Q33C (s0.regs 2) (s0.regs 4)

def I134 (s0 s : State) : Prop := I105 s0 s ∧ ClzMid (s0.regs 2) (s.regs 0) (s.regs 5)

def I158 (s0 s : State) : Prop := I105 s0 s ∧ Norm (s0.regs 2) (s.regs 5).toNat

/-- After the shifts: `r6 = nt`, `r7 = dt`, the top 64 bits of the operands shifted by
`k = r0`. -/
def I178 (s0 s : State) : Prop :=
  s.regs 1 = s0.regs 1 ∧ s.regs 9 = s0.regs 2 ∧ s.regs 4 = s0.regs 4 ∧ s.regs 8 = s0.regs 3 ∧
  readLE s.mem (s0.regs 10 + 18446744073709551608#64) 8 = s0.regs 3 ∧
  CtxQ s0 ∧ (s.regs 0).toNat < 64 ∧
  (s.regs 6).toNat = Nv s0 / 2 ^ (64 - (s.regs 0).toNat) ∧
  (s.regs 7).toNat = Dv s0 / 2 ^ (64 - (s.regs 0).toNat) ∧ 2 ^ 31 ≤ (s.regs 7).toNat

def I183 (s0 s : State) : Prop :=
  s.regs 1 = s0.regs 1 ∧ s.regs 9 = s0.regs 2 ∧ s.regs 4 = s0.regs 4 ∧ s.regs 8 = s0.regs 3 ∧
  readLE s.mem (s0.regs 10 + 18446744073709551608#64) 8 = s0.regs 3 ∧
  CtxQ s0 ∧ (s.regs 0).toNat * Dv s0 ≤ Nv s0 ∧ Nv s0 / Dv s0 ≤ (s.regs 0).toNat + 4

/-- After the multiply: `P = r6:r7 = q·d` (a multiple of `d`, at most `n`, and `n - P`
below `5·d`), `r9 = n_hi - r6`. -/
def I223 (s0 s : State) : Prop :=
  s.regs 1 = s0.regs 1 ∧ s.regs 9 = s0.regs 2 - s.regs 6 ∧ s.regs 4 = s0.regs 4 ∧
  readLE s.mem (s0.regs 10 + 18446744073709551608#64) 8 = s0.regs 3 ∧ CtxQ s0 ∧
  R128 (s.regs 6) (s.regs 7) ≤ Nv s0 ∧ Nv s0 < R128 (s.regs 6) (s.regs 7) + 5 * Dv s0 ∧
  R128 (s.regs 6) (s.regs 7) % Dv s0 = 0

/-- The correction loop of the 33-bit path: `R = r9:r1` is congruent to `n` modulo `d`,
at least `d` and below `5·d`. -/
def I236 (s0 s : State) : Prop :=
  s.regs 4 = s0.regs 4 ∧ s.regs 2 = s0.regs 3 ∧ CtxQ s0 ∧
  R128 (s.regs 9) (s.regs 1) % Dv s0 = Nv s0 % Dv s0 ∧
  Dv s0 ≤ R128 (s.regs 9) (s.regs 1) ∧ R128 (s.regs 9) (s.regs 1) < 5 * Dv s0

/-- `c = R / d` subtractions left (at least 1 here): 7 CUs each, but the last two cost 30
when the next-to-last leaves `r_hi = d_hi` (then `c = 2`, `div_le_of_hi`), and the last
alone 16. -/
def V236 (s0 s : State) : Nat :=
  cuv (RCost 9 7 7 (R128 (s.regs 9) (s.regs 1) / Dv s0))

/-! ### 64-bit divisor, `d ≥ 2^32` -/

def I270 (s0 s : State) : Prop :=
  s.regs 1 = s0.regs 1 ∧ s.regs 9 = s0.regs 2 ∧ s.regs 3 = s0.regs 3 ∧ CtxD s0

def I289 (s0 s : State) : Prop :=
  s.regs 1 = s0.regs 1 ∧ s.regs 9 = s0.regs 2 ∧ s.regs 3 = s0.regs 3 ∧ CtxD s0 ∧
  ClzMid (s0.regs 3) (s.regs 4) (s.regs 6)

def I314 (s0 s : State) : Prop :=
  s.regs 1 = s0.regs 1 ∧ s.regs 3 = s0.regs 3 ∧
  (s.regs 9).toNat = (s0.regs 2).toNat % (s0.regs 3).toNat ∧
  CtxD s0 ∧ Norm (s0.regs 3) (s.regs 2).toNat

/-- After normalizing by `s = M16`: `r3 = v = d_lo << s` (top bit set) and
`r9:r1 = (r_hi:n_lo) << s` (`r9 < v`), so `n mod d · 2^s = (r9:r1) mod v`. -/
def I329 (s0 s : State) : Prop :=
  CtxD s0 ∧ (readLE s.mem (s0.regs 10 + 18446744073709551600#64) 8).toNat < 64 ∧
  (s.regs 3).toNat = (s0.regs 3).toNat * 2 ^ (readLE s.mem (s0.regs 10 + 18446744073709551600#64) 8).toNat ∧
  2 ^ 63 ≤ (s.regs 3).toNat ∧ (s.regs 9).toNat < (s.regs 3).toNat ∧
  Nv s0 % Dv s0 * 2 ^ (readLE s.mem (s0.regs 10 + 18446744073709551600#64) 8).toNat =
    ((s.regs 9).toNat * 2 ^ 64 + (s.regs 1).toNat) % (s.regs 3).toNat

/-- `v = vn1·2^32 + vn0` normalized, the digits below `2^32`. -/
abbrev Dig (v vn1 vn0 : Nat) : Prop :=
  v = vn1 * 2 ^ 32 + vn0 ∧ 2 ^ 31 ≤ vn1 ∧ vn1 < 2 ^ 32 ∧ vn0 < 2 ^ 32

/-- A `divlu_norm` correction loop: the estimate `q` with `rhat = ut - q·vn1`, at least
the digit and at most 2 above it. -/
abbrev Loop (ut un v vn1 q rhat : Nat) : Prop :=
  ut < v ∧ un < 2 ^ 32 ∧ rhat + q * vn1 = ut ∧ rhat < 2 ^ 32 ∧
  (ut * 2 ^ 32 + un) / v ≤ q ∧ q ≤ (ut * 2 ^ 32 + un) / v + 2

/-- The remainder of `n` by `d`, shifted by `s = M16`, from `(un32:un1:un0) mod v`. -/
def RemD (s0 s : State) (ut un1 un0 : Nat) : Prop :=
  CtxD s0 ∧ (readLE s.mem (s0.regs 10 + 18446744073709551600#64) 8).toNat < 64 ∧
  (readLE s.mem (s0.regs 10 + 18446744073709551608#64) 8).toNat =
    (s0.regs 3).toNat * 2 ^ (readLE s.mem (s0.regs 10 + 18446744073709551600#64) 8).toNat ∧
  Nv s0 % Dv s0 * 2 ^ (readLE s.mem (s0.regs 10 + 18446744073709551600#64) 8).toNat =
    (ut * 2 ^ 64 + un1 * 2 ^ 32 + un0) % (readLE s.mem (s0.regs 10 + 18446744073709551608#64) 8).toNat

def I352 (s0 s : State) : Prop :=
  s.regs 7 = 4294967295#64 ∧
  Dig (readLE s.mem (s0.regs 10 + 18446744073709551608#64) 8).toNat (s.regs 5).toNat (s.regs 0).toNat ∧
  (s.regs 1).toNat < 2 ^ 32 ∧
  Loop (s.regs 9).toNat (s.regs 3).toNat (readLE s.mem (s0.regs 10 + 18446744073709551608#64) 8).toNat
    (s.regs 5).toNat (s.regs 6).toNat (s.regs 2).toNat ∧
  RemD s0 s (s.regs 9).toNat (s.regs 3).toNat (s.regs 1).toNat

def V352 (s0 s : State) : Nat :=
  10 * ((s.regs 6).toNat - ((s.regs 9).toNat * 2 ^ 32 + (s.regs 3).toNat) /
    (readLE s.mem (s0.regs 10 + 18446744073709551608#64) 8).toNat) + 59

/-- After the first loop: `r6 = q1`, the first digit, exactly. -/
def I359 (s0 s : State) : Prop :=
  Dig (readLE s.mem (s0.regs 10 + 18446744073709551608#64) 8).toNat (s.regs 5).toNat (s.regs 0).toNat ∧
  (s.regs 1).toNat < 2 ^ 32 ∧ (s.regs 3).toNat < 2 ^ 32 ∧
  (s.regs 9).toNat < (readLE s.mem (s0.regs 10 + 18446744073709551608#64) 8).toNat ∧
  (s.regs 6).toNat = ((s.regs 9).toNat * 2 ^ 32 + (s.regs 3).toNat) /
    (readLE s.mem (s0.regs 10 + 18446744073709551608#64) 8).toNat ∧
  RemD s0 s (s.regs 9).toNat (s.regs 3).toNat (s.regs 1).toNat

/-- The second loop: `r9 = un21` (kept), `r6 = q0` estimate, `r7 = rhat`. -/
def I374 (s0 s : State) : Prop :=
  s.regs 8 = 4294967295#64 ∧ s.regs 2 = 4294967296#64 ∧
  Dig (readLE s.mem (s0.regs 10 + 18446744073709551608#64) 8).toNat (s.regs 5).toNat (s.regs 0).toNat ∧
  Loop (s.regs 9).toNat (s.regs 1).toNat (readLE s.mem (s0.regs 10 + 18446744073709551608#64) 8).toNat
    (s.regs 5).toNat (s.regs 6).toNat (s.regs 7).toNat ∧
  RemD s0 s 0 (s.regs 9).toNat (s.regs 1).toNat

def V374 (s0 s : State) : Nat :=
  10 * ((s.regs 6).toNat - ((s.regs 9).toNat * 2 ^ 32 + (s.regs 1).toNat) /
    (readLE s.mem (s0.regs 10 + 18446744073709551608#64) 8).toNat) + 19

/-! ### 64-bit quotient path

Stack slots: `-0x8` d_lo, `-0x20` s, `-0x28` v1, `-0x30` u_hi, `-0x18` un0, `-0x10` vn0. -/

def I394 (s0 s : State) : Prop :=
  s.regs 1 = s0.regs 1 ∧ s.regs 9 = s0.regs 2 ∧ s.regs 4 = s0.regs 4 ∧ s.regs 8 = s0.regs 3 ∧
  readLE s.mem (s0.regs 10 + 18446744073709551608#64) 8 = s0.regs 3 ∧
  CtxQ s0 ∧ Norm (s0.regs 4) (s.regs 5).toNat ∧ 32 < (s.regs 5).toNat

/-- What the 64-bit path keeps: the operands, `d_lo` at `-0x8` and `s` at `-0x20`. -/
def KeepU (s0 s : State) : Prop :=
  s.regs 1 = s0.regs 1 ∧ s.regs 9 = s0.regs 2 ∧ s.regs 4 = s0.regs 4 ∧
  readLE s.mem (s0.regs 10 + 18446744073709551608#64) 8 = s0.regs 3 ∧
  CtxQ s0 ∧ Norm (s0.regs 4) (readLE s.mem (s0.regs 10 + 18446744073709551584#64) 8).toNat ∧
  32 < (readLE s.mem (s0.regs 10 + 18446744073709551584#64) 8).toNat

/-- After the shifts: `r0 = v1`, `n_hi >> 1 : r3` the halved dividend. -/
def I412 (s0 s : State) : Prop :=
  KeepU s0 s ∧
  (s.regs 0).toNat = Dv s0 / 2 ^ (64 - (readLE s.mem (s0.regs 10 + 18446744073709551584#64) 8).toNat) ∧
  2 ^ 63 ≤ (s.regs 0).toNat ∧
  (s0.regs 2).toNat / 2 * 2 ^ 64 + (s.regs 3).toNat = Nv s0 / 2

def V1ok (s0 s : State) : Prop :=
  (readLE s.mem (s0.regs 10 + 18446744073709551576#64) 8).toNat =
    Dv s0 / 2 ^ (64 - (readLE s.mem (s0.regs 10 + 18446744073709551584#64) 8).toNat)

def I438 (s0 s : State) : Prop :=
  KeepU s0 s ∧ V1ok s0 s ∧ s.regs 6 = 4294967295#64 ∧
  Dig (readLE s.mem (s0.regs 10 + 18446744073709551576#64) 8).toNat (s.regs 8).toNat
    (readLE s.mem (s0.regs 10 + 18446744073709551600#64) 8).toNat ∧
  (readLE s.mem (s0.regs 10 + 18446744073709551592#64) 8).toNat < 2 ^ 32 ∧
  Loop (readLE s.mem (s0.regs 10 + 18446744073709551568#64) 8).toNat (s.regs 2).toNat
    (readLE s.mem (s0.regs 10 + 18446744073709551576#64) 8).toNat
    (s.regs 8).toNat (s.regs 7).toNat (s.regs 5).toNat ∧
  (readLE s.mem (s0.regs 10 + 18446744073709551568#64) 8).toNat * 2 ^ 64 +
    (s.regs 2).toNat * 2 ^ 32 + (readLE s.mem (s0.regs 10 + 18446744073709551592#64) 8).toNat =
    Nv s0 / 2

def V438 (s0 s : State) : Nat :=
  cuv (LCost 8 3 8 ((s.regs 7).toNat -
    ((readLE s.mem (s0.regs 10 + 18446744073709551568#64) 8).toNat * 2 ^ 32 + (s.regs 2).toNat) /
      (readLE s.mem (s0.regs 10 + 18446744073709551576#64) 8).toNat) (s.regs 5).toNat + dm s0 + 115)

def I446 (s0 s : State) : Prop :=
  KeepU s0 s ∧ V1ok s0 s ∧
  Dig (readLE s.mem (s0.regs 10 + 18446744073709551576#64) 8).toNat (s.regs 8).toNat
    (readLE s.mem (s0.regs 10 + 18446744073709551600#64) 8).toNat ∧
  (readLE s.mem (s0.regs 10 + 18446744073709551592#64) 8).toNat < 2 ^ 32 ∧ (s.regs 2).toNat < 2 ^ 32 ∧
  (readLE s.mem (s0.regs 10 + 18446744073709551568#64) 8).toNat <
    (readLE s.mem (s0.regs 10 + 18446744073709551576#64) 8).toNat ∧
  (s.regs 7).toNat = ((readLE s.mem (s0.regs 10 + 18446744073709551568#64) 8).toNat * 2 ^ 32 +
    (s.regs 2).toNat) / (readLE s.mem (s0.regs 10 + 18446744073709551576#64) 8).toNat ∧
  (readLE s.mem (s0.regs 10 + 18446744073709551568#64) 8).toNat * 2 ^ 64 +
    (s.regs 2).toNat * 2 ^ 32 + (readLE s.mem (s0.regs 10 + 18446744073709551592#64) 8).toNat =
    Nv s0 / 2

def I460 (s0 s : State) : Prop :=
  KeepU s0 s ∧ V1ok s0 s ∧ s.regs 6 = 4294967295#64 ∧
  Dig (readLE s.mem (s0.regs 10 + 18446744073709551576#64) 8).toNat (s.regs 8).toNat
    (readLE s.mem (s0.regs 10 + 18446744073709551600#64) 8).toNat ∧
  (s.regs 7).toNat < 2 ^ 32 ∧
  Loop ((s.regs 2).toNat + (s.regs 0).toNat * (s.regs 8).toNat)
    (readLE s.mem (s0.regs 10 + 18446744073709551592#64) 8).toNat
    (readLE s.mem (s0.regs 10 + 18446744073709551576#64) 8).toNat
    (s.regs 8).toNat (s.regs 0).toNat (s.regs 2).toNat ∧
  (s.regs 7).toNat * 2 ^ 32 +
    (((s.regs 2).toNat + (s.regs 0).toNat * (s.regs 8).toNat) * 2 ^ 32 +
      (readLE s.mem (s0.regs 10 + 18446744073709551592#64) 8).toNat) /
      (readLE s.mem (s0.regs 10 + 18446744073709551576#64) 8).toNat =
    Nv s0 / 2 / (readLE s.mem (s0.regs 10 + 18446744073709551576#64) 8).toNat

def V460 (s0 s : State) : Nat :=
  cuv (LCost 10 4 10 ((s.regs 0).toNat -
    (((s.regs 2).toNat + (s.regs 0).toNat * (s.regs 8).toNat) * 2 ^ 32 +
      (readLE s.mem (s0.regs 10 + 18446744073709551592#64) 8).toNat) /
      (readLE s.mem (s0.regs 10 + 18446744073709551576#64) 8).toNat) (s.regs 2).toNat + dm s0 + 74)

def I476 (s0 s : State) : Prop :=
  KeepU s0 s ∧ V1ok s0 s ∧ (s.regs 7).toNat < 2 ^ 32 ∧ (s.regs 0).toNat < 2 ^ 32 ∧
  (s.regs 7).toNat * 2 ^ 32 + (s.regs 0).toNat =
    Nv s0 / 2 / (readLE s.mem (s0.regs 10 + 18446744073709551576#64) 8).toNat

def I488 (s0 s : State) : Prop :=
  s.regs 1 = s0.regs 1 ∧ s.regs 9 = s0.regs 2 ∧ s.regs 4 = s0.regs 4 ∧
  readLE s.mem (s0.regs 10 + 18446744073709551608#64) 8 = s0.regs 3 ∧ CtxQ s0 ∧
  (s.regs 0).toNat * Dv s0 ≤ Nv s0 ∧ Nv s0 < (s.regs 0).toNat * Dv s0 + 2 * Dv s0

def I528 (s0 s : State) : Prop :=
  s.regs 1 = s0.regs 1 ∧ s.regs 9 = s0.regs 2 - s.regs 7 ∧ s.regs 4 = s0.regs 4 ∧
  readLE s.mem (s0.regs 10 + 18446744073709551608#64) 8 = s0.regs 3 ∧ CtxQ s0 ∧
  R128 (s.regs 7) (s.regs 8) ≤ Nv s0 ∧ Nv s0 < R128 (s.regs 7) (s.regs 8) + 2 * Dv s0 ∧
  R128 (s.regs 7) (s.regs 8) % Dv s0 = 0

/-! ### The annotation

`e + 550` is the first slot after `__umodti3` (the `goto` at `e + 549` falls through into
it; `bcmp`'s entry today):
a cut point with invariant `False`, as in `__udivti3`. -/

def ann (e : Nat) : Annot Builtins.Generated.program where
  cuts := [e + 37, e + 67, e + 93, e + 105, e + 134, e + 158, e + 178, e + 183, e + 223, e + 236,
           e + 270, e + 289, e + 314, e + 329, e + 352, e + 359, e + 374,
           e + 394, e + 412, e + 438, e + 446, e + 460, e + 476, e + 488, e + 528, e + 550]
  inv := fun j =>
    if j = e + 37 then some I37 else if j = e + 67 then some I67
    else if j = e + 93 then some I93 else if j = e + 105 then some I105
    else if j = e + 134 then some I134 else if j = e + 158 then some I158
    else if j = e + 178 then some I178 else if j = e + 183 then some I183
    else if j = e + 223 then some I223 else if j = e + 236 then some I236
    else if j = e + 270 then some I270 else if j = e + 289 then some I289
    else if j = e + 314 then some I314 else if j = e + 329 then some I329
    else if j = e + 352 then some I352 else if j = e + 359 then some I359
    else if j = e + 374 then some I374
    else if j = e + 394 then some I394 else if j = e + 412 then some I412
    else if j = e + 438 then some I438 else if j = e + 446 then some I446
    else if j = e + 460 then some I460 else if j = e + 476 then some I476
    else if j = e + 488 then some I488 else if j = e + 528 then some I528
    else if j = e + 550 then some (fun _ _ => False)
    else none
  variant := fun j =>
    if j = e + 37 then some (fun s0 _ => cuv (B37 s0)) else if j = e + 67 then some V67
    else if j = e + 93 then some (fun s0 _ => cuv (B93 s0))
    else if j = e + 105 then some (fun s0 _ => cuv (W s0 + 136))
    else if j = e + 134 then some (fun s0 _ => cuv (W s0 + 110))
    else if j = e + 158 then some (fun s0 _ => cuv (W s0 + 88))
    else if j = e + 178 then some (fun s0 _ => cuv (W s0 + 68))
    else if j = e + 183 then some V183 else if j = e + 223 then some V223
    else if j = e + 236 then some V236
    else if j = e + 270 then some (fun _ _ => 153) else if j = e + 289 then some (fun _ _ => 136)
    else if j = e + 314 then some (fun _ _ => 113) else if j = e + 329 then some (fun _ _ => 98)
    else if j = e + 352 then some V352 else if j = e + 359 then some (fun _ _ => 52)
    else if j = e + 374 then some V374
    else if j = e + 394 then some (fun s0 _ => cuv (dm s0 + 177))
    else if j = e + 412 then some (fun s0 _ => cuv (dm s0 + 159))
    else if j = e + 438 then some V438 else if j = e + 446 then some (fun s0 _ => cuv (dm s0 + 115))
    else if j = e + 460 then some V460 else if j = e + 476 then some (fun s0 _ => cuv (dm s0 + 74))
    else if j = e + 488 then some (fun s0 _ => cuv (dm s0 + 63))
    else if j = e + 528 then some (fun s0 _ => cuv (dm s0 + 23))
    else if j = e + 550 then some (fun _ _ => 0)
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
    `(tactic| vcgen_exec [spec, ann, DivPre, CtxQ, CtxD, I37, I67, I93, I105, I134, I158, I178, I183, I223, I236, V67, V183, V223, V236, I270, I289, I314, I329, RemD, I352, V352, I359, I374, V374, I394, KeepU, I412, V1ok, I438, V438, I446, I460, V460, I476, I488, I528, $args,*])
  | `(tactic| div_exec_entry $[[$args,*]]?) => do
    let args := args.map (·.getElems) |>.getD #[]
    `(tactic| vcgen_exec_entry [spec, ann, DivPre, CtxQ, CtxD, I37, I67, I93, I105, I134, I158, I178, I183, I223, I236, V67, V183, V223, V236, I270, I289, I314, I329, RemD, I352, V352, I359, I374, V374, I394, KeepU, I412, V1ok, I438, V438, I446, I460, V460, I476, I488, I528, $args,*])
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

/-- The entry slot (`e` above), short for the obligations' statements. -/
scoped notation "e₀" => Option.getD (Builtins.Generated.entry "umodti3") 0

end Builtins.Umodti3
