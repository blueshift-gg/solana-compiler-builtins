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

**CU bound** (287): the variants are the longest remaining paths, loop variants
`c · (estimate - true value) + rest`, bounded by the estimate bounds (≤ 4, ≤ 2, ≤ 1). The
longest path is the 64-bit quotient path, 27 + 27 + 24 + 12 + 197 = 287 (`clz(d_hi)` in two
cuts, the 33-bit test, then 197 from `e + 394` with two corrections in each digit loop and one
final correction); the 33-bit path is ≤ 274, the `d_hi = 0` paths ≤ 162. The bound is
syntactic (the maximum iterations of each loop on one path).

**No vacuity** (`Builtins/Umodti3Worst.lean`): the remainder plus one is refuted, and the
worst input found (247 CUs) is proved to take exactly 247 CUs, so no bound below 247 holds.
The bound 287 is not tight (see there), so "287 minus one fails" is not claimed.
-/

open Sbpf Builtins.Udivmod128
set_option linter.unusedSimpArgs false

namespace Builtins.Umodti3

/-- The spec of `__umodti3`: `n = r2:r1`, `d = r4:r3`, remainder `r2:r0 = n % d` as
`BitVec 128` (so `n` for `d = 0`); the stack scratch only; at most 287 CUs. -/
def spec : Spec where
  pre := DivPre
  post s s' := s'.regs 2 ++ s'.regs 0 = (s.regs 2 ++ s.regs 1) % (s.regs 4 ++ s.regs 3)
  writes _ _ := False
  cuBound _ := 287

/-- The `d_hi ≠ 0` paths. -/
def CtxQ (s0 : State) : Prop := s0.regs 4 ≠ 0 ∧ s0.regs 4 ≤ s0.regs 2 ∧ Dv s0 ≤ Nv s0
/-- The `d_hi = 0`, `d_lo ≥ 2^32` path. -/
def CtxD (s0 : State) : Prop := s0.regs 4 = 0 ∧ 2 ^ 32 ≤ (s0.regs 3).toNat

/-- The 33-bit path's condition, in the form its estimate needs. -/
def Q33C (nh dh : BitVec 64) : Prop := ∀ k, 2 ^ 63 ≤ nh.toNat * 2 ^ k → 2 ^ 31 ≤ dh.toNat * 2 ^ k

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

def V236 (s0 s : State) : Nat := 14 * (R128 (s.regs 9) (s.regs 1) / Dv s0) + 2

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
  11 * ((s.regs 7).toNat -
    ((readLE s.mem (s0.regs 10 + 18446744073709551568#64) 8).toNat * 2 ^ 32 + (s.regs 2).toNat) /
      (readLE s.mem (s0.regs 10 + 18446744073709551576#64) 8).toNat) + 135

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
  14 * ((s.regs 0).toNat -
    (((s.regs 2).toNat + (s.regs 0).toNat * (s.regs 8).toNat) * 2 ^ 32 +
      (readLE s.mem (s0.regs 10 + 18446744073709551592#64) 8).toNat) /
      (readLE s.mem (s0.regs 10 + 18446744073709551576#64) 8).toNat) + 86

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
    if j = e + 37 then some (fun _ _ => 260) else if j = e + 67 then some (fun _ _ => 233)
    else if j = e + 93 then some (fun _ _ => 209) else if j = e + 105 then some (fun _ _ => 184)
    else if j = e + 134 then some (fun _ _ => 158) else if j = e + 158 then some (fun _ _ => 136)
    else if j = e + 178 then some (fun _ _ => 116) else if j = e + 183 then some (fun _ _ => 111)
    else if j = e + 223 then some (fun _ _ => 71) else if j = e + 236 then some V236
    else if j = e + 270 then some (fun _ _ => 153) else if j = e + 289 then some (fun _ _ => 136)
    else if j = e + 314 then some (fun _ _ => 113) else if j = e + 329 then some (fun _ _ => 98)
    else if j = e + 352 then some V352 else if j = e + 359 then some (fun _ _ => 52)
    else if j = e + 374 then some V374
    else if j = e + 394 then some (fun _ _ => 197) else if j = e + 412 then some (fun _ _ => 179)
    else if j = e + 438 then some V438 else if j = e + 446 then some (fun _ _ => 127)
    else if j = e + 460 then some V460 else if j = e + 476 then some (fun _ _ => 76)
    else if j = e + 488 then some (fun _ _ => 64) else if j = e + 528 then some (fun _ _ => 24)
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
    `(tactic| vcgen_exec [spec, ann, DivPre, CtxQ, CtxD, I37, I67, I93, I105, I134, I158, I178, I183, I223, I236, V236, I270, I289, I314, I329, RemD, I352, V352, I359, I374, V374, I394, KeepU, I412, V1ok, I438, V438, I446, I460, V460, I476, I488, I528, $args,*])
  | `(tactic| div_exec_entry $[[$args,*]]?) => do
    let args := args.map (·.getElems) |>.getD #[]
    `(tactic| vcgen_exec_entry [spec, ann, DivPre, CtxQ, CtxD, I37, I67, I93, I105, I134, I158, I178, I183, I223, I236, V236, I270, I289, I314, I329, RemD, I352, V352, I359, I374, V374, I394, KeepU, I412, V1ok, I438, V438, I446, I460, V460, I476, I488, I528, $args,*])
  | `(tactic| div_cut $[[$args,*]]?) =>
    `(tactic| (
  div_exec $[[$args,*]]?
  all_goals vsplit
  all_goals vcgen_destruct
  all_goals vcgen_canon
  all_goals try dsolve
  all_goals regs_subst
  all_goals try dsolve))
  | `(tactic| div_cut_entry $[[$args,*]]?) =>
    `(tactic| (
  div_exec_entry $[[$args,*]]?
  all_goals vsplit
  all_goals vcgen_destruct
  all_goals vcgen_canon
  all_goals try dsolve
  all_goals regs_subst
  all_goals try dsolve))

/-- The entry slot (`e` above), short for the obligations' statements. -/
scoped notation "e₀" => Option.getD (Builtins.Generated.entry "umodti3") 0

end Builtins.Umodti3
