import Sbpf.VcgenTac
import Builtins.VcSplit
import Builtins.Generated.Program
import Builtins.Generated.Entries
import Builtins.Float.Entry
import Builtins.Lemmas.Mul64
import Builtins.Lemmas.Div64

/-!
# Shared definitions for the u128 division proofs

`__udivti3` and `__umodti3` are each one function in the bytecode: LLVM inlined
`udivmod128` and its helpers (`clz64`, `divlu_norm`, `mul64`) into both, so there is
no callee to summarize. This module holds what the two proofs share:

* the precondition `DivPre` and the 128-bit operands `Nv`, `Dv` of an entry state;
* the clz invariants `ClzMid` (after three of the six binary-search levels) and
  `Norm` (the shift that normalizes a word);
* the solver tactics for the obligations of `vcgen_obligations`.

## Solving the obligations

The inlined `clz64` is a chain of `if`s, each compiled to two diamonds on the same
condition, so symbolic execution enumerates `4^k` paths through `k` levels, of
which only `2^k` are feasible. `vsplit` splits the obligation like `vcgen_split`,
but closes a path as soon as its newest path condition contradicts an earlier one
(`bv_contra`), before its conclusion splits into one goal per invariant clause.
`dsolve` then tries cheap closers first (`assumption`, `contradiction`, `decide`)
and `omega` after the `BitVec` facts are read as `Nat` facts.

The variants are wrapped in `cuv` (the identity, behind an `opaque`), so that symbolic
execution leaves their inequalities folded: `dsolve` skips them (`not_cu`: its `decide`
would have the kernel evaluate the divisions inside) and each obligation closes them
first with its own script (`cu_only`), from a few facts and `omega` on a cleared context
(`clear_all`), or with the `LCost`/`RCost` lemmas of the correction loops.
-/

namespace Builtins.Udivmod128

open Sbpf Builtins.Mul64

/-! ## Operands and precondition -/

/-- The dividend `r2:r1` of the entry state, as a natural number. -/
def Nv (s0 : State) : Nat := (s0.regs 2).toNat * 2 ^ 64 + (s0.regs 1).toNat

/-- The divisor `r4:r3` of the entry state, as a natural number. -/
def Dv (s0 : State) : Nat := (s0.regs 4).toNat * 2 ^ 64 + (s0.regs 3).toNat

theorem pair_lt (a b : BitVec 64) : a.toNat * 2 ^ 64 + b.toNat < 2 ^ 128 := by
  have h1 : a.toNat * 2 ^ 64 + b.toNat < (a.toNat + 1) * 2 ^ 64 := by
    rw [Nat.succ_mul]; exact Nat.add_lt_add_left b.isLt _
  have h2 : (a.toNat + 1) * 2 ^ 64 ≤ 2 ^ 64 * 2 ^ 64 := Nat.mul_le_mul_right _ a.isLt
  exact Nat.lt_of_lt_of_le h1 h2

theorem Nv_lt (s0 : State) : Nv s0 < 2 ^ 128 := pair_lt _ _

theorem Dv_lt (s0 : State) : Dv s0 < 2 ^ 128 := pair_lt _ _

/-- What the stack stores of the division bytecode need (down to `r10 - 0x38`): the
v3 region table and `r10` inside the stack region, at least one frame above its
start. Every call entry meets it (`CallEntry`: `r10 = mmStackStart + 4096·(d + 1)`
with `1 ≤ d + 1 ≤ 64`). -/
def DivPre (s : State) : Prop :=
  (∃ n, s.regions = v3Regions n) ∧ 0x200001000 ≤ (s.regs 10).toNat ∧
    (s.regs 10).toNat ≤ 0x200040000

/-- `DivPre` excludes no caller: every call entry meets it. -/
theorem callEntry_divPre {p : Program} {s : State} (h : CallEntry p s) : DivPre s := by
  obtain ⟨hne, hlt, hr10, n, -, hreg⟩ := h
  have h1 : 0 < s.frames.length := List.length_pos_iff.mpr hne
  have hm : mmStackStart.toNat = 0x200000000 := rfl
  simp only [maxCallDepth] at hlt
  have h10 : (s.regs 10).toNat = 0x200000000 + 4096 * (s.frames.length + 1) := by
    rw [hr10, BitVec.toNat_add, hm, BitVec.toNat_ofNat, stackFrameSize]
    omega
  exact ⟨⟨n, hreg⟩, by omega, by omega⟩

/-! ## clz -/

/-- `c` normalizes `x`: `x · 2^c` has its top bit set (so `c = clz64 x`). -/
def Norm (x : BitVec 64) (c : Nat) : Prop :=
  c < 64 ∧ 2 ^ 63 ≤ x.toNat * 2 ^ c ∧ x.toNat * 2 ^ c < 2 ^ 64

/-- After the `32`, `16` and `8` levels of `clz64 x`: the count `c` is a multiple of 8
and `v = x << c` has one of its top 8 bits set. -/
def ClzMid (x c v : BitVec 64) : Prop :=
  c.toNat % 8 = 0 ∧ c.toNat < 64 ∧ v.toNat = x.toNat * 2 ^ c.toNat ∧ 2 ^ 56 ≤ v.toNat



/-! ## Words, shifts and products -/

theorem ushr_eq_zero_lt {x : BitVec 64} {e : Nat} (h : x >>> e = 0#64) : x.toNat < 2 ^ e := by
  have := congrArg BitVec.toNat h
  rw [BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow] at this
  simp at this
  exact this

theorem q33c_le32 {dh nh : BitVec 64} {c k : Nat} (hN : Norm dh c) (hc : c < 33)
    (_hk : 2 ^ 63 ≤ nh.toNat * 2 ^ k) : 2 ^ 31 ≤ dh.toNat * 2 ^ k := by
  obtain ⟨-, h1, -⟩ := hN
  have : dh.toNat * 2 ^ c ≤ dh.toNat * 2 ^ 32 :=
    Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by decide) (by omega))
  have : dh.toNat ≤ dh.toNat * 2 ^ k := Nat.le_mul_of_pos_right _ (Nat.two_pow_pos k)
  omega

theorem q33c_shr {dh nh : BitVec 64} {c k e : Nat} (hN : Norm dh c) (hc : 32 < c)
    (hz : nh >>> e = 0#64) (he : e = 96 - c) (hk : 2 ^ 63 ≤ nh.toNat * 2 ^ k) :
    2 ^ 31 ≤ dh.toNat * 2 ^ k := by
  obtain ⟨hc64, h1, -⟩ := hN
  have hlt := ushr_eq_zero_lt hz
  -- `2^63 ≤ nh·2^k < 2^(e + k)`, so `c - 32 ≤ k`.
  have h2 : nh.toNat * 2 ^ k < 2 ^ (e + k) := by
    rw [Nat.pow_add]; exact Nat.mul_lt_mul_of_pos_right hlt (Nat.two_pow_pos k)
  have h3 : 63 < e + k := (Nat.pow_lt_pow_iff_right (a := 2) (by decide)).mp (by omega)
  have h4 : dh.toNat * 2 ^ (c - 32) ≤ dh.toNat * 2 ^ k :=
    Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by decide) (by omega))
  have h5 : dh.toNat * 2 ^ c = dh.toNat * 2 ^ (c - 32) * 2 ^ 32 := by
    rw [Nat.mul_assoc, ← Nat.pow_add]; congr 2; omega
  omega

/-- The top 64 bits of `(hi:lo) << k`, `0 < k < 64`, without overflow of `hi`. -/
theorem top64 {hi lo : BitVec 64} {k e1 e2 : Nat} (hk0 : 0 < k) (hk : k < 64)
    (he1 : e1 = k) (he2 : e2 = 64 - k) (hhi : hi.toNat * 2 ^ k < 2 ^ 64) :
    ((hi <<< e1) ||| (lo >>> e2)).toNat = (hi.toNat * 2 ^ 64 + lo.toNat) / 2 ^ (64 - k) := by
  rw [he1, he2]
  have hP : 2 ^ 64 = 2 ^ k * 2 ^ (64 - k) := by rw [← Nat.pow_add]; congr 1; omega
  have hlo : lo.toNat / 2 ^ (64 - k) < 2 ^ k := by
    rw [Nat.div_lt_iff_lt_mul (Nat.two_pow_pos _), ← hP]; exact lo.isLt
  rw [BitVec.toNat_or, BitVec.toNat_shiftLeft, BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow,
    Nat.shiftLeft_eq, Nat.mod_eq_of_lt hhi, ← Nat.shiftLeft_eq,
    ← Nat.shiftLeft_add_eq_or_of_lt hlo, Nat.shiftLeft_eq, hP, ← Nat.mul_assoc,
    Nat.add_comm (hi.toNat * 2 ^ k * 2 ^ (64 - k)), Nat.add_mul_div_right _ _ (Nat.two_pow_pos _),
    Nat.add_comm]

/-- `nat_top64`: the same window in the `Nat` form `vcgen_exec` leaves (`toNat` pushed
through `|||` and the shifts; the amounts `A`, `B` are the bytecode's expressions). -/
theorem nat_top64 {hi lo k A B : Nat} (hA : A = 64 - k) (hB : B = k) (hk0 : 0 < k) (hk : k < 64)
    (hhi : hi * 2 ^ k < 2 ^ 64) (hlo : lo < 2 ^ 64) :
    (lo >>> A ||| hi <<< B % 18446744073709551616) = (hi * 2 ^ 64 + lo) / 2 ^ (64 - k) := by
  have hhi' : hi < 2 ^ 64 := Nat.lt_of_le_of_lt (Nat.le_mul_of_pos_right _ (Nat.two_pow_pos k)) hhi
  have h := top64 (hi := BitVec.ofNat 64 hi) (lo := BitVec.ofNat 64 lo) (e1 := k) (e2 := 64 - k)
    hk0 hk rfl rfl (by rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hhi']; exact hhi)
  rw [BitVec.toNat_or, BitVec.toNat_shiftLeft, BitVec.toNat_ushiftRight, BitVec.toNat_ofNat,
    BitVec.toNat_ofNat, Nat.mod_eq_of_lt hhi', Nat.mod_eq_of_lt hlo] at h
  rw [hA, hB, Nat.or_comm]
  exact h

theorem lo32_nat (x : Nat) : x * 2 ^ 32 % 18446744073709551616 / 2 ^ 32 = x % 2 ^ 32 := by
  omega

theorem or_lo32 (X Y : Nat) (hY : Y < 2 ^ 32) :
    X * 2 ^ 32 % 18446744073709551616 ||| Y = X % 2 ^ 32 * 2 ^ 32 + Y := by
  have : X * 2 ^ 32 % 18446744073709551616 = X % 2 ^ 32 * 2 ^ 32 := by omega
  rw [this, ← Nat.shiftLeft_eq, Nat.shiftLeft_add_eq_or_of_lt hY]

theorem mul64_nat (q b h : Nat) (hq : q < 2 ^ 64) (hb : b < 2 ^ 64)
    (hlt : q * (h * 2 ^ 64 + b) < 2 ^ 128) :
    ((((q <<< 32 % 18446744073709551616) >>> 32 * b >>> 32 % 18446744073709551616) >>> 32 + q >>> 32 * b >>> 32 % 18446744073709551616 + (q >>> 32 * (b <<< 32 % 18446744073709551616) >>> 32 % 18446744073709551616) >>> 32) % 18446744073709551616 + ((((q <<< 32 % 18446744073709551616) >>> 32 * (b <<< 32 % 18446744073709551616) >>> 32 % 18446744073709551616) >>> 32 + (((q <<< 32 % 18446744073709551616) >>> 32 * b >>> 32 % 18446744073709551616) <<< 32 % 18446744073709551616) >>> 32 + ((q >>> 32 * (b <<< 32 % 18446744073709551616) >>> 32 % 18446744073709551616) <<< 32 % 18446744073709551616) >>> 32) % 18446744073709551616) >>> 32 + q * h) % 18446744073709551616 * 18446744073709551616 + (((((q <<< 32 % 18446744073709551616) >>> 32 * (b <<< 32 % 18446744073709551616) >>> 32 % 18446744073709551616) >>> 32 + (((q <<< 32 % 18446744073709551616) >>> 32 * b >>> 32 % 18446744073709551616) <<< 32 % 18446744073709551616) >>> 32 + ((q >>> 32 * (b <<< 32 % 18446744073709551616) >>> 32 % 18446744073709551616) <<< 32 % 18446744073709551616) >>> 32) % 18446744073709551616) <<< 32 % 18446744073709551616 ||| (((q <<< 32 % 18446744073709551616) >>> 32 * (b <<< 32 % 18446744073709551616) >>> 32 % 18446744073709551616) <<< 32 % 18446744073709551616) >>> 32) = q * (h * 2 ^ 64 + b) := by
  simp only [Nat.shiftLeft_eq, Nat.shiftRight_eq_div_pow, lo32_nat]
  rw [or_lo32 _ _ (by omega)]
  have hq0 : q % 2 ^ 32 < 2 ^ 32 := Nat.mod_lt _ (by decide)
  have hb0 : b % 2 ^ 32 < 2 ^ 32 := Nat.mod_lt _ (by decide)
  have hq1 : q / 2 ^ 32 < 2 ^ 32 := by omega
  have hb1 : b / 2 ^ 32 < 2 ^ 32 := by omega
  have b00 := limb_mul_le hq0 hb0
  have b01 := limb_mul_le hq0 hb1
  have b10 := limb_mul_le hq1 hb0
  have b11 := limb_mul_le hq1 hb1
  have hm := mul_limbs q b 32
  have hd : q * (h * 2 ^ 64 + b) = q * h * 2 ^ 64 + q * b := by
    rw [Nat.mul_add, ← Nat.mul_assoc]
  rw [hd] at hlt ⊢
  generalize q % 2 ^ 32 * (b % 2 ^ 32) = p00 at *
  generalize q % 2 ^ 32 * (b / 2 ^ 32) = p01 at *
  generalize q / 2 ^ 32 * (b % 2 ^ 32) = p10 at *
  generalize q / 2 ^ 32 * (b / 2 ^ 32) = p11 at *
  generalize q * h = qh at *
  generalize q * b = qb at *
  omega



/-- `mul64_nat` with the divisor of the entry state (`q · D`, `b = d_lo`, `h = d_hi`). -/
theorem mul64_dv (s0 : State) (q : Nat) (hq : q < 2 ^ 64) (hlt : q * Dv s0 ≤ Nv s0) :
    ((((q <<< 32 % 18446744073709551616) >>> 32 * (s0.regs 3).toNat >>> 32 % 18446744073709551616) >>> 32 + q >>> 32 * (s0.regs 3).toNat >>> 32 % 18446744073709551616 + (q >>> 32 * ((s0.regs 3).toNat <<< 32 % 18446744073709551616) >>> 32 % 18446744073709551616) >>> 32) % 18446744073709551616 + ((((q <<< 32 % 18446744073709551616) >>> 32 * ((s0.regs 3).toNat <<< 32 % 18446744073709551616) >>> 32 % 18446744073709551616) >>> 32 + (((q <<< 32 % 18446744073709551616) >>> 32 * (s0.regs 3).toNat >>> 32 % 18446744073709551616) <<< 32 % 18446744073709551616) >>> 32 + ((q >>> 32 * ((s0.regs 3).toNat <<< 32 % 18446744073709551616) >>> 32 % 18446744073709551616) <<< 32 % 18446744073709551616) >>> 32) % 18446744073709551616) >>> 32 + q * (s0.regs 4).toNat) % 18446744073709551616 * 18446744073709551616 + (((((q <<< 32 % 18446744073709551616) >>> 32 * ((s0.regs 3).toNat <<< 32 % 18446744073709551616) >>> 32 % 18446744073709551616) >>> 32 + (((q <<< 32 % 18446744073709551616) >>> 32 * (s0.regs 3).toNat >>> 32 % 18446744073709551616) <<< 32 % 18446744073709551616) >>> 32 + ((q >>> 32 * ((s0.regs 3).toNat <<< 32 % 18446744073709551616) >>> 32 % 18446744073709551616) <<< 32 % 18446744073709551616) >>> 32) % 18446744073709551616) <<< 32 % 18446744073709551616 ||| (((q <<< 32 % 18446744073709551616) >>> 32 * ((s0.regs 3).toNat <<< 32 % 18446744073709551616) >>> 32 % 18446744073709551616) <<< 32 % 18446744073709551616) >>> 32) =
      q * Dv s0 :=
  mul64_nat q _ _ hq (BitVec.isLt _) (Nat.lt_of_le_of_lt hlt (Nv_lt s0))



/-- `-(-x)` in the `Nat` form `vcgen_exec` leaves. -/
theorem nneg (x : Nat) (h : x < 18446744073709551616) :
    (18446744073709551616 - (18446744073709551616 - x) % 18446744073709551616) %
      18446744073709551616 = x := by
  omega

theorem Nv_eq (s0 : State) : Nv s0 = (s0.regs 2).toNat * 18446744073709551616 + (s0.regs 1).toNat := rfl
theorem Dv_eq (s0 : State) : Dv s0 = (s0.regs 4).toNat * 18446744073709551616 + (s0.regs 3).toNat := rfl


/-- `-(r - 1)` in `Nat` form is `-r + 1` (no wrap). -/
theorem qstep (r : Nat) (hr : r < 18446744073709551616)
    (h : (18446744073709551616 - r) % 18446744073709551616 + 1 < 18446744073709551616) :
    (18446744073709551616 - (r + 18446744073709551615) % 18446744073709551616) %
      18446744073709551616 = (18446744073709551616 - r) % 18446744073709551616 + 1 := by
  rcases Nat.eq_zero_or_pos r with h0 | hpos
  · subst h0; decide
  · have e1 : (r + 18446744073709551615) % 18446744073709551616 = r - 1 := by
      rw [show r + 18446744073709551615 = (r - 1) + 18446744073709551616 by omega,
        Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
    have e2 : (18446744073709551616 - r) % 18446744073709551616 = 18446744073709551616 - r :=
      Nat.mod_eq_of_lt (by omega)
    rw [e2] at h ⊢
    rw [e1, Nat.mod_eq_of_lt (by omega)]
    omega

theorem Dv_ge64 {s0 : State} (h : ¬ s0.regs 4 = 0#64) : 18446744073709551616 ≤ Dv s0 := by
  have : (s0.regs 4).toNat ≠ 0 := fun h' => h (BitVec.eq_of_toNat_eq (by simpa using h'))
  unfold Dv; have : 2 ^ 64 ≤ (s0.regs 4).toNat * 2 ^ 64 := Nat.le_mul_of_pos_left _ (by omega)
  exact Nat.le_trans this (Nat.le_add_right _ _)

/-- In a correction loop with `N = Q·D + R`, `D ≤ R` and `D ≥ 2^64`, one more step
does not overflow the 64-bit quotient. -/
theorem qbound {N D Q R : Nat} (hD : 18446744073709551616 ≤ D) (hN : N < 2 ^ 128)
    (h : N = Q * D + R) (hR : D ≤ R) : Q + 1 < 18446744073709551616 := by
  refine Nat.lt_of_not_le fun hc => ?_
  have : 18446744073709551616 * 18446744073709551616 ≤ (Q + 1) * D := Nat.mul_le_mul hc hD
  rw [Nat.add_mul, Nat.one_mul] at this
  omega

/-- `(Q + 1)·D ≤ N` in the same situation. -/
theorem qsucc_le {N D Q R : Nat} (h : N = Q * D + R) (hR : D ≤ R) : (Q + 1) * D ≤ N := by
  rw [Nat.add_mul, Nat.one_mul]; omega


/-- The bytecode's 128-bit subtraction `r - d` with a borrow (`rl < dl`), in the
`Nat` form `vcgen_exec` leaves, is the natural difference when `d ≤ r`. -/
theorem sub128_b {rh rl dh dl : Nat} (hrh : rh < 18446744073709551616) (_hrl : rl < 18446744073709551616)
    (hdh : dh < 18446744073709551616) (hdl : dl < 18446744073709551616) (hb : rl < dl)
    (hle : dh * 18446744073709551616 + dl ≤ rh * 18446744073709551616 + rl) :
    (18446744073709551615 + (18446744073709551616 - dh + rh)) % 18446744073709551616 *
        18446744073709551616 + (18446744073709551616 - dl + rl) % 18446744073709551616 =
      rh * 18446744073709551616 + rl - (dh * 18446744073709551616 + dl) := by
  grind

/-- ... without a borrow (`dl ≤ rl`). -/
theorem sub128_nb {rh rl dh dl : Nat} (hrh : rh < 18446744073709551616) (hrl : rl < 18446744073709551616)
    (hdh : dh < 18446744073709551616) (hdl : dl < 18446744073709551616) (hb : dl ≤ rl)
    (hle : dh * 18446744073709551616 + dl ≤ rh * 18446744073709551616 + rl) :
    (18446744073709551616 - dh + rh) % 18446744073709551616 * 18446744073709551616 +
        (18446744073709551616 - dl + rl) % 18446744073709551616 =
      rh * 18446744073709551616 + rl - (dh * 18446744073709551616 + dl) := by
  grind


/-- The high word of the 128-bit difference `r - d` (with a borrow, `d ≤ r`), in the two
`Nat` forms the obligations show it, is `rh - dh - 1`. -/
theorem hi_b {rh rl dh dl : Nat} (hrh : rh < 18446744073709551616) (_hrl : rl < 18446744073709551616)
    (hdh : dh < 18446744073709551616) (_hdl : dl < 18446744073709551616) (hb : rl < dl)
    (hle : dh * 18446744073709551616 + dl ≤ rh * 18446744073709551616 + rl) :
    (18446744073709551616 - 1 + (18446744073709551616 - dh + rh) % 18446744073709551616) %
      18446744073709551616 = rh - dh - 1 := by
  grind

theorem hi_b' {rh rl dh dl : Nat} (hrh : rh < 18446744073709551616) (_hrl : rl < 18446744073709551616)
    (hdh : dh < 18446744073709551616) (_hdl : dl < 18446744073709551616) (hb : rl < dl)
    (hle : dh * 18446744073709551616 + dl ≤ rh * 18446744073709551616 + rl) :
    (18446744073709551615 + (18446744073709551616 - dh + rh)) % 18446744073709551616 = rh - dh - 1 := by
  grind

/-- ... without a borrow: `rh - dh`. -/
theorem hi_nb {rh rl dh dl : Nat} (hrh : rh < 18446744073709551616) (hrl : rl < 18446744073709551616)
    (hdh : dh < 18446744073709551616) (_hdl : dl < 18446744073709551616)
    (hle : dh * 18446744073709551616 + dl ≤ rh * 18446744073709551616 + rl) :
    (18446744073709551616 - dh + rh) % 18446744073709551616 = rh - dh := by
  grind

/-- The low word: `rl - dl` (no borrow) or `rl + 2^64 - dl` (borrow). -/
theorem lo_nb {rl dl : Nat} (hrl : rl < 18446744073709551616) (hb : dl ≤ rl) :
    (18446744073709551616 - dl + rl) % 18446744073709551616 = rl - dl := by
  omega

theorem lo_b {rl dl : Nat} (hdl : dl < 18446744073709551616) (hb : rl < dl) :
    (18446744073709551616 - dl + rl) % 18446744073709551616 = 18446744073709551616 - dl + rl := by
  omega


/-- `n - (n / d)·d` in the `Nat` form of the bytecode: `n mod d`. -/
theorem sub_div_mul {n d : Nat} (hn : n < 18446744073709551616) :
    (18446744073709551616 - n / d * d % 18446744073709551616 + n) % 18446744073709551616 = n % d := by
  have h1 := Nat.div_mul_le_self n d
  have h2 := Nat.div_add_mod n d
  rw [Nat.mul_comm] at h2
  generalize n / d * d = m at *
  omega


/-- The 64-bit divisor path: `N / d = (n_hi / d)·2^64 + ((n_hi mod d)·2^64 + n_lo) / d`
(the first native division and long division by one more 64-bit digit). -/
theorem du_split (s0 : State) (h4 : s0.regs 4 = 0#64) (hd : 0 < (s0.regs 3).toNat) :
    Nv s0 / Dv s0 = (s0.regs 2).toNat / (s0.regs 3).toNat * 18446744073709551616 +
      ((s0.regs 2).toNat % (s0.regs 3).toNat * 18446744073709551616 + (s0.regs 1).toNat) /
        (s0.regs 3).toNat := by
  have : Dv s0 = (s0.regs 3).toNat := by unfold Dv; rw [h4]; simp
  rw [this, Nv_eq, Builtins.Div64.div_add_mul_div _ _ _ _ hd]

theorem mul_add_mul_mod (a b c M : Nat) : (a * M + b) * c % M = b * c % M := by
  rw [Nat.add_mul, Nat.mul_right_comm, Nat.mul_comm (a * c), Nat.mul_add_mod]

theorem shift_split (X K W : Nat) (hK : 0 < K) : X / W * (K * W) + X * K % (K * W) = X * K := by
  have h := Nat.div_add_mod (X * K) (K * W)
  rw [Nat.mul_comm X K, Nat.mul_div_mul_left _ _ hK] at h
  rw [Nat.mul_comm (X / W), Nat.mul_comm X K]
  exact h

/-- The normalized dividend `(r_hi:n_lo) << k` as the bytecode builds it: the top word by
`nat_top64`, the low word `n_lo << k` truncated. -/
theorem du_shift_val {rh nl k : Nat} (hk : k < 64) :
    (rh * 18446744073709551616 + nl) / 2 ^ (64 - k) * 18446744073709551616 +
        nl * 2 ^ k % 18446744073709551616 = (rh * 18446744073709551616 + nl) * 2 ^ k := by
  have hP : (18446744073709551616 : Nat) = 2 ^ k * 2 ^ (64 - k) := by
    rw [← Nat.pow_add, show k + (64 - k) = 64 by omega]
  rw [hP, ← mul_add_mul_mod rh nl (2 ^ k) (2 ^ k * 2 ^ (64 - k))]
  exact shift_split _ _ _ (Nat.two_pow_pos k)


/-- `n mod d` for `d = d_lo`: the remainder of the high word, then of `r_hi:n_lo`. -/
theorem du_mod_split (s0 : State) (h4 : s0.regs 4 = 0#64) :
    Nv s0 % Dv s0 = ((s0.regs 2).toNat % (s0.regs 3).toNat * 18446744073709551616 + (s0.regs 1).toNat) %
      (s0.regs 3).toNat := by
  have : Dv s0 = (s0.regs 3).toNat := by unfold Dv; rw [h4]; simp
  rw [this, Nv_eq, Builtins.Div64.mod_add_mul_mod]

/-- `(n mod d)·2^k` from the normalized operands `(r_hi:n_lo) << k` and `d << k`. -/
theorem du_mod_shift (s0 : State) (h4 : s0.regs 4 = 0#64) {r k : Nat}
    (hr : r = (s0.regs 2).toNat % (s0.regs 3).toNat) (hk : k < 64) :
    Nv s0 % Dv s0 * 2 ^ k =
      ((r * 18446744073709551616 + (s0.regs 1).toNat) / 2 ^ (64 - k) * 18446744073709551616 +
        (s0.regs 1).toNat * 2 ^ k % 18446744073709551616) % ((s0.regs 3).toNat * 2 ^ k) := by
  rw [du_shift_val hk, Nat.mul_mod_mul_right, hr, du_mod_split s0 h4]

/-- The normalized top word stays below the normalized divisor. -/
theorem top_lt {r d nl k : Nat} (hrd : r < d) (hnl : nl < 2 ^ 64) (hk : k ≤ 64) :
    (r * 2 ^ 64 + nl) / 2 ^ (64 - k) < d * 2 ^ k := by
  rw [Nat.div_lt_iff_lt_mul (Nat.two_pow_pos _), Nat.mul_assoc, ← Nat.pow_add,
    show k + (64 - k) = 64 by omega]
  have := Nat.mul_le_mul_right (2 ^ 64) (Nat.succ_le_of_lt hrd)
  rw [Nat.succ_mul] at this
  omega


/-! ## Knuth's digit step, with the divisor named -/

section KnuthV
open Builtins.Div64
variable {ut un v vn1 vn0 q rhat : Nat}

theorem kge (hv : v = vn1 * 2 ^ 32 + vn0) (hvn1 : 0 < vn1) (hun : un < 2 ^ 32) :
    (ut * 2 ^ 32 + un) / v ≤ ut / vn1 := by
  subst hv; exact knuth_hat_ge hvn1 hun

theorem kle (hv : v = vn1 * 2 ^ 32 + vn0) (hvn1 : 2 ^ 31 ≤ vn1) (hvn0 : vn0 < 2 ^ 32) (hut : ut < v) :
    ut / vn1 ≤ (ut * 2 ^ 32 + un) / v + 2 := by
  subst hv; exact knuth_hat_le hvn1 hvn0 hut

theorem klt (hv : v = vn1 * 2 ^ 32 + vn0) (hvn1 : 2 ^ 31 ≤ vn1) (hvn0 : vn0 < 2 ^ 32) (hut : ut < v) :
    ut / vn1 < 2 ^ 32 + 2 := by
  subst hv; exact knuth_hat_lt hvn1 hvn0 hut

theorem kdig (hv : v = vn1 * 2 ^ 32 + vn0) (hut : ut < v) (hun : un < 2 ^ 32) :
    (ut * 2 ^ 32 + un) / v < 2 ^ 32 := by
  subst hv; exact knuth_digit_lt hut hun

theorem ktest_gt (hv : v = vn1 * 2 ^ 32 + vn0) (h : rhat + q * vn1 = ut)
    (ht : rhat * 2 ^ 32 + un < q * vn0) : (ut * 2 ^ 32 + un) / v < q := by
  subst hv; exact knuth_test_gt h ht

theorem kbig_gt (hv : v = vn1 * 2 ^ 32 + vn0) (hut : ut < v) (hun : un < 2 ^ 32) (hq : 2 ^ 32 ≤ q) :
    (ut * 2 ^ 32 + un) / v < q := by
  subst hv; exact knuth_big_gt hut hun hq

theorem ktest_le (hv : v = vn1 * 2 ^ 32 + vn0) (hv1 : 0 < vn1) (h : rhat + q * vn1 = ut)
    (ht : q * vn0 ≤ rhat * 2 ^ 32 + un) : q ≤ (ut * 2 ^ 32 + un) / v := by
  subst hv; exact knuth_test_le hv1 h ht

theorem kbreak_le (hv : v = vn1 * 2 ^ 32 + vn0) (hv1 : 0 < vn1) (h : rhat + q * vn1 = ut)
    (hr : 2 ^ 32 ≤ rhat) (hq : q ≤ 2 ^ 32 + 1) (hvn0 : vn0 < 2 ^ 32) :
    q ≤ (ut * 2 ^ 32 + un) / v := by
  subst hv; exact knuth_break_le hv1 h hr hq hvn0

end KnuthV

/-- A word as its two 32-bit digits, in the `Nat` forms of the bytecode. -/
theorem split32 (x : Nat) : x = x >>> 32 * 2 ^ 32 + x % 2 ^ 32 := by
  rw [Nat.shiftRight_eq_div_pow]; omega

theorem split32' (x : Nat) (_h : x < 18446744073709551616) :
    x >>> 32 * 4294967296 + (x <<< 32 % 18446744073709551616) >>> 32 = x := by
  rw [Nat.shiftRight_eq_div_pow, Nat.shiftRight_eq_div_pow, Nat.shiftLeft_eq]; omega

/-- `ut - (ut / vn1)·vn1` in the bytecode's `Nat` form, plus the product, is `ut`. -/
theorem rhat_add {ut vn1 : Nat} (hut : ut < 18446744073709551616) :
    (18446744073709551616 - ut / vn1 * vn1 % 18446744073709551616 + ut) % 18446744073709551616 +
      ut / vn1 * vn1 = ut := by
  rw [sub_div_mul hut]; exact Nat.mod_add_div' ut vn1


/-- The loop test of `divlu_norm` (`q·vn0 > rhat·2^32 + un`, all digits below `2^32`
except `q ≤ 2^32 - 1`), true. -/
theorem ktest_true_bv {q vn0 rhat un : BitVec 64} (hq : q ≤ 4294967295#64)
    (hvn0 : vn0.toNat < 2 ^ 32) (hr : rhat.toNat < 2 ^ 32) (hu : un.toNat < 2 ^ 32)
    (h : rhat <<< 32 ||| un < q * vn0) : rhat.toNat * 2 ^ 32 + un.toNat < q.toNat * vn0.toNat := by
  have hq' : q.toNat ≤ 4294967295 := hq
  have hm : q.toNat * vn0.toNat < 2 ^ 64 := by
    have := Nat.mul_le_mul hq' (Nat.le_of_lt_succ hvn0); omega
  have := BitVec.lt_def.mp h
  rw [BitVec.toNat_or, BitVec.toNat_shiftLeft, Mul64.toNat_mul_of_lt hm, Nat.shiftLeft_eq,
    Nat.mod_eq_of_lt (by omega), ← Nat.shiftLeft_eq, ← Nat.shiftLeft_add_eq_or_of_lt hu,
    Nat.shiftLeft_eq] at this
  exact this

/-- ... false. -/
theorem ktest_false_bv {q vn0 rhat un : BitVec 64} (hq : q ≤ 4294967295#64)
    (hvn0 : vn0.toNat < 2 ^ 32) (hr : rhat.toNat < 2 ^ 32) (hu : un.toNat < 2 ^ 32)
    (h : q * vn0 ≤ rhat <<< 32 ||| un) : q.toNat * vn0.toNat ≤ rhat.toNat * 2 ^ 32 + un.toNat := by
  have hq' : q.toNat ≤ 4294967295 := hq
  have hm : q.toNat * vn0.toNat < 2 ^ 64 := by
    have := Nat.mul_le_mul hq' (Nat.le_of_lt_succ hvn0); omega
  have := BitVec.le_def.mp h
  rw [BitVec.toNat_or, BitVec.toNat_shiftLeft, Mul64.toNat_mul_of_lt hm, Nat.shiftLeft_eq,
    Nat.mod_eq_of_lt (by omega), ← Nat.shiftLeft_eq, ← Nat.shiftLeft_add_eq_or_of_lt hu,
    Nat.shiftLeft_eq] at this
  exact this


/-- `ktest_true_bv` with `q ≤ 2^32` (the 64-bit path's second loop compares `q` with a
register that holds `2^32 - 1` or `2^32`). -/
theorem ktest_true_bv' {q vn0 rhat un : BitVec 64} (hq : q.toNat ≤ 4294967296)
    (hvn0 : vn0.toNat < 2 ^ 32) (hr : rhat.toNat < 2 ^ 32) (hu : un.toNat < 2 ^ 32)
    (h : rhat <<< 32 ||| un < q * vn0) : rhat.toNat * 2 ^ 32 + un.toNat < q.toNat * vn0.toNat := by
  have hm : q.toNat * vn0.toNat < 2 ^ 64 := by
    have := Nat.mul_le_mul hq (Nat.le_of_lt_succ hvn0); omega
  have := BitVec.lt_def.mp h
  rw [BitVec.toNat_or, BitVec.toNat_shiftLeft, Mul64.toNat_mul_of_lt hm, Nat.shiftLeft_eq,
    Nat.mod_eq_of_lt (by omega), ← Nat.shiftLeft_eq, ← Nat.shiftLeft_add_eq_or_of_lt hu,
    Nat.shiftLeft_eq] at this
  exact this

theorem ktest_false_bv' {q vn0 rhat un : BitVec 64} (hq : q.toNat ≤ 4294967296)
    (hvn0 : vn0.toNat < 2 ^ 32) (hr : rhat.toNat < 2 ^ 32) (hu : un.toNat < 2 ^ 32)
    (h : q * vn0 ≤ rhat <<< 32 ||| un) : q.toNat * vn0.toNat ≤ rhat.toNat * 2 ^ 32 + un.toNat := by
  have hm : q.toNat * vn0.toNat < 2 ^ 64 := by
    have := Nat.mul_le_mul hq (Nat.le_of_lt_succ hvn0); omega
  have := BitVec.le_def.mp h
  rw [BitVec.toNat_or, BitVec.toNat_shiftLeft, Mul64.toNat_mul_of_lt hm, Nat.shiftLeft_eq,
    Nat.mod_eq_of_lt (by omega), ← Nat.shiftLeft_eq, ← Nat.shiftLeft_add_eq_or_of_lt hu,
    Nat.shiftLeft_eq] at this
  exact this

theorem sub1_mul (q v : Nat) (h : 1 ≤ q) : (q - 1) * v + v = q * v := by
  rw [Nat.sub_mul, Nat.one_mul]; have := Nat.le_mul_of_pos_left v h; omega


/-- `q - 1` as the bytecode computes it (`q + (2^64 - 1)`), for `1 ≤ q < 2^64`. -/
theorem qdec {q : Nat} (h1 : 1 ≤ q) (h2 : q < 18446744073709551616) :
    (q + 18446744073709551615) % 18446744073709551616 = q - 1 := by
  rw [show q + 18446744073709551615 = (q - 1) + 18446744073709551616 by omega, Nat.add_mod_right,
    Nat.mod_eq_of_lt (by omega)]

/-- A sum that does not wrap. -/
theorem add_nowrap {a b : Nat} (h : a + b < 18446744073709551616) :
    (a + b) % 18446744073709551616 = a + b := Nat.mod_eq_of_lt h


/-- The partial remainder `un21 = (un32:un1) - q1·v` as the bytecode computes it (in 64
bits, with `q1` the exact digit): `(un32·2^32 + un1) mod v`. -/
theorem un21_eq {un32 un1 q1 v : Nat} (hq : q1 = (un32 * 2 ^ 32 + un1) / v) (hv : 0 < v)
    (_hut : un32 < v) (hun : un1 < 2 ^ 32) (hv64 : v < 18446744073709551616) :
    (18446744073709551616 - q1 * v % 18446744073709551616 +
        (un32 <<< 32 % 18446744073709551616 ||| un1)) % 18446744073709551616 =
      (un32 * 2 ^ 32 + un1) % v := by
  have hor : un32 <<< 32 % 18446744073709551616 ||| un1 = un32 * 2 ^ 32 % 18446744073709551616 + un1 := by
    have := or_lo32 un32 un1 hun
    rw [Nat.shiftLeft_eq]
    rw [this]; omega
  rw [hor]
  generalize hT : un32 * 2 ^ 32 + un1 = T at *
  have h1 : q1 * v ≤ T := by rw [hq]; exact Nat.div_mul_le_self _ _
  have h2 := Nat.div_add_mod T v
  rw [← hq, Nat.mul_comm] at h2
  have h3 : T % v < v := Nat.mod_lt _ hv
  -- `T mod 2^64 = (un32·2^32 mod 2^64) + un1`.
  have h4 : un32 * 2 ^ 32 % 18446744073709551616 + un1 = T % 18446744073709551616 := by
    rw [← hT]; omega
  rw [h4]
  generalize q1 * v = P at *
  omega


/-- The remainder estimate `rhat0 = un21 - q0·vn1` (with `q0 = un21 / vn1`) in the
`Nat` form of the bytecode, `un21` itself written out: `un21 mod vn1`. -/
theorem rhat0_eq {un32 un1 q1 v vn1 : Nat} (hq : q1 = (un32 * 2 ^ 32 + un1) / v) (hv : 0 < v)
    (hut : un32 < v) (hun : un1 < 2 ^ 32) (hv64 : v < 18446744073709551616) :
    (18446744073709551616 - (un32 * 2 ^ 32 + un1) % v / vn1 * vn1 % 18446744073709551616 +
        (18446744073709551616 - q1 * v % 18446744073709551616 +
          (un32 <<< 32 % 18446744073709551616 ||| un1))) % 18446744073709551616 =
      (un32 * 2 ^ 32 + un1) % v % vn1 := by
  rw [← Nat.add_mod_mod, un21_eq hq hv hut hun hv64]
  exact sub_div_mul (by have := Nat.mod_lt (un32 * 2 ^ 32 + un1) hv; omega)

/-- One more digit of long division: the quotient of `T·2^32 + u` by `v`. -/
theorem digit_step (T u v : Nat) (hv : 0 < v) :
    (T * 2 ^ 32 + u) / v = T / v * 2 ^ 32 + (T % v * 2 ^ 32 + u) / v :=
  Builtins.Div64.div_add_mul_div T u v (2 ^ 32) hv


/-- The global equation of the long division, one 32-bit digit further. -/
theorem glob_step {N Q a b u v : Nat} (hv : 0 < v)
    (h : N = Q + (a * 18446744073709551616 + b * 4294967296 + u) / v) :
    N = Q + (a * 2 ^ 32 + b) / v * 4294967296 + ((a * 2 ^ 32 + b) % v * 4294967296 + u) / v := by
  have e := digit_step (a * 2 ^ 32 + b) u v hv
  have e2 : (a * 2 ^ 32 + b) * 2 ^ 32 + u = a * 18446744073709551616 + b * 4294967296 + u := by omega
  rw [e2] at e
  rw [h, e]
  simp only [Nat.reducePow, Nat.add_assoc]


/-- Two 32-bit digits packed into one word (`q0 | q1 << 32`). -/
theorem or_shl32 {a b : BitVec 64} (ha : a.toNat < 2 ^ 32) (hb : b.toNat < 2 ^ 32) :
    (a ||| b <<< (32 : Nat)).toNat = b.toNat * 2 ^ 32 + a.toNat := by
  rw [BitVec.toNat_or, BitVec.toNat_shiftLeft, Nat.shiftLeft_eq,
    Nat.mod_eq_of_lt (by have : b.toNat * 2 ^ 32 < 2 ^ 32 * 2 ^ 32 := Nat.mul_lt_mul_of_pos_right hb (by decide); omega),
    Nat.or_comm, ← Nat.shiftLeft_eq, ← Nat.shiftLeft_add_eq_or_of_lt ha, Nat.shiftLeft_eq]


/-- The halved dividend of the 64-bit path, `(n_hi >> 1) : ((n_hi << 63) | (n_lo >> 1))`. -/
theorem half_split (nh nl : Nat) (hl : nl < 18446744073709551616) :
    nh / 2 * 18446744073709551616 + (nh <<< 63 % 18446744073709551616 ||| nl >>> 1) =
      (nh * 18446744073709551616 + nl) / 2 := by
  have e : nh <<< 63 % 18446744073709551616 = nh % 2 * 2 ^ 63 := by rw [Nat.shiftLeft_eq]; omega
  rw [e, Nat.shiftRight_eq_div_pow, ← Nat.shiftLeft_eq,
    ← Nat.shiftLeft_add_eq_or_of_lt (by omega : nl / 2 ^ 1 < 2 ^ 63), Nat.shiftLeft_eq]
  omega


/-- `un21_eq` with the operands of the `|` swapped (the 64-bit path's register order). -/
theorem un21_eq' {un32 un1 q1 v : Nat} (hq : q1 = (un32 * 2 ^ 32 + un1) / v) (hv : 0 < v)
    (hut : un32 < v) (hun : un1 < 2 ^ 32) (hv64 : v < 18446744073709551616) :
    (18446744073709551616 - q1 * v % 18446744073709551616 +
        (un1 ||| un32 <<< 32 % 18446744073709551616)) % 18446744073709551616 =
      (un32 * 2 ^ 32 + un1) % v := by
  rw [Nat.or_comm]; exact un21_eq hq hv hut hun hv64

theorem rhat0_eq' {un32 un1 q1 v vn1 : Nat} (hq : q1 = (un32 * 2 ^ 32 + un1) / v) (hv : 0 < v)
    (hut : un32 < v) (hun : un1 < 2 ^ 32) (hv64 : v < 18446744073709551616) :
    (18446744073709551616 - (un32 * 2 ^ 32 + un1) % v / vn1 * vn1 % 18446744073709551616 +
        (18446744073709551616 - q1 * v % 18446744073709551616 +
          (un1 ||| un32 <<< 32 % 18446744073709551616))) % 18446744073709551616 =
      (un32 * 2 ^ 32 + un1) % v % vn1 := by
  rw [Nat.or_comm]; exact rhat0_eq hq hv hut hun hv64

/-- The remainder form of `glob_step`: one more 32-bit digit of long division. -/
theorem glob_mod (a b u v : Nat) :
    (a * 18446744073709551616 + b * 4294967296 + u) % v = ((a * 2 ^ 32 + b) % v * 4294967296 + u) % v := by
  have e : a * 18446744073709551616 + b * 4294967296 + u = (a * 2 ^ 32 + b) * 4294967296 + u := by omega
  rw [e, Builtins.Div64.mod_add_mul_mod]

/-- The 64-bit path's global equation one digit further: `(N / 2) / v1` from the first
digit `q1` and the next partial remainder. -/
theorem glob_step2 {N q1 a b u v : Nat} (hv : 0 < v) (hq : q1 = (a * 2 ^ 32 + b) / v)
    (h : a * 18446744073709551616 + b * 4294967296 + u = N) :
    q1 * 4294967296 + ((a * 2 ^ 32 + b) % v * 4294967296 + u) / v = N / v := by
  have e := digit_step (a * 2 ^ 32 + b) u v hv
  have e2 : (a * 2 ^ 32 + b) * 2 ^ 32 + u = N := by
    rw [← h, Nat.add_mul, Nat.mul_assoc]
  rw [e2] at e
  rw [e, hq]


/-! ## The 64-bit path's estimate, in bytecode form -/

theorem xor63_lt : ∀ s, s < 64 → s ^^^ 63 = 63 - s := by decide

/-- `63 - s` as the bytecode computes it (`s ^ 63`, masked to 32 bits, `% 64`). -/
theorem sh_xor63 {s : Nat} (hs : s < 64) :
    ((s ^^^ 63) <<< 32 % 18446744073709551616) >>> 32 % 64 = 63 - s := by
  rw [xor63_lt s hs, Nat.shiftLeft_eq, Nat.shiftRight_eq_div_pow]; omega

theorem or_shl32_nat {a b : Nat} (ha : a < 2 ^ 32) (hb : b < 2 ^ 32) :
    (a ||| b <<< 32 % 18446744073709551616) = b * 2 ^ 32 + a := by
  have : b <<< 32 % 18446744073709551616 = b <<< 32 := by
    rw [Nat.shiftLeft_eq]; exact Nat.mod_eq_of_lt (by
      have : b * 2 ^ 32 < 2 ^ 32 * 2 ^ 32 := Nat.mul_lt_mul_of_pos_right hb (by decide); omega)
  rw [this, Nat.or_comm, ← Nat.shiftLeft_add_eq_or_of_lt ha, Nat.shiftLeft_eq]

/-- The estimate `E = q1 >> (63 - s)` of the 64-bit path satisfies
`(E - 1)·D ≤ N < (E + 1)·D` (`qu64_est`), given `q1 = (N / 2) / v1` from `divlu_norm`. -/
theorem qu64_E {N D V1 s SH a b : Nat} (hN : N < 2 ^ 128) (hs64 : s < 64)
    (hV1 : V1 = D / 2 ^ (64 - s)) (hV63 : 2 ^ 63 ≤ V1) (ha : a < 2 ^ 32) (hb : b < 2 ^ 32)
    (hQ : b * 4294967296 + a = N / 2 / V1) (hSH : SH = 63 - s) :
    ((a ||| b <<< 32 % 18446744073709551616) >>> SH - 1) * D ≤ N ∧
      N < ((a ||| b <<< 32 % 18446744073709551616) >>> SH + 1) * D ∧
      (a ||| b <<< 32 % 18446744073709551616) >>> SH < 18446744073709551616 := by
  rw [or_shl32_nat ha hb, hSH, Nat.shiftRight_eq_div_pow]
  have hH : (2 : Nat) * 2 ^ (63 - s) = 2 ^ (64 - s) := by
    rw [← Nat.pow_succ']; congr 1; omega
  have e := Builtins.Div64.qu64_est (N := N) (D := D) (H := 2 ^ (63 - s)) (V1 := V1)
    (q0 := (b * 2 ^ 32 + a) / 2 ^ (63 - s)) hN (Nat.two_pow_pos _) (by rw [hH]; exact hV1) hV63
    (by rw [← hQ])
  refine ⟨e.1, e.2, ?_⟩
  have : (b * 2 ^ 32 + a) / 2 ^ (63 - s) ≤ b * 2 ^ 32 + a := Nat.div_le_self _ _
  omega

/-- `(2^64 - 1 + E) mod 2^64 = E - 1` for `0 < E < 2^64`. -/
theorem qdec' {E : Nat} (h1 : 1 ≤ E) (h2 : E < 18446744073709551616) :
    (18446744073709551615 + E) % 18446744073709551616 = E - 1 := by
  rw [Nat.add_comm]; exact qdec h1 h2

theorem est2_of_E {N D E : Nat} (_h1 : (E - 1) * D ≤ N) (h2 : N < (E + 1) * D) (hE : 1 ≤ E) :
    N < (E - 1) * D + 2 * D := by
  have : (E + 1) * D = (E - 1) * D + 2 * D := by
    rw [← Nat.add_mul]; congr 1; omega
  omega


theorem E_of_bv {a b : BitVec 64} {SH : Nat} (h : (a ||| b <<< (32 : Nat)) >>> SH = 0#64) :
    (a.toNat ||| b.toNat <<< 32 % 18446744073709551616) >>> SH = 0 := by
  have := congrArg BitVec.toNat h
  simpa [BitVec.toNat_ushiftRight, BitVec.toNat_or, BitVec.toNat_shiftLeft] using this

theorem E_of_bv_ne {a b : BitVec 64} {SH : Nat} (h : ¬ (a ||| b <<< (32 : Nat)) >>> SH = 0#64) :
    (a.toNat ||| b.toNat <<< 32 % 18446744073709551616) >>> SH ≠ 0 := by
  intro h'; apply h; apply BitVec.eq_of_toNat_eq
  simpa [BitVec.toNat_ushiftRight, BitVec.toNat_or, BitVec.toNat_shiftLeft] using h'


/-! ## The product's low word, two ways

The 64-bit path's multiply computes `p_lo = q·d_lo mod 2^64` once; its path condition
(the borrow test) shows it as a `BitVec` sum, its obligations as a `Nat` term. -/

theorem lo32_pow (x : Nat) : x * 2 ^ 32 % 2 ^ 64 / 2 ^ 32 = x % 2 ^ 32 := by omega

theorem or_add_lo {A B : Nat} (hA : A % 2 ^ 32 = 0) (hB : B < 2 ^ 32) : A ||| B = A + B := by
  have e : A = A / 2 ^ 32 * 2 ^ 32 := by have := Nat.div_add_mod A (2 ^ 32); rw [hA] at this; omega
  rw [e, ← Nat.shiftLeft_eq, ← Nat.shiftLeft_add_eq_or_of_lt hB]

/-- `p_lo` in the obligations' `Nat` form. -/
theorem plo_nat_eq (q d : Nat) (hq : q < 2 ^ 64) (hd : d < 2 ^ 64) :
    ((((q <<< 32 % 18446744073709551616) >>> 32 * (d <<< 32 % 18446744073709551616) >>> 32 % 18446744073709551616) >>> 32 + (((q <<< 32 % 18446744073709551616) >>> 32 * d >>> 32 % 18446744073709551616) <<< 32 % 18446744073709551616) >>> 32 + ((q >>> 32 * (d <<< 32 % 18446744073709551616) >>> 32 % 18446744073709551616) <<< 32 % 18446744073709551616) >>> 32) % 18446744073709551616) <<< 32 % 18446744073709551616 ||| (((q <<< 32 % 18446744073709551616) >>> 32 * (d <<< 32 % 18446744073709551616) >>> 32 % 18446744073709551616) <<< 32 % 18446744073709551616) >>> 32 = q * d % 18446744073709551616 := by
  simp only [Nat.shiftLeft_eq, Nat.shiftRight_eq_div_pow, lo32_nat]
  rw [or_lo32 _ _ (by omega)]
  have hq0 : q % 2 ^ 32 < 2 ^ 32 := Nat.mod_lt _ (by decide)
  have hd0 : d % 2 ^ 32 < 2 ^ 32 := Nat.mod_lt _ (by decide)
  have hq1 : q / 2 ^ 32 < 2 ^ 32 := by omega
  have hd1 : d / 2 ^ 32 < 2 ^ 32 := by omega
  have b00 := limb_mul_le hq0 hd0
  have b01 := limb_mul_le hq0 hd1
  have b10 := limb_mul_le hq1 hd0
  have hm := mul_limbs q d 32
  generalize q % 2 ^ 32 * (d % 2 ^ 32) = p00 at *
  generalize q % 2 ^ 32 * (d / 2 ^ 32) = p01 at *
  generalize q / 2 ^ 32 * (d % 2 ^ 32) = p10 at *
  generalize q / 2 ^ 32 * (d / 2 ^ 32) = p11 at *
  generalize q * d = qd at *
  omega

/-- `p_lo` in the path conditions' `BitVec` form. -/
theorem plo_bv_eq (q d : BitVec 64) :
    ((q <<< 32 >>> 32 * d <<< 32 >>> 32) >>> 32 <<< 32 + (q <<< 32 >>> 32 * d >>> 32) <<< 32 >>> 32 <<< 32 + (q >>> 32 * d <<< 32 >>> 32) <<< 32 >>> 32 <<< 32 ||| (q <<< 32 >>> 32 * d <<< 32 >>> 32) <<< 32 >>> 32).toNat = q.toNat * d.toNat % 18446744073709551616 := by
  rw [BitVec.toNat_or, or_add_lo]
  · simp only [Sbpf.toNat_add', BitVec.toNat_shiftLeft, BitVec.toNat_ushiftRight, Sbpf.toNat_mul',
      Nat.shiftLeft_eq, Nat.shiftRight_eq_div_pow]
    have hq := q.isLt
    have hd := d.isLt
    have hq0 : q.toNat % 2 ^ 32 < 2 ^ 32 := Nat.mod_lt _ (by decide)
    have hd0 : d.toNat % 2 ^ 32 < 2 ^ 32 := Nat.mod_lt _ (by decide)
    have hq1 : q.toNat / 2 ^ 32 < 2 ^ 32 := by omega
    have hd1 : d.toNat / 2 ^ 32 < 2 ^ 32 := by omega
    simp only [lo32_pow]
    have b00 := limb_mul_le hq0 hd0
    have b01 := limb_mul_le hq0 hd1
    have b10 := limb_mul_le hq1 hd0
    have hm := mul_limbs q.toNat d.toNat 32
    generalize q.toNat % 2 ^ 32 * (d.toNat % 2 ^ 32) = p00 at *
    generalize q.toNat % 2 ^ 32 * (d.toNat / 2 ^ 32) = p01 at *
    generalize q.toNat / 2 ^ 32 * (d.toNat % 2 ^ 32) = p10 at *
    generalize q.toNat / 2 ^ 32 * (d.toNat / 2 ^ 32) = p11 at *
    generalize q.toNat * d.toNat = qd at *
    omega
  · simp only [Sbpf.toNat_add', BitVec.toNat_shiftLeft, Nat.shiftLeft_eq]; omega
  · rw [toNat_lo32]; omega


/-- `b` is the borrow of the low-word subtraction `lo - p` (`b ∈ {0, 1}`). -/
def BorrowOf (b lo p : BitVec 64) : Prop :=
  b.toNat ≤ 1 ∧ p.toNat ≤ lo.toNat + b.toNat * 2 ^ 64 ∧ lo.toNat + b.toNat * 2 ^ 64 < p.toNat + 2 ^ 64

/-- The 128-bit remainder `(nh:nl) - (ph:pl)` as the bytecode computes it, the borrow
`b` subtracted from the high word: the natural difference when it does not wrap. -/
theorem rem128 {nh nl ph pl b : BitVec 64} (hB : BorrowOf b nl pl)
    (hle : ph.toNat * 2 ^ 64 + pl.toNat ≤ nh.toNat * 2 ^ 64 + nl.toNat) :
    (nh - ph - b).toNat * 2 ^ 64 + (nl - pl).toNat =
      nh.toNat * 2 ^ 64 + nl.toNat - (ph.toNat * 2 ^ 64 + pl.toNat) := by
  obtain ⟨h1, h2, h3⟩ := hB
  have := nh.isLt; have := nl.isLt; have := ph.isLt; have := pl.isLt
  rw [BitVec.toNat_sub, BitVec.toNat_sub, BitVec.toNat_sub]
  generalize nh.toNat = a, nl.toNat = c, ph.toNat = d, pl.toNat = e, b.toNat = f at *
  grind


/-! ## A divisor below `2^32`

`udivmod128` divides by a 32-bit `d` in four 32-bit digits, the remainder of each step
shifted into the next. The bytecode keeps the partial remainders implicitly, by
wrapping subtractions whose high halves cancel when shifted (`div_small_core`). -/

theorem bv_mod_sub (a d : BitVec 64) : (a - a / d * d).toNat = a.toNat % d.toNat := by
  have hle : a.toNat / d.toNat * d.toNat ≤ a.toNat := Nat.div_mul_le_self _ _
  have hm : (a / d * d).toNat = a.toNat / d.toNat * d.toNat := by
    rw [toNat_mul_of_lt (by rw [BitVec.toNat_udiv]; have := a.isLt; omega), BitVec.toNat_udiv]
  rw [BitVec.toNat_sub, hm]
  have := a.isLt
  have := Nat.div_add_mod a.toNat d.toNat
  rw [Nat.mul_comm] at this
  omega

theorem bv_shl_or (x y : BitVec 64) (hx : x.toNat < 2 ^ 32) (hy : y.toNat < 2 ^ 32) :
    (x <<< (32 : Nat) ||| y).toNat = x.toNat * 2 ^ 32 + y.toNat := by
  rw [BitVec.or_comm]; exact or_shl32 hy hx

theorem lo32_bv {d : BitVec 64} (hd : d.toNat < 2 ^ 32) : d <<< (32 : Nat) >>> (32 : Nat) = d := by
  apply BitVec.eq_of_toNat_eq; rw [toNat_lo32]; omega

theorem bv_shl_or' (x y : BitVec 64) (hy : y.toNat < 2 ^ 32) :
    (x <<< (32 : Nat) ||| y).toNat = x.toNat % 2 ^ 32 * 2 ^ 32 + y.toNat := by
  have e : x <<< (32 : Nat) = (x <<< (32 : Nat) >>> (32 : Nat)) <<< (32 : Nat) := by
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_shiftLeft, BitVec.toNat_shiftLeft, toNat_lo32, Nat.shiftLeft_eq, Nat.shiftLeft_eq]
    have := x.isLt; omega
  rw [e, bv_shl_or _ _ (by rw [toNat_lo32]; omega) hy, toNat_lo32]

theorem asm_eq (a b c e : Nat) :
    (a * 2 ^ 32 + b) * 2 ^ 64 + (c * 2 ^ 32 + e) = ((a * 2 ^ 32 + b) * 2 ^ 32 + c) * 2 ^ 32 + e := by
  omega

theorem split_hl (h l : Nat) : h * 2 ^ 64 + l = (h * 2 ^ 32 + l / 2 ^ 32) * 2 ^ 32 + l % 2 ^ 32 := by
  omega

theorem shl32_mod (X : BitVec 64) : (X <<< (32 : Nat)).toNat = X.toNat % 2 ^ 32 * 2 ^ 32 := by
  rw [BitVec.toNat_shiftLeft, Nat.shiftLeft_eq]; have := X.isLt; omega

/-- The quotient of `h:l` by `0 < d < 2^32`, exactly as the bytecode computes it
(digits `q3 … q0`; the high word `q3 << 32 | q2`, `q1 >> 32 = 0`). -/
theorem div_small_core (h l d : BitVec 64) (hd0 : 0 < d.toNat) (hd : d.toNat < 2 ^ 32) :
    ((h >>> 32 / d <<< 32 >>> 32) <<< 32 ||| (((h - ((h >>> 32 - h >>> 32 / d <<< 32 >>> 32 * d) <<< 32 ||| h <<< 32 >>> 32) / d * d) <<< 32 ||| l >>> 32) / d) >>> 32 ||| ((h >>> 32 - h >>> 32 / d <<< 32 >>> 32 * d) <<< 32 ||| h <<< 32 >>> 32) / d) ++ (((l >>> 32 - ((h - ((h >>> 32 - h >>> 32 / d <<< 32 >>> 32 * d) <<< 32 ||| h <<< 32 >>> 32) / d * d) <<< 32 ||| l >>> 32) / d * d) <<< 32 ||| l <<< 32 >>> 32) / d ||| (((h - ((h >>> 32 - h >>> 32 / d <<< 32 >>> 32 * d) <<< 32 ||| h <<< 32 >>> 32) / d * d) <<< 32 ||| l >>> 32) / d) <<< 32) = (h ++ l) / (0#64 ++ d) := by
  have hdl : d <<< (32 : Nat) >>> (32 : Nat) = d := lo32_bv hd
  rw [hdl]
  have hH := h.isLt
  have hL := l.isLt
  have hD : (0#64 ++ d).toNat = d.toNat := by rw [toNat_append_eq]; simp
  -- The digits and partial remainders of the long division of `h:l` by `d` in base `2^32`.
  generalize hA3 : h.toNat / 2 ^ 32 = A3
  have eh3 : (h >>> (32 : Nat)).toNat = A3 := by rw [toNat_hi32, hA3]
  have hA3lt : A3 < 2 ^ 32 := by rw [← hA3]; omega
  -- q3, r3, c2
  have eq3 : (h >>> (32 : Nat) / d).toNat = A3 / d.toNat := by rw [BitVec.toNat_udiv, eh3]
  have er3 : (h >>> (32 : Nat) - h >>> (32 : Nat) / d * d).toNat = A3 % d.toNat := by rw [bv_mod_sub, eh3]
  have hr3 : A3 % d.toNat < d.toNat := Nat.mod_lt _ hd0
  have ec2 : ((h >>> (32 : Nat) - h >>> (32 : Nat) / d * d) <<< (32 : Nat) ||| h <<< (32 : Nat) >>> (32 : Nat)).toNat =
      A3 % d.toNat * 2 ^ 32 + h.toNat % 2 ^ 32 := by
    rw [bv_shl_or _ _ (by rw [er3]; omega) (by rw [toNat_lo32]; omega), er3, toNat_lo32]
  generalize hC2 : A3 % d.toNat * 2 ^ 32 + h.toNat % 2 ^ 32 = C2 at ec2
  generalize (h >>> (32 : Nat) - h >>> (32 : Nat) / d * d) <<< (32 : Nat) ||| h <<< (32 : Nat) >>> (32 : Nat) = c2 at *
  have hC2lt : C2 < d.toNat * 2 ^ 32 := by
    rw [← hC2]; have := Nat.mul_le_mul_right (2 ^ 32) (Nat.succ_le_of_lt hr3); rw [Nat.succ_mul] at this; omega
  have eq2 : (c2 / d).toNat = C2 / d.toNat := by rw [BitVec.toNat_udiv, ec2]
  have hq2 : C2 / d.toNat < 2 ^ 32 := by rw [Nat.div_lt_iff_lt_mul hd0, Nat.mul_comm]; exact hC2lt
  -- h = q3·d·2^32 + c2
  have hHsplit : h.toNat = A3 / d.toNat * d.toNat * 2 ^ 32 + C2 := by
    rw [← hC2]
    have h1 : h.toNat = A3 * 2 ^ 32 + h.toNat % 2 ^ 32 := by rw [← hA3]; omega
    calc h.toNat = A3 * 2 ^ 32 + h.toNat % 2 ^ 32 := h1
      _ = (A3 / d.toNat * d.toNat + A3 % d.toNat) * 2 ^ 32 + h.toNat % 2 ^ 32 := by
        rw [Nat.div_add_mod']
      _ = _ := by rw [Nat.add_mul, Nat.add_assoc]
  -- x = h - q2·d = q3·d·2^32 + c2 mod d; its low half shifted up is (c2 mod d)·2^32
  have hq2d : C2 / d.toNat * d.toNat ≤ C2 := Nat.div_mul_le_self _ _
  have hC2m := Nat.div_add_mod' C2 d.toNat
  have ex : (h - c2 / d * d).toNat = A3 / d.toNat * d.toNat * 2 ^ 32 + C2 % d.toNat := by
    rw [BitVec.toNat_sub, toNat_mul_of_lt (by rw [eq2]; omega), eq2]
    omega
  have exs : ((h - c2 / d * d) <<< (32 : Nat)).toNat = C2 % d.toNat * 2 ^ 32 := by
    rw [shl32_mod, ex]
    have hR2 : C2 % d.toNat < 2 ^ 32 := Nat.lt_of_lt_of_le (Nat.mod_lt _ hd0) (by omega)
    rw [Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hR2]
  -- c1, q1
  have ec1 : ((h - c2 / d * d) <<< (32 : Nat) ||| l >>> (32 : Nat)).toNat =
      C2 % d.toNat * 2 ^ 32 + l.toNat / 2 ^ 32 := by
    rw [bv_shl_or' _ _ (by rw [toNat_hi32]; omega), ex, toNat_hi32]
    have hR2 : C2 % d.toNat < 2 ^ 32 := Nat.lt_of_lt_of_le (Nat.mod_lt _ hd0) (by omega)
    rw [Nat.add_comm (A3 / d.toNat * d.toNat * 2 ^ 32), Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hR2]
  generalize hC1 : C2 % d.toNat * 2 ^ 32 + l.toNat / 2 ^ 32 = C1 at ec1
  generalize (h - c2 / d * d) <<< (32 : Nat) ||| l >>> (32 : Nat) = c1 at *
  have hR2lt : C2 % d.toNat < d.toNat := Nat.mod_lt _ hd0
  have hC1lt : C1 < d.toNat * 2 ^ 32 := by
    rw [← hC1]; have := Nat.mul_le_mul_right (2 ^ 32) (Nat.succ_le_of_lt hR2lt)
    rw [Nat.succ_mul] at this; omega
  have eq1 : (c1 / d).toNat = C1 / d.toNat := by rw [BitVec.toNat_udiv, ec1]
  have hq1 : C1 / d.toNat < 2 ^ 32 := by rw [Nat.div_lt_iff_lt_mul hd0, Nat.mul_comm]; exact hC1lt
  have hC1m := Nat.div_add_mod' C1 d.toNat
  have hq1d : C1 / d.toNat * d.toNat ≤ C1 := Nat.div_mul_le_self _ _
  -- y = (l >> 32) - q1·d: its low half is c1 mod d
  have ey : ((l >>> (32 : Nat) - c1 / d * d) <<< (32 : Nat)).toNat = C1 % d.toNat * 2 ^ 32 := by
    rw [shl32_mod, BitVec.toNat_sub, toNat_mul_of_lt (by rw [eq1]; omega), eq1, toNat_hi32]
    have hR1 : C1 % d.toNat < 2 ^ 32 := Nat.lt_of_lt_of_le (Nat.mod_lt _ hd0) (by omega)
    have e1 : 2 ^ 64 - C1 / d.toNat * d.toNat + l.toNat / 2 ^ 32 =
        (2 ^ 32 - C2 % d.toNat) * 2 ^ 32 + C1 % d.toNat := by
      have : (2 ^ 32 - C2 % d.toNat) * 2 ^ 32 = 2 ^ 64 - C2 % d.toNat * 2 ^ 32 := by
        rw [Nat.sub_mul]
      omega
    rw [e1, Nat.mod_mod_of_dvd _ (by decide : 2 ^ 32 ∣ 2 ^ 64), Nat.add_comm,
      Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hR1]
  have ec0 : ((l >>> (32 : Nat) - c1 / d * d) <<< (32 : Nat) ||| l <<< (32 : Nat) >>> (32 : Nat)).toNat =
      C1 % d.toNat * 2 ^ 32 + l.toNat % 2 ^ 32 := by
    rw [bv_shl_or' _ _ (by rw [toNat_lo32]; omega), toNat_lo32]
    rw [← shl32_mod, ey]
  generalize hC0 : C1 % d.toNat * 2 ^ 32 + l.toNat % 2 ^ 32 = C0 at ec0
  generalize (l >>> (32 : Nat) - c1 / d * d) <<< (32 : Nat) ||| l <<< (32 : Nat) >>> (32 : Nat) = c0 at *
  have hR1lt : C1 % d.toNat < d.toNat := Nat.mod_lt _ hd0
  have hC0lt : C0 < d.toNat * 2 ^ 32 := by
    rw [← hC0]; have := Nat.mul_le_mul_right (2 ^ 32) (Nat.succ_le_of_lt hR1lt)
    rw [Nat.succ_mul] at this; omega
  have eq0 : (c0 / d).toNat = C0 / d.toNat := by rw [BitVec.toNat_udiv, ec0]
  have hq0 : C0 / d.toNat < 2 ^ 32 := by rw [Nat.div_lt_iff_lt_mul hd0, Nat.mul_comm]; exact hC0lt
  have hq3 : A3 / d.toNat < 2 ^ 32 := Nat.lt_of_le_of_lt (Nat.div_le_self _ _) hA3lt
  -- `q1 >> 32 = 0`: the high word is `q3 << 32 | q2`.
  have hz : (c1 / d) >>> (32 : Nat) = 0#64 := by
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_ushiftRight, eq1, Nat.shiftRight_eq_div_pow]
    simp only [BitVec.toNat_ofNat, Nat.zero_mod]
    exact (Nat.div_eq_zero_iff_lt (Nat.two_pow_pos _)).mpr hq1
  rw [hz, BitVec.or_zero]
  apply BitVec.eq_of_toNat_eq
  rw [toNat_append_eq, bv_shl_or _ _ (by rw [eq3]; exact hq3) (by rw [eq2]; exact hq2),
    or_shl32 (by rw [eq0]; exact hq0) (by rw [eq1]; exact hq1), eq3, eq2, eq1, eq0,
    BitVec.toNat_udiv, toNat_append_eq, hD]
  -- Long division of `h:l` by `d` in base `2^32`.
  have eH : A3 * 2 ^ 32 + h.toNat % 2 ^ 32 = h.toNat := by rw [← hA3]; exact Nat.div_add_mod' _ _
  have eN := split_hl h.toNat l.toNat
  have hHd : h.toNat / d.toNat = A3 / d.toNat * 2 ^ 32 + C2 / d.toNat := by
    rw [← hC2, ← Builtins.Div64.div_add_mul_div _ _ _ _ hd0, eH]
  have hHm : h.toNat % d.toNat = C2 % d.toNat := by
    rw [← hC2, ← Builtins.Div64.mod_add_mul_mod, eH]
  rw [eN, Builtins.Div64.div_add_mul_div _ _ _ _ hd0, Builtins.Div64.div_add_mul_div _ _ _ _ hd0,
    Builtins.Div64.mod_add_mul_mod, hHd, hHm, hC1, hC0]
  exact asm_eq _ _ _ _

/-- The remainder of `h:l` by `0 < d < 2^32`, as the bytecode computes it: four
32-bit digits, each step's remainder shifted into the next (exact, the remainders are
below `2^32`). -/
theorem mod_small_core (h l d : BitVec 64) (hd0 : 0 < d.toNat) (hd : d.toNat < 2 ^ 32) :
    0#64 ++ ((((((h >>> (32 : Nat) % (d <<< (32 : Nat) >>> (32 : Nat))) <<< (32 : Nat) |||
        h <<< (32 : Nat) >>> (32 : Nat)) % d) <<< (32 : Nat) ||| l >>> (32 : Nat)) % d) <<< (32 : Nat) |||
        l <<< (32 : Nat) >>> (32 : Nat)) % d =
      (h ++ l) % (0#64 ++ d) := by
  rw [lo32_bv hd]
  have hH := h.isLt
  have hL := l.isLt
  have hD : (0#64 ++ d).toNat = d.toNat := by rw [toNat_append_eq]; simp
  have hlt : ∀ x : BitVec 64, (x % d).toNat < 2 ^ 32 := fun x => by
    rw [BitVec.toNat_umod]; exact Nat.lt_of_lt_of_le (Nat.mod_lt _ hd0) (by omega)
  apply BitVec.eq_of_toNat_eq
  rw [toNat_append_eq, BitVec.toNat_umod, BitVec.toNat_umod, toNat_append_eq, hD]
  simp only [BitVec.toNat_ofNat, Nat.zero_mod, Nat.zero_mul, Nat.zero_add]
  rw [bv_shl_or _ _ (hlt _) (by rw [Mul64.toNat_lo32]; omega), BitVec.toNat_umod,
    bv_shl_or _ _ (hlt _) (by rw [Mul64.toNat_hi32]; omega), BitVec.toNat_umod,
    bv_shl_or _ _ (hlt _) (by rw [Mul64.toNat_lo32]; omega), BitVec.toNat_umod, Mul64.toNat_lo32, Mul64.toNat_hi32,
    Mul64.toNat_lo32, Mul64.toNat_hi32]
  try simp only [Nat.mod_mod]
  rw [split_hl h.toNat l.toNat]
  have eH : h.toNat = h.toNat / 2 ^ 32 * 2 ^ 32 + h.toNat % 2 ^ 32 := (Nat.div_add_mod' _ _).symm
  generalize h.toNat / 2 ^ 32 = A, h.toNat % 2 ^ 32 = B, l.toNat / 2 ^ 32 = C, l.toNat % 2 ^ 32 = E,
    d.toNat = D at *
  rw [eH]
  rw [Builtins.Div64.mod_add_mul_mod ((A * 2 ^ 32 + B) * 2 ^ 32 + C) E D,
    Builtins.Div64.mod_add_mul_mod (A * 2 ^ 32 + B) C D, Builtins.Div64.mod_add_mul_mod A B D]

/-! ## The posts -/

/-- The 128-bit quotient of the entry operands, from its defining bounds in `Nat`
(`BitVec` division by zero is 0, which `Nv / 0 = 0` matches). -/
theorem udiv_post (s0 : State) {qh ql : BitVec 64}
    (h : qh.toNat * 2 ^ 64 + ql.toNat = Nv s0 / Dv s0) :
    qh ++ ql = (s0.regs 2 ++ s0.regs 1) / (s0.regs 4 ++ s0.regs 3) := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_udiv, Mul64.toNat_append_eq, Mul64.toNat_append_eq, Mul64.toNat_append_eq]
  exact h

/-- The 128-bit remainder of the entry operands, from `Nat`. -/
theorem umod_post (s0 : State) {rh rl : BitVec 64}
    (h : rh.toNat * 2 ^ 64 + rl.toNat = Nv s0 % Dv s0) :
    rh ++ rl = (s0.regs 2 ++ s0.regs 1) % (s0.regs 4 ++ s0.regs 3) := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_umod, Mul64.toNat_append_eq, Mul64.toNat_append_eq, Mul64.toNat_append_eq]
  exact h


theorem udiv_post0 (s0 : State) (h : Nv s0 / Dv s0 = 0) :
    0#128 = (s0.regs 2 ++ s0.regs 1) / (s0.regs 4 ++ s0.regs 3) := by
  have := udiv_post (qh := 0#64) (ql := 0#64) s0 (by simp [h])
  rw [← this]; rfl

theorem udiv_post1 (s0 : State) (h1 : Dv s0 ≤ Nv s0) (h2 : Nv s0 < 2 * Dv s0) :
    1#128 = (s0.regs 2 ++ s0.regs 1) / (s0.regs 4 ++ s0.regs 3) := by
  have hq : Nv s0 / Dv s0 = 1 := Builtins.Div64.div_eq_of_bounds (by omega) (by omega)
  have := udiv_post (qh := 0#64) (ql := 1#64) s0 (by simp [hq])
  rw [← this]; rfl

/-- `udiv_post` from the bounds `q·D ≤ N < q·D + D`, with `q·D` named `P`. -/
theorem udiv_post_of (s0 : State) {qh ql : BitVec 64} (P : Nat)
    (hP : P = (qh.toNat * 2 ^ 64 + ql.toNat) * Dv s0) (h1 : P ≤ Nv s0) (h2 : Nv s0 < P + Dv s0) :
    qh ++ ql = (s0.regs 2 ++ s0.regs 1) / (s0.regs 4 ++ s0.regs 3) := by
  apply udiv_post
  subst hP
  exact (Builtins.Div64.div_eq_of_bounds h1 h2).symm


/-! ## Remainder posts -/

/-- A 128-bit value `h:l` in `Nat`, kept folded in invariants so that `simp` does not
expand the word subtractions it is applied to. -/
def R128 (h l : BitVec 64) : Nat := h.toNat * 2 ^ 64 + l.toNat

theorem R128_sub {nh nl ph pl b : BitVec 64} (hB : BorrowOf b nl pl) (hle : R128 ph pl ≤ R128 nh nl) :
    R128 (nh - ph - b) (nl - pl) = R128 nh nl - R128 ph pl := rem128 hB hle

theorem R128_sub0 {nh nl ph pl : BitVec 64} (hB : BorrowOf 0#64 nl pl) (hle : R128 ph pl ≤ R128 nh nl) :
    R128 (nh - ph) (nl - pl) = R128 nh nl - R128 ph pl := by
  have := R128_sub hB hle; rwa [BitVec.sub_zero] at this

theorem R128_lt (h l : BitVec 64) : R128 h l < 2 ^ 128 := by
  unfold R128; have := h.isLt; have := l.isLt; omega

theorem R128_nv (s0 : State) : R128 (s0.regs 2) (s0.regs 1) = Nv s0 := rfl
theorem R128_dv (s0 : State) : R128 (s0.regs 4) (s0.regs 3) = Dv s0 := rfl

theorem R128_ge_of {a b dh dl : BitVec 64} (h : dh.toNat < a.toNat ∨ (a = dh ∧ dl.toNat ≤ b.toNat)) :
    R128 dh dl ≤ R128 a b := by
  unfold R128; have := a.isLt; have := b.isLt; have := dh.isLt; have := dl.isLt
  rcases h with h | ⟨rfl, h⟩ <;> omega

theorem R128_lt_of {a b dh dl : BitVec 64} (h : a.toNat < dh.toNat ∨ (a = dh ∧ b.toNat < dl.toNat)) :
    R128 a b < R128 dh dl := by
  unfold R128; have := a.isLt; have := b.isLt; have := dh.isLt; have := dl.isLt
  rcases h with h | ⟨rfl, h⟩ <;> omega

theorem R128_lt_of2 {a b dh dl : BitVec 64} (h1 : a.toNat ≤ dh.toNat) (h2 : b.toNat < dl.toNat) :
    R128 a b < R128 dh dl := by
  unfold R128; have := a.isLt; have := b.isLt; have := dh.isLt; have := dl.isLt
  have : a.toNat * 2 ^ 64 ≤ dh.toNat * 2 ^ 64 := Nat.mul_le_mul_right _ h1
  omega

theorem bv_lt_of_le_ne {a b : BitVec 64} (h1 : a ≤ b) (h2 : ¬ a = b) : a.toNat < b.toNat := by
  have := BitVec.le_def.mp h1
  have : a.toNat ≠ b.toNat := fun h => h2 (BitVec.eq_of_toNat_eq h)
  omega

/-- `R / D ≤ k` from `R < (k + 1)·D`. -/
theorem div_le_of_lt_mul {R D k : Nat} (h : R < (k + 1) * D) : R / D ≤ k := by
  have hD : 0 < D := by rcases Nat.eq_zero_or_pos D with h0 | h0 <;> simp_all
  exact Nat.le_of_lt_succ ((Nat.div_lt_iff_lt_mul hD).mpr h)

/-- `(N - P) mod D = N mod D` for a multiple `P ≤ N` of `D`. -/
theorem sub_mod_of_dvd {N P D : Nat} (hPD : P % D = 0) (hle : P ≤ N) : (N - P) % D = N % D := by
  obtain ⟨R, rfl⟩ : ∃ R, N = P + R := ⟨N - P, by omega⟩
  rw [Nat.add_sub_cancel_left, Nat.add_mod, hPD, Nat.zero_add, Nat.mod_mod]



/-- `N mod D = N - P` for a multiple `P ≤ N` of `D` with `N - P < D`. -/
theorem mod_of_rem {N P D : Nat} (hPD : P % D = 0) (hle : P ≤ N) (hR : N - P < D) :
    N % D = N - P := by
  obtain ⟨R, rfl⟩ : ∃ R, N = P + R := ⟨N - P, by omega⟩
  rw [Nat.add_sub_cancel_left] at *
  rw [Nat.add_mod, hPD, Nat.zero_add, Nat.mod_mod, Nat.mod_eq_of_lt hR]

/-- `N < q·D + (c + 1)·D` from `N / D ≤ q + c`. -/
theorem lt_of_div_le {N D q c : Nat} (hD : 0 < D) (h : N / D ≤ q + c) : N < q * D + (c + 1) * D := by
  have h1 := Nat.lt_mul_div_succ N hD
  have h2 : D * (N / D + 1) ≤ D * (q + c + 1) := Nat.mul_le_mul_left _ (by omega)
  have : D * (q + c + 1) = q * D + (c + 1) * D := by
    rw [Nat.mul_comm D, Nat.add_mul, Nat.add_mul, Nat.add_mul]; omega
  omega

theorem borrow_one {lo p : BitVec 64} (h : lo.toNat < p.toNat) : BorrowOf 1#64 lo p := by
  have := p.isLt; unfold BorrowOf; simp only [BitVec.toNat_ofNat]; omega

theorem borrow_zero {lo p : BitVec 64} (h : p.toNat ≤ lo.toNat) : BorrowOf 0#64 lo p := by
  have := lo.isLt; unfold BorrowOf; simp only [BitVec.toNat_ofNat, Nat.zero_mod]; omega

/-- The remainder from one 128-bit subtraction `n - P` (`P` a multiple of `d`, `n - P < d`). -/
theorem umod_post_rem (s0 : State) {ph pl b : BitVec 64} (hB : BorrowOf b (s0.regs 1) pl)
    (hPD : R128 ph pl % Dv s0 = 0) (hle : R128 ph pl ≤ Nv s0) (hlt : Nv s0 < R128 ph pl + Dv s0) :
    s0.regs 2 - ph - b ++ (s0.regs 1 - pl) = (s0.regs 2 ++ s0.regs 1) % (s0.regs 4 ++ s0.regs 3) := by
  apply umod_post
  have hR := rem128 (nh := s0.regs 2) (ph := ph) hB hle
  rw [hR]
  exact (mod_of_rem hPD hle (by unfold R128 at *; omega)).symm

/-- The remainder from `n - P - d` (`P` a multiple of `d`, `d ≤ n - P < 2·d`). -/
theorem umod_post_rem2 (s0 : State) {ph pl b b2 : BitVec 64} (hB : BorrowOf b (s0.regs 1) pl)
    (hB2 : BorrowOf b2 (s0.regs 1 - pl) (s0.regs 3))
    (hPD : R128 ph pl % Dv s0 = 0) (hle : R128 ph pl + Dv s0 ≤ Nv s0)
    (hlt : Nv s0 < R128 ph pl + 2 * Dv s0) :
    s0.regs 2 - ph - b - s0.regs 4 - b2 ++ (s0.regs 1 - pl - s0.regs 3) =
      (s0.regs 2 ++ s0.regs 1) % (s0.regs 4 ++ s0.regs 3) := by
  apply umod_post
  have hR := R128_sub (nh := s0.regs 2) (ph := ph) hB (by rw [R128_nv]; omega)
  have hR2 := R128_sub (nh := s0.regs 2 - ph - b) (ph := s0.regs 4) hB2
    (by rw [hR, R128_dv, R128_nv]; omega)
  have e : (s0.regs 2 - ph - b - s0.regs 4 - b2).toNat * 2 ^ 64 + (s0.regs 1 - pl - s0.regs 3).toNat =
      R128 (s0.regs 2 - ph - b - s0.regs 4 - b2) (s0.regs 1 - pl - s0.regs 3) := rfl
  rw [e, hR2, hR, R128_dv, R128_nv]
  have hPD' : (R128 ph pl + Dv s0) % Dv s0 = 0 := by rw [Nat.add_mod_right, hPD]
  have := mod_of_rem hPD' hle (by omega)
  omega

theorem umod_post_rem0 (s0 : State) {ph pl : BitVec 64} (hB : BorrowOf 0#64 (s0.regs 1) pl)
    (hPD : R128 ph pl % Dv s0 = 0) (hle : R128 ph pl ≤ Nv s0) (hlt : Nv s0 < R128 ph pl + Dv s0) :
    s0.regs 2 - ph ++ (s0.regs 1 - pl) = (s0.regs 2 ++ s0.regs 1) % (s0.regs 4 ++ s0.regs 3) := by
  have := umod_post_rem s0 hB hPD hle hlt
  rwa [BitVec.sub_zero] at this

theorem umod_post_rem2_0 (s0 : State) {ph pl b2 : BitVec 64} (hB : BorrowOf 0#64 (s0.regs 1) pl)
    (hB2 : BorrowOf b2 (s0.regs 1 - pl) (s0.regs 3))
    (hPD : R128 ph pl % Dv s0 = 0) (hle : R128 ph pl + Dv s0 ≤ Nv s0)
    (hlt : Nv s0 < R128 ph pl + 2 * Dv s0) :
    s0.regs 2 - ph - s0.regs 4 - b2 ++ (s0.regs 1 - pl - s0.regs 3) =
      (s0.regs 2 ++ s0.regs 1) % (s0.regs 4 ++ s0.regs 3) := by
  have := umod_post_rem2 s0 hB hB2 hPD hle hlt
  rwa [BitVec.sub_zero] at this

theorem umod_post_rem2_00 (s0 : State) {ph pl : BitVec 64} (hB : BorrowOf 0#64 (s0.regs 1) pl)
    (hB2 : BorrowOf 0#64 (s0.regs 1 - pl) (s0.regs 3))
    (hPD : R128 ph pl % Dv s0 = 0) (hle : R128 ph pl + Dv s0 ≤ Nv s0)
    (hlt : Nv s0 < R128 ph pl + 2 * Dv s0) :
    s0.regs 2 - ph - s0.regs 4 ++ (s0.regs 1 - pl - s0.regs 3) =
      (s0.regs 2 ++ s0.regs 1) % (s0.regs 4 ++ s0.regs 3) := by
  have := umod_post_rem2 s0 hB hB2 hPD hle hlt
  rwa [BitVec.sub_zero, BitVec.sub_zero] at this

theorem umod_post_rem2_10 (s0 : State) {ph pl : BitVec 64} (hB : BorrowOf 1#64 (s0.regs 1) pl)
    (hB2 : BorrowOf 0#64 (s0.regs 1 - pl) (s0.regs 3))
    (hPD : R128 ph pl % Dv s0 = 0) (hle : R128 ph pl + Dv s0 ≤ Nv s0)
    (hlt : Nv s0 < R128 ph pl + 2 * Dv s0) :
    s0.regs 2 - ph - 1#64 - s0.regs 4 ++ (s0.regs 1 - pl - s0.regs 3) =
      (s0.regs 2 ++ s0.regs 1) % (s0.regs 4 ++ s0.regs 3) := by
  have := umod_post_rem2 s0 hB hB2 hPD hle hlt
  rwa [BitVec.sub_zero] at this

/-- The remainder of the `d ≥ 2^32` path: the last `divlu_norm` remainder
`(un21:un0) - q0·v` (exact although the shift wraps: it is below `v`), shifted back. -/
theorem du_mod_post (s0 : State) {u21 u0 q v sh : BitVec 64}
    (hq : q.toNat = (u21.toNat * 2 ^ 32 + u0.toNat) / v.toNat) (hv : 0 < v.toNat)
    (hut : u21.toNat < v.toNat) (hun : u0.toNat < 2 ^ 32) (hs : sh.toNat < 64)
    (hrem : Nv s0 % Dv s0 * 2 ^ sh.toNat = (u21.toNat * 4294967296 + u0.toNat) % v.toNat) :
    0#64 ++ ((u21 <<< 32 ||| u0) - q * v) >>> (sh.toNat % 64) =
      (s0.regs 2 ++ s0.regs 1) % (s0.regs 4 ++ s0.regs 3) := by
  apply umod_post
  have e := un21_eq hq hv hut hun v.isLt
  rw [BitVec.toNat_ushiftRight, BitVec.toNat_sub, BitVec.toNat_or, BitVec.toNat_shiftLeft,
    BitVec.toNat_mul, Nat.mod_eq_of_lt hs, Nat.shiftRight_eq_div_pow]
  simp only [BitVec.toNat_ofNat, Nat.zero_mod, Nat.zero_mul, Nat.zero_add, Nat.reducePow]
  rw [e, show (u21.toNat * 2 ^ 32 + u0.toNat) = (u21.toNat * 4294967296 + u0.toNat) by rfl, ← hrem,
    Nat.mul_div_cancel _ (Nat.two_pow_pos _)]

/-- `-(r - 1)` as a word: one more than `-r` (no wrap). -/
theorem negstep (r : BitVec 64)
    (h : (18446744073709551616 - r.toNat) % 18446744073709551616 + 1 < 18446744073709551616) :
    (-(r + 18446744073709551615#64)).toNat = (18446744073709551616 - r.toNat) % 18446744073709551616 + 1 := by
  rw [BitVec.toNat_neg, BitVec.toNat_add, BitVec.toNat_ofNat]
  exact qstep _ r.isLt h

/-- A quotient below `2^64` (high word 0), from its bounds. -/
theorem udiv_post_q (s0 : State) (q : BitVec 64) {Q : Nat} (hq : q.toNat = Q)
    (h1 : Q * Dv s0 ≤ Nv s0) (h2 : Nv s0 < Q * Dv s0 + Dv s0) :
    0#64 ++ q = (s0.regs 2 ++ s0.regs 1) / (s0.regs 4 ++ s0.regs 3) :=
  udiv_post_of s0 (Q * Dv s0) (by rw [← hq]; simp) h1 h2

/-- `N / D = q + R / D` when `N = q·D + R`. -/
theorem div_split {N D q R : Nat} (hD : 0 < D) (h : N = q * D + R) : N / D = q + R / D := by
  rw [h, Nat.add_comm, Nat.add_mul_div_right _ _ hD, Nat.add_comm]

/-! ## Shift amounts

The bytecode masks a shift count to 32 bits (`lsh 32; rsh 32`) before shifting by it,
and the ALU takes it `% 64`; `vcgen_exec` leaves these as `Nat` expressions. -/

theorem sh_lo32 {x : Nat} (h : x < 2 ^ 32) : (x <<< 32 % 18446744073709551616) >>> 32 = x := by
  rw [Nat.shiftLeft_eq, Nat.shiftRight_eq_div_pow]; omega

theorem sh_lo32_mod {x : Nat} (h : x < 64) :
    (x <<< 32 % 18446744073709551616) >>> 32 % 64 = x := by
  rw [Nat.shiftLeft_eq, Nat.shiftRight_eq_div_pow]; omega

/-- `(64 - x)` masked to 32 bits, `% 64`. -/
theorem sh_sub_lo32_mod {x c : Nat} (h0 : 0 < x) (h : x < 64) (hc : x ≤ c) (hc' : c - x < 64) (_hc64 : c < 2 ^ 32) :
    (((18446744073709551616 - x + c) % 18446744073709551616) <<< 32 % 18446744073709551616) >>> 32 % 64 =
      c - x := by
  rw [Nat.shiftLeft_eq, Nat.shiftRight_eq_div_pow]; omega

/-- `Nv s0 / 2^64` is the dividend's high word (and likewise `Dv`). -/
theorem Nv_div (s0 : State) : Nv s0 / 2 ^ 64 = (s0.regs 2).toNat := by
  unfold Nv; have := (s0.regs 1).isLt; omega

theorem Dv_div (s0 : State) : Dv s0 / 2 ^ 64 = (s0.regs 4).toNat := by
  unfold Dv; have := (s0.regs 3).isLt; omega

theorem Dv_pos {s0 : State} (h : ¬ s0.regs 4 = 0#64) : 0 < Dv s0 := by
  have : (s0.regs 4).toNat ≠ 0 := fun h' => h (BitVec.eq_of_toNat_eq (by simpa using h'))
  unfold Dv; have : 2 ^ 64 ≤ (s0.regs 4).toNat * 2 ^ 64 := Nat.le_mul_of_pos_left _ (by omega)
  omega

/-- `D / 2^(64 - k) ≥ d_hi · 2^k`. -/
theorem Dv_div_ge (s0 : State) {k : Nat} (hk : k ≤ 64) :
    (s0.regs 4).toNat * 2 ^ k ≤ Dv s0 / 2 ^ (64 - k) := by
  rw [Nat.le_div_iff_mul_le (Nat.two_pow_pos _), Nat.mul_assoc, ← Nat.pow_add,
    show k + (64 - k) = 64 by omega]
  unfold Dv; omega

/-! ## CU classes of the entry state

The tight CU bounds (`Udivti3/Annot.lean`, `Umodti3/Annot.lean`) charge a path by a few
facts about the operands that the bytecode tests along the way. The variants name them
on the entry state `s0`; the lemmas below are what rules out the costlier combinations.

* `Lo`: `n_lo < d_lo`. The entry's `jge` on the low words falls through (1 CU more in
  `__udivti3`, 3 in `__umodti3`). A final correction that finds `r_hi = d_hi` and
  `r_lo ≥ d_lo` with no borrow from `n_lo - p_lo` (its costliest exit) needs `¬ Lo`
  (`not_lo_of_nb`).
* `Close`: `n_hi - d_hi ≤ d_hi + 1`, the close-operands test runs (about 10 CUs at the
  entry). Then the quotient is at most 3 (`close_div_le`) and the 64-bit quotient path is
  not taken (`q64_not_close`).
* `Hi`: `d_hi < 2^31`, so `clz(d_hi) ≥ 33` (`norm_hi`): the only divisors of the
  64-bit quotient path, whose `clz` skips its first level. -/

/-- `n_lo < d_lo`. -/
def Lo (s0 : State) : Prop := s0.regs 1 < s0.regs 3

/-- The close-operands test runs: not `d_hi + 1 < n_hi - d_hi` (the bytecode's test). -/
def Close (s0 : State) : Prop := ¬ s0.regs 4 + 1#64 < s0.regs 2 - s0.regs 4

/-- `d_hi < 2^31`. -/
def Hi (s0 : State) : Prop := (s0.regs 4).toNat < 2 ^ 31

instance (s0 : State) : Decidable (Lo s0) := inferInstanceAs (Decidable (_ < _))
instance (s0 : State) : Decidable (Close s0) := inferInstanceAs (Decidable (¬ _))
instance (s0 : State) : Decidable (Hi s0) := inferInstanceAs (Decidable (_ < _))

/-- Close operands: `n < 4·d`, so the quotient is at most 3. -/
theorem close_div_le {s0 : State} (hc : Close s0) (h4 : ¬ s0.regs 4 = 0#64) :
    Nv s0 / Dv s0 ≤ 3 := by
  have hD := Dv_ge64 h4
  have h4' : (s0.regs 4).toNat ≠ 0 := fun h => h4 (BitVec.eq_of_toNat_eq (by simpa using h))
  unfold Close at hc
  simp only [BitVec.not_lt, BitVec.le_def, Sbpf.toNat_add', Sbpf.toNat_sub',
    BitVec.toNat_ofNat, Nat.reducePow, Nat.reduceMod] at hc
  have h1 := (s0.regs 1).isLt
  have h4l := (s0.regs 4).isLt
  have h2 := (s0.regs 2).isLt
  have h3 := (s0.regs 3).isLt
  have hlt : Nv s0 < 4 * Dv s0 := by unfold Nv Dv; omega
  have := (Nat.div_lt_iff_lt_mul (by omega : 0 < Dv s0) (y := 4)).mpr hlt
  omega

/-- `clz(x) ≥ 33` exactly when `x < 2^31`. -/
theorem norm_hi {x : BitVec 64} {c : Nat} (hN : Norm x c) : 33 ≤ c ↔ x.toNat < 2 ^ 31 := by
  obtain ⟨hc, h1, h2⟩ := hN
  constructor
  · intro h
    have : x.toNat * 2 ^ 33 ≤ x.toNat * 2 ^ c :=
      Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by decide) h)
    omega
  · intro h
    refine Nat.le_of_not_lt fun h' => ?_
    have : x.toNat * 2 ^ c ≤ x.toNat * 2 ^ 32 :=
      Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by decide) (by omega))
    omega

/-- Close operands never take the 64-bit quotient path (`n_hi >> (96 - s) ≠ 0` with
`s = clz(d_hi) > 32`). -/
theorem q64_not_close {s0 : State} {c e : Nat} (hN : Norm (s0.regs 4) c) (hc : 32 < c)
    (hz : ¬ s0.regs 2 >>> e = 0#64) (he : e = 96 - c) :
    ¬ Close s0 := by
  intro hcl
  have hhi := (norm_hi hN).mp (by omega)
  have hc64 := hN.1
  unfold Close at hcl
  simp only [BitVec.not_lt, BitVec.le_def, Sbpf.toNat_add', Sbpf.toNat_sub',
    BitVec.toNat_ofNat, Nat.reducePow, Nat.reduceMod] at hcl
  have h2 := (s0.regs 2).isLt
  have h4l := (s0.regs 4).isLt
  have hn : (s0.regs 2).toNat < 2 ^ 33 := by omega
  apply hz
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow, BitVec.toNat_ofNat, Nat.zero_mod]
  apply Nat.div_eq_of_lt
  have : 2 ^ 33 ≤ 2 ^ e := Nat.pow_le_pow_right (by decide) (by omega)
  omega

/-- A remainder `R = N - Q·D` whose high word is `d_hi` is below `2·D`: one more
subtraction at most. -/
theorem div_le_of_hi {N D Q rh rl dh dl : Nat} (hD : D = dh * 2 ^ 64 + dl) (hdh : 0 < dh)
    (hrl : rl < 2 ^ 64) (hrh : rh = dh) (hN : N = Q * D + (rh * 2 ^ 64 + rl)) :
    N / D ≤ Q + 1 := by
  have hDp : 0 < D := by omega
  have hR : rh * 2 ^ 64 + rl < 2 * D := by subst hrh; omega
  have : N < (Q + 2) * D := by rw [Nat.add_mul]; omega
  have := (Nat.div_lt_iff_lt_mul hDp).mpr this
  omega

/-- A 128-bit value whose high word is `d_hi` is below `2·d`. -/
theorem R128_lt2 {s0 : State} {A B : BitVec 64} (h4 : ¬ s0.regs 4 = 0#64) (h : A = s0.regs 4) :
    R128 A B < 2 * Dv s0 := by
  subst h
  have h4' : (s0.regs 4).toNat ≠ 0 := fun h => h4 (BitVec.eq_of_toNat_eq (by simpa using h))
  have := B.isLt
  unfold R128 Dv
  omega

/-- The costliest exit of the final correction (`r_hi = d_hi`, `r_lo ≥ d_lo`, the low
words subtracted without a borrow) needs `n_lo ≥ d_lo`. -/
theorem not_lo_of_nb {s0 : State} {p : Nat} (hnb : p ≤ (s0.regs 1).toNat)
    (hr : (s0.regs 3).toNat ≤ (s0.regs 1).toNat - p) : ¬ Lo s0 := by
  unfold Lo; rw [BitVec.lt_def]; omega

/-- At least one more step: `D ≤ R`. -/
theorem one_le_div {R D : Nat} (h : D ≤ R) (hD : 0 < D) : 1 ≤ R / D :=
  (Nat.le_div_iff_mul_le hD).mpr (by omega)

/-- The cases `omega` needs of a quotient by a non-literal: `R / D ≤ k` or `(k + 1)·D ≤ R`. -/
theorem div_le_or (R D k : Nat) (hD : 0 < D) : R / D ≤ k ∨ (k + 1) * D ≤ R := by
  rcases Nat.lt_or_ge R ((k + 1) * D) with h | h
  · exact Or.inl (Nat.lt_succ_iff.mp ((Nat.div_lt_iff_lt_mul hD).mpr h))
  · exact Or.inr h

/-- `N / D ≤ Q + 1` unless `N ≥ Q·D + 2·D`. -/
theorem div_le_succ_or (N D Q : Nat) (hD : 0 < D) : N / D ≤ Q + 1 ∨ Q * D + 2 * D ≤ N := by
  rcases div_le_or N D (Q + 1) hD with h | h
  · exact Or.inl h
  · right; rw [Nat.add_mul, Nat.add_mul] at h; omega

/-- `(N - Q·D) / D = N / D - Q`. -/
theorem sub_mul_div' (N Q D : Nat) : (N - Q * D) / D = N / D - Q := by
  rw [Nat.mul_comm]; exact Nat.sub_mul_div N D Q

/-- The 33-bit path's correction loop: `b` CUs per correction left (`c ≥ 1`), `a` for the
last, and `k` more when two or more are left (the next-to-last may leave `r_hi = d_hi`,
which costs `k` more and leaves exactly one, `div_le_of_hi`). -/
def RCost (a b k c : Nat) : Nat := b * c + a + k * min 1 (c - 1)

/-- A CU potential, kept folded through the symbolic execution (`vcgen_exec` does not
unfold it), so that the variant inequalities stay recognizable (`cu_only`) and get
their own closers instead of the invariant clauses' heavier ones. -/
opaque cuvImpl : { f : Nat → Nat // ∀ n, f n = n } := ⟨id, fun _ => rfl⟩

/-- See above: the identity, behind an `opaque` so that not even the kernel unfolds it. -/
def cuv (n : Nat) : Nat := cuvImpl.1 n

theorem cuv_eq (n : Nat) : cuv n = n := cuvImpl.2 n

open Lean Elab Tactic in
/-- Run `t` on the goal if it is a variant inequality (mentions `cuv`), else do nothing. -/
elab "cu_only " t:tactic : tactic => do
  let ty ← instantiateMVars (← (← getMainGoal).getType)
  if (ty.find? (fun e => e.isConstOf ``cuv)).isSome then evalTactic t

open Lean Elab Tactic in
/-- Clear every hypothesis that nothing else depends on (newest first), so that `omega`
on a variant inequality does not read the path's large `BitVec` facts. -/
elab "clear_all" : tactic => withMainContext do
  let mut g ← getMainGoal
  for d in (← getLCtx).decls.toList.reverse do
    match d with
    | some d =>
      if d.isImplementationDetail then continue
      try g ← g.clear d.fvarId catch _ => pure ()
    | none => pure ()
  replaceMainGoal [g]

open Lean Elab Tactic in
/-- Fail on a variant inequality: `dsolve`'s `decide` would have the kernel unfold the
divisions inside it. -/
elab "not_cu" : tactic => do
  let ty ← instantiateMVars (← (← getMainGoal).getType)
  if (ty.find? (fun e => e.isConstOf ``cuv)).isSome then throwError "not_cu: a variant inequality"

/-- A `divlu_norm` correction loop's CUs: `a` for the final test, `b + k` per
correction, except that the second of two corrections (and the only one when
`rhat ≥ 2^31`) always ends the loop (`rhat + vn1 ≥ 2^32`), so it costs `k` less. `c` is the
corrections left (at most 2), `rhat < 2^32` the estimate's remainder. -/
def LCost (a b k c rhat : Nat) : Nat :=
  a + b * c + k * min (min 1 c) (c - min 1 c + (1 - rhat / 2 ^ 31))

/-! The obligations of a `divlu_norm` correction loop, on `LCost` (the digit estimate `q`,
the digit `d ≤ q ≤ d + 2`, the remainder estimate `r < 2^32`, `vn1 ≥ 2^31`). Stated
on the goals' own shape `x + (V' + t + K) ≤ V + t + K`, so that the scripts `apply` them
instead of running `omega` over a path's whole context. -/

/-- The final test fails: no correction left. -/
theorem lcost_exit {a b k c r x t K : Nat} (hx : x ≤ a) :
    x + (t + K) ≤ LCost a b k c r + t + K := by
  unfold LCost; omega

/-- A correction that ends the loop (`rhat ≥ 2^32` after it, or the last test). -/
theorem lcost_break {a b k q d r x t K : Nat} (hdq : d < q) (hx : x ≤ a + b) :
    x + (t + K) ≤ LCost a b k (q - d) r + t + K := by
  unfold LCost
  have : 1 ≤ q - d := by omega
  have : b ≤ b * (q - d) := Nat.le_mul_of_pos_right _ (by omega)
  omega

/-- A correction that loops back: `q - 1`, `rhat + vn1 < 2^32` (so `rhat < 2^31`
before and `rhat + vn1 ≥ 2^31` after). -/
theorem lcost_step {a b k q q' d r r' v x t K : Nat} (hdq : d < q) (hq : q ≤ d + 2)
    (hq' : q' = q - 1) (hr' : r' = r + v) (hv : 2 ^ 31 ≤ v) (hr : r + v ≤ 4294967295)
    (hx : x ≤ b + k) :
    x + (LCost a b k (q' - d) r' + t + K) ≤ LCost a b k (q - d) r + t + K := by
  subst hq' hr'
  unfold LCost
  have h1 : (r + v) / 2 ^ 31 = 1 := by
    rw [Nat.div_eq_iff (by decide)]; simp only [Nat.reducePow]; omega
  have h2 : r / 2 ^ 31 = 0 := Nat.div_eq_of_lt (by simp only [Nat.reducePow]; omega)
  rw [h1, h2]
  rcases (show q - d = 1 ∨ q - d = 2 by omega) with h | h
  · rw [show q - 1 - d = 0 by omega, h]; simp; omega
  · rw [show q - 1 - d = 1 by omega, h]; simp; omega

/-- Into the loop: at most two corrections. -/
theorem lcost_entry {a b k q d r x t K K' : Nat} (hq : q ≤ d + 2)
    (hx : x + a + 2 * b + k + K ≤ K') :
    x + (LCost a b k (q - d) r + t + K) ≤ t + K' := by
  unfold LCost
  have : q - d ≤ 2 := by omega
  have : min (min 1 (q - d)) (q - d - min 1 (q - d) + (1 - r / 2 ^ 31)) ≤ 1 := by omega
  have : k * min (min 1 (q - d)) (q - d - min 1 (q - d) + (1 - r / 2 ^ 31)) ≤ k := by
    have := Nat.mul_le_mul_left k this; simpa using this
  have : b * (q - d) ≤ b * 2 := Nat.mul_le_mul_left b (by omega)
  omega


/-! ## Tactics -/

open Lean Meta Elab Tactic in
/-- Close the goal if two hypotheses are `a < b` and `b ≤ a` (or `a ≤ b` and
`b < a`) on `BitVec`s, or `p` and `¬ p`. Path conditions of the two diamonds of one
`clz64` level have this form on the infeasible paths. -/
elab "bv_contra" : tactic => do
  let g ← getMainGoal
  g.withContext do
    let hyps := (← getLCtx).decls.toList.filterMap id |>.filter (!·.isImplementationDetail)
    let mut lts : Array (Expr × Expr × Expr) := #[]
    let mut les : Array (Expr × Expr × Expr) := #[]
    for h in hyps do
      let t ← instantiateMVars h.type
      match_expr t with
      | LT.lt _ _ a b => lts := lts.push (a, b, h.toExpr)
      | LE.le _ _ a b => les := les.push (a, b, h.toExpr)
      | _ => pure ()
    for (a, b, h1) in lts do
      for (c, d, h2) in les do
        if (← withReducible (isDefEq c b)) && (← withReducible (isDefEq d a)) then
          -- `h1 : a < b`, `h2 : b ≤ a`
          try
            let ne ← mkAppM ``Iff.mpr #[← mkAppOptM ``BitVec.not_lt #[none, a, b], h2]
            g.assign (← mkAbsurd (← g.getType) h1 ne)
            replaceMainGoal []
            return
          catch _ => pure ()
    throwError "bv_contra: no contradictory pair"

open Lean Elab Tactic in
/-- Run `t`, failing (with the state restored) on any error, runtime errors included
(`omega` can hit the recursion limit on goals with `2^64`-sized coefficients, which
`try`/`first` do not catch). -/
elab "safe " t:tactic : tactic => do
  let s ← saveState
  tryCatchRuntimeEx (evalTactic t) fun _ => do s.restore; throwError "safe: failed"

/-- `vcgen_split`, closing a path when a new hypothesis contradicts an older one. -/
macro "vsplit" : tactic => `(tactic|
  repeat' (first | (intro; try bv_contra) | (apply And.intro) | split))

/-- `BitVec` comparisons and arithmetic as `Nat` facts (for `omega`). -/
macro "bv_nat" : tactic => `(tactic|
  simp only [BitVec.lt_def, BitVec.le_def, ← BitVec.toNat_inj, BitVec.toNat_shiftLeft,
    BitVec.toNat_ushiftRight, Nat.shiftLeft_eq, Nat.shiftRight_eq_div_pow, BitVec.toNat_ofNat,
    Sbpf.toNat_add', Sbpf.toNat_sub', Sbpf.toNat_mul', BitVec.toNat_udiv, BitVec.toNat_umod,
    Nat.reducePow, Nat.reduceMod, Nat.reduceMul, Nat.reduceAdd] at *)

/-! ## Lemmas for the clz levels -/

/-- The last `clz64` level tests the top bit as a signed comparison with `-1`. -/
theorem slt_m1_true (x : BitVec 64) :
    (18446744073709551615#64).slt x = true ↔ x.toNat < 2 ^ 63 := by
  rw [BitVec.slt_iff_toInt_lt]
  simp only [BitVec.toInt, BitVec.toNat_ofNat]
  have := x.isLt
  constructor <;> intro h <;> split at * <;> omega

theorem slt_m1_false (x : BitVec 64) :
    (18446744073709551615#64).slt x = false ↔ 2 ^ 63 ≤ x.toNat := by
  rw [← Bool.not_eq_true, slt_m1_true]; omega

/-- A count that is a multiple of 8 takes the `| 4` of the next level as a sum. -/
theorem or4_of_mod8 {c : Nat} (h : c % 8 = 0) : c ||| 4 = c + 4 := by
  have e : c = c / 8 * 2 ^ 3 := by omega
  rw [e, ← Nat.shiftLeft_eq, ← Nat.shiftLeft_add_eq_or_of_lt (by decide : 4 < 2 ^ 3)]

theorem or42_of_mod8 {c : Nat} (h : c % 8 = 0) : c + 4 ||| 2 = c + 6 := by
  have e : c + 4 = (c / 8 * 2 + 1) * 2 ^ 2 := by omega
  rw [e, ← Nat.shiftLeft_eq, ← Nat.shiftLeft_add_eq_or_of_lt (by decide : 2 < 2 ^ 2), Nat.shiftLeft_eq]
  omega

theorem or2_of_mod8 {c : Nat} (h : c % 8 = 0) : c ||| 2 = c + 2 := by
  have e : c = c / 4 * 2 ^ 2 := by omega
  rw [e, ← Nat.shiftLeft_eq, ← Nat.shiftLeft_add_eq_or_of_lt (by decide : 2 < 2 ^ 2)]

theorem pow_split {x c v : Nat} (d : Nat) (hv : v = x * 2 ^ c) : x * 2 ^ (c + d) = v * 2 ^ d := by
  rw [hv, Nat.pow_add, Nat.mul_assoc]

/-- A `Norm` clause at the end of `clz64`: the count is `c` (from `ClzMid`) plus the
literal increments of the last three levels, the shifted value `v`'s path conditions
are in context. -/
macro "clz_tail" : tactic => `(tactic| (
  obtain ⟨h8, h64, hv, h56⟩ := ‹ClzMid _ _ _›
  try simp only [or4_of_mod8 h8] at ⊢
  try simp only [or42_of_mod8 h8, or2_of_mod8 h8] at ⊢
  rw [Nat.mod_eq_of_lt (by omega)]
  first
    | omega
    | (try simp only [Nat.add_assoc, Nat.reduceAdd]
       first | rw [pow_split _ hv] | rw [← hv]
       try simp only [slt_m1_true, slt_m1_false] at *
       bv_nat
       omega)))

/-- An 8-byte stack access inside the v3 stack region. -/
macro "acc_tac" : tactic => `(tactic| (
  rw [‹Sbpf.State.regions _ = Sbpf.v3Regions _›, Sbpf.accOk_v3Regions]
  simp only [Sbpf.toNat_add', BitVec.toNat_ofNat, Nat.reducePow, Nat.reduceMod]
  omega))


open Lean Meta Elab Tactic in
/-- Rewrite with every hypothesis `x.regs k = e` or `readLE m a n = e` (the register
and stack-slot clauses of an invariant), in the goal and the other hypotheses; not
with an equation between two registers or slots of the same state (a path
condition), and not with a fact about the entry state `s0`. -/
elab "regs_subst" : tactic => withMainContext do
  let mut names : Array Name := #[]
  let mut i := 0
  for d in (← getLCtx) do
    if d.isImplementationDetail then continue
    let t ← instantiateMVars d.type
    let some (_, l, r) := t.eq? | continue
    -- The state a register or slot read belongs to.
    let stateOf (e : Expr) : Option Expr :=
      if e.isAppOfArity ``Sbpf.State.regs 2 then some e.appFn!.appArg!
      else if e.isAppOfArity ``Sbpf.readLE 3 then
        let m := e.appFn!.appFn!.appArg!
        if m.isAppOfArity ``Sbpf.State.mem 1 then some m.appArg! else none
      else none
    -- A path condition `x.regs i = x.regs j` (same state) is not a definition: skip it.
    let pathCond := match stateOf l, stateOf r with
      | some a, some b => a == b
      | _, _ => false
    -- Facts about the entry state `s0` (e.g. `s0.regs 4 = 0`) stay: lemmas need them.
    let mut isEntry := false
    if let some (.fvar id) := stateOf l then
      isEntry := (← id.getDecl).userName == `s0
    if (stateOf l).isSome && !pathCond && !isEntry then
      let n := Name.mkSimple s!"hR{i}"
      i := i + 1
      let g ← getMainGoal
      let g' ← g.rename d.fvarId n
      replaceMainGoal [g']
      names := names.push n
  if names.isEmpty then return
  for n in names do
    evalTactic (← `(tactic| try simp only [$(mkIdent n):ident] at *))


open Lean Meta in
/-- The arguments `x` of the `BitVec.toNat x` subterms of `e`. -/
partial def collectToNat (e : Expr) (acc : Array Expr) : Array Expr :=
  let acc := if e.isAppOfArity ``BitVec.toNat 2 && !e.appArg!.hasLooseBVars &&
      !acc.contains e.appArg! then acc.push e.appArg! else acc
  match e with
  | .app f a => collectToNat a (collectToNat f acc)
  | .lam _ t b _ => collectToNat b (collectToNat t acc)
  | .forallE _ t b _ => collectToNat b (collectToNat t acc)
  | .letE _ t v b _ => collectToNat b (collectToNat v (collectToNat t acc))
  | .mdata _ b => collectToNat b acc
  | .proj _ _ b => collectToNat b acc
  | _ => acc

open Lean Meta Elab Tactic in
/-- Add `x.toNat < 2^64` for every `x.toNat` (`x : BitVec 64`) in the goal or a
hypothesis: `omega` and `grind` do not know these bounds. -/
elab "add_bounds" : tactic => withMainContext do
  let mut xs : Array Expr := collectToNat (← instantiateMVars (← getMainTarget)) #[]
  for d in (← getLCtx) do
    if !d.isImplementationDetail then xs := collectToNat (← instantiateMVars d.type) xs
  let bv64 := mkApp (mkConst ``BitVec) (mkNatLit 64)
  let mut g ← getMainGoal
  for x in xs do
    unless (← withReducible (isDefEq (← inferType x) bv64)) do continue
    let pf ← mkAppM ``BitVec.isLt #[x]
    g ← g.assert `hb64 (← inferType pf) pf
    let (_, g') ← g.intro1
    g := g'
  replaceMainGoal [g]

/-- The cheap closers, then `omega` on the `Nat` reading. -/
macro "dsolve" : tactic => `(tactic| first
  | done | safe (with_reducible assumption) | safe (with_reducible rfl) | safe bv_contra
  | safe decide
  | safe omega
  | safe (bv_nat; omega)
  | safe acc_tac
  | safe clz_tail)


/-! ## Obligations one at a time

`vcgen_obligations` (Sbpf/VcgenTac.lean) symbolically executes every obligation in
one `simp`. These two macros split it: `vcgen_goals [lemmas]` leaves one goal per cut
point (the entry first, then `a.cuts` in order) without executing anything, and
`vcgen_exec [lemmas]` executes the paths of one of them, with the same `simp` set as
`vcgen_obligations`. So each cut point's obligation gets its own solver script. -/

/-- On `allProps (vcs p entry sp a)`: the annotation check, then one goal per cut point,
unexecuted. -/
syntax (name := vcgenGoals) "vcgen_goals" (" [" Lean.Parser.Tactic.simpArg,* "]")? : tactic

/-- Execute the paths of a cut point's obligation left by `vcgen_goals`, naming the entry
state `s0` and the current state `s`. -/
syntax (name := vcgenExec) "vcgen_exec" (" [" Lean.Parser.Tactic.simpArg,* "]")? : tactic

/-- `vcgen_exec` for the entry obligation (no cut state to introduce). -/
syntax (name := vcgenExecEntry) "vcgen_exec_entry" (" [" Lean.Parser.Tactic.simpArg,* "]")? : tactic

macro_rules
  | `(tactic| vcgen_goals $[[$args,*]]?) => do
    let args := args.map (·.getElems) |>.getD #[]
    `(tactic| (
      set_option linter.unusedSimpArgs false in
      simp only [Sbpf.vcs, List.map, Sbpf.allProps, Sbpf.reduceClosedGetD, $args,*]
      refine And.intro ?_ ?_
      · first
          | (simp [Sbpf.CutsAnnotated, $args,*]; done)
          | fail "vcgen: a cut point in `cuts` has no `inv` or no `variant` (Sbpf.CutsAnnotated)"
      try and_intros))
  | `(tactic| vcgen_exec $[[$args,*]]?) => do
    let args := args.map (·.getElems) |>.getD #[]
    let s0 := Lean.mkIdent `s0
    let s := Lean.mkIdent `s
    `(tactic| (
      intro $s0:ident _ _
      try intro $s:ident _
      set_option linter.unusedSimpArgs false in
      set_option maxRecDepth 100000 in
      simp (config := { maxSteps := 4000000 }) [
          Sbpf.reduceFinValLit, Sbpf.reduceInt32ToUInt32, Sbpf.reduceClosedGetD, Sbpf.wpStep_succ, Sbpf.wpBody, Sbpf.wpSys,
          Sbpf.syscallOfHash, Sbpf.Syscall.cost, Sbpf.sysPre, Sbpf.sysPost, Sbpf.memOpCost,
          Sbpf.memOpBaseCost, Sbpf.cpiBytesPerUnit, Sbpf.syscallBaseCost, Sbpf.SysWrites,
          Sbpf.nonoverlapping, Sbpf.wpNext, Sbpf.wpCall, Sbpf.wpInsn,
          Sbpf.reduceDecode, Sbpf.Annot.invAt, Sbpf.Annot.varAt,
          Sbpf.cutState, Sbpf.contState, Sbpf.retState, Sbpf.enterState, Sbpf.callFrame,
          Sbpf.State.setReg_regsOf, Sbpf.regsOf_0, Sbpf.regsOf_1, Sbpf.regsOf_2, Sbpf.regsOf_3, Sbpf.regsOf_4, Sbpf.regsOf_5, Sbpf.regsOf_6, Sbpf.regsOf_7, Sbpf.regsOf_8, Sbpf.regsOf_9, Sbpf.regsOf_10,
          Sbpf.State.reg_0, Sbpf.State.reg_1, Sbpf.State.reg_2, Sbpf.State.reg_3, Sbpf.State.reg_4, Sbpf.State.reg_5, Sbpf.State.reg_6, Sbpf.State.reg_7, Sbpf.State.reg_8, Sbpf.State.reg_9, Sbpf.State.reg_10, Sbpf.State.reg_11, Sbpf.State.reg_12, Sbpf.State.reg_13, Sbpf.State.reg_14, Sbpf.State.reg_15,
          Sbpf.Footprint, Sbpf.opcCls, Sbpf.memWidth, Sbpf.alu64, Sbpf.alu32, Sbpf.operand,
          Sbpf.cond, Sbpf.Insn.immSx, Sbpf.Insn.offSx, Sbpf.Insn.imm64, Sbpf.endian,
          BitVec.ule_iff_le, BitVec.ult_iff_lt, Sbpf.ule_eq_false_iff, Sbpf.ult_eq_false_iff,
          Sbpf.maxCallDepth, Sbpf.stackFrameSize, Sbpf.stackScratch, Sbpf.stackEnd,
          Sbpf.mmStackStart, Sbpf.accOk_v3Regions, Sbpf.readLE_writeLE_self8,
          Sbpf.readLE_writeLE_self4, Sbpf.readLE_writeLE_self2, Sbpf.readLE_writeLE_self1,
          Sbpf.readLE_writeLE_offsets, Sbpf.readLE_writeLE_offsets_left,
          Sbpf.readLE_writeLE_offsets_right, Sbpf.readLE_fillMem_self, Sbpf.readLE_const, Sbpf.and_mask32, Sbpf.and_mask16, Sbpf.and_mask8, List.range_succ, -BitVec.toNat_add, -BitVec.toNat_sub,
          -BitVec.toNat_mul, Sbpf.toNat_add', Sbpf.toNat_sub', Sbpf.toNat_mul', $args,*] at *))
  | `(tactic| vcgen_exec_entry $[[$args,*]]?) => do
    let args := args.map (·.getElems) |>.getD #[]
    let s0 := Lean.mkIdent `s0
    `(tactic| (
      intro $s0:ident _ _
      set_option linter.unusedSimpArgs false in
      set_option maxRecDepth 100000 in
      simp (config := { maxSteps := 4000000 }) [
          Sbpf.reduceFinValLit, Sbpf.reduceInt32ToUInt32, Sbpf.reduceClosedGetD, Sbpf.wpStep_succ, Sbpf.wpBody, Sbpf.wpSys,
          Sbpf.syscallOfHash, Sbpf.Syscall.cost, Sbpf.sysPre, Sbpf.sysPost, Sbpf.memOpCost,
          Sbpf.memOpBaseCost, Sbpf.cpiBytesPerUnit, Sbpf.syscallBaseCost, Sbpf.SysWrites,
          Sbpf.nonoverlapping, Sbpf.wpNext, Sbpf.wpCall, Sbpf.wpInsn,
          Sbpf.reduceDecode, Sbpf.Annot.invAt, Sbpf.Annot.varAt,
          Sbpf.cutState, Sbpf.contState, Sbpf.retState, Sbpf.enterState, Sbpf.callFrame,
          Sbpf.State.setReg_regsOf, Sbpf.regsOf_0, Sbpf.regsOf_1, Sbpf.regsOf_2, Sbpf.regsOf_3, Sbpf.regsOf_4, Sbpf.regsOf_5, Sbpf.regsOf_6, Sbpf.regsOf_7, Sbpf.regsOf_8, Sbpf.regsOf_9, Sbpf.regsOf_10,
          Sbpf.State.reg_0, Sbpf.State.reg_1, Sbpf.State.reg_2, Sbpf.State.reg_3, Sbpf.State.reg_4, Sbpf.State.reg_5, Sbpf.State.reg_6, Sbpf.State.reg_7, Sbpf.State.reg_8, Sbpf.State.reg_9, Sbpf.State.reg_10, Sbpf.State.reg_11, Sbpf.State.reg_12, Sbpf.State.reg_13, Sbpf.State.reg_14, Sbpf.State.reg_15,
          Sbpf.Footprint, Sbpf.opcCls, Sbpf.memWidth, Sbpf.alu64, Sbpf.alu32, Sbpf.operand,
          Sbpf.cond, Sbpf.Insn.immSx, Sbpf.Insn.offSx, Sbpf.Insn.imm64, Sbpf.endian,
          BitVec.ule_iff_le, BitVec.ult_iff_lt, Sbpf.ule_eq_false_iff, Sbpf.ult_eq_false_iff,
          Sbpf.maxCallDepth, Sbpf.stackFrameSize, Sbpf.stackScratch, Sbpf.stackEnd,
          Sbpf.mmStackStart, Sbpf.accOk_v3Regions, Sbpf.readLE_writeLE_self8,
          Sbpf.readLE_writeLE_self4, Sbpf.readLE_writeLE_self2, Sbpf.readLE_writeLE_self1,
          Sbpf.readLE_writeLE_offsets, Sbpf.readLE_writeLE_offsets_left,
          Sbpf.readLE_writeLE_offsets_right, Sbpf.readLE_fillMem_self, Sbpf.readLE_const, Sbpf.and_mask32, Sbpf.and_mask16, Sbpf.and_mask8, List.range_succ, -BitVec.toNat_add, -BitVec.toNat_sub,
          -BitVec.toNat_mul, Sbpf.toNat_add', Sbpf.toNat_sub', Sbpf.toNat_mul', $args,*] at *))

/-- The `simp` of `vcgen_exec`, on the goal only and without introducing anything: for
obligations whose hypotheses the caller has already introduced and named, so that they
can be passed as rewrite rules (the concrete runs of `Udivti3Worst`/`Umodti3Worst`). -/
syntax (name := vcgenExecHere) "vcgen_exec_here" (" [" Lean.Parser.Tactic.simpArg,* "]")? : tactic

macro_rules
  | `(tactic| vcgen_exec_here $[[$args,*]]?) => do
    let args := args.map (·.getElems) |>.getD #[]
    `(tactic| (
      set_option linter.unusedSimpArgs false in
      set_option maxRecDepth 100000 in
      simp (config := { maxSteps := 4000000 }) [
          Sbpf.reduceFinValLit, Sbpf.reduceInt32ToUInt32, Sbpf.reduceClosedGetD, Sbpf.wpStep_succ, Sbpf.wpBody, Sbpf.wpSys,
          Sbpf.syscallOfHash, Sbpf.Syscall.cost, Sbpf.sysPre, Sbpf.sysPost, Sbpf.memOpCost,
          Sbpf.memOpBaseCost, Sbpf.cpiBytesPerUnit, Sbpf.syscallBaseCost, Sbpf.SysWrites,
          Sbpf.nonoverlapping, Sbpf.wpNext, Sbpf.wpCall, Sbpf.wpInsn,
          Sbpf.reduceDecode, Sbpf.Annot.invAt, Sbpf.Annot.varAt,
          Sbpf.cutState, Sbpf.contState, Sbpf.retState, Sbpf.enterState, Sbpf.callFrame,
          Sbpf.State.setReg_regsOf, Sbpf.regsOf_0, Sbpf.regsOf_1, Sbpf.regsOf_2, Sbpf.regsOf_3, Sbpf.regsOf_4, Sbpf.regsOf_5, Sbpf.regsOf_6, Sbpf.regsOf_7, Sbpf.regsOf_8, Sbpf.regsOf_9, Sbpf.regsOf_10,
          Sbpf.State.reg_0, Sbpf.State.reg_1, Sbpf.State.reg_2, Sbpf.State.reg_3, Sbpf.State.reg_4, Sbpf.State.reg_5, Sbpf.State.reg_6, Sbpf.State.reg_7, Sbpf.State.reg_8, Sbpf.State.reg_9, Sbpf.State.reg_10, Sbpf.State.reg_11, Sbpf.State.reg_12, Sbpf.State.reg_13, Sbpf.State.reg_14, Sbpf.State.reg_15,
          Sbpf.Footprint, Sbpf.opcCls, Sbpf.memWidth, Sbpf.alu64, Sbpf.alu32, Sbpf.operand,
          Sbpf.cond, Sbpf.Insn.immSx, Sbpf.Insn.offSx, Sbpf.Insn.imm64, Sbpf.endian,
          BitVec.ule_iff_le, BitVec.ult_iff_lt, Sbpf.ule_eq_false_iff, Sbpf.ult_eq_false_iff,
          Sbpf.maxCallDepth, Sbpf.stackFrameSize, Sbpf.stackScratch, Sbpf.stackEnd,
          Sbpf.mmStackStart, Sbpf.accOk_v3Regions, Sbpf.readLE_writeLE_self8,
          Sbpf.readLE_writeLE_self4, Sbpf.readLE_writeLE_self2, Sbpf.readLE_writeLE_self1,
          Sbpf.readLE_writeLE_offsets, Sbpf.readLE_writeLE_offsets_left,
          Sbpf.readLE_writeLE_offsets_right, Sbpf.readLE_fillMem_self, Sbpf.readLE_const, Sbpf.and_mask32, Sbpf.and_mask16, Sbpf.and_mask8, List.range_succ, -BitVec.toNat_add, -BitVec.toNat_sub,
          -BitVec.toNat_mul, Sbpf.toNat_add', Sbpf.toNat_sub', Sbpf.toNat_mul', $args,*]))

/-- On an obligation stated alone (`EntryVC`/`CutVC`, `Builtins/VcSplit.lean`): unfold it
(and `lemmas`) to the goal `vcgen_goals [lemmas]` leaves for it, for `vcgen_exec`. -/
syntax (name := vcGoal) "vc_goal" (" [" Lean.Parser.Tactic.simpArg,* "]")? : tactic

macro_rules
  | `(tactic| vc_goal $[[$args,*]]?) => do
    let args := args.map (·.getElems) |>.getD #[]
    `(tactic| (
      set_option linter.unusedSimpArgs false in
      simp only [Sbpf.EntryVC, Sbpf.CutVC, Sbpf.reduceClosedGetD, $args,*]))

end Builtins.Udivmod128
