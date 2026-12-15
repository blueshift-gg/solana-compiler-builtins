import Builtins.Float.Round

/-!
# `__floatundidf`: the bytecode's algorithm equals `ofNat64` (proved)

`undidfCore` transcribes the nonzero path of `__floatundidf` (`src/float/floatundidf.rs`)
in `BitVec 64`, in the bytecode's own operations: a leading-zero count by smearing the
bits right (`clzSmear`) and a SWAR popcount of the complement (`clzPopc`), the normalization
`n = x << lz`, then the significand `n >> 11` and a round-to-nearest-even increment
computed from `n << 53` (round bit at bit 63, sticky bits below it) and the significand's
lowest bit. `undidfCore_eq` proves it equals `Ieee754.Binary64.ofNat64 x` for `x ≠ 0`.

Proof:

* `clzSmear_eq`: smearing gives `2^(L+1) - 1` for `L = Nat.log2 x`. The invariant
  `ClzSmearInv x z K` (bit `i` of `z` is the OR of bits `i .. i+K-1` of `x`) doubles `K`
  at each `z ||| z >>> K` step, from `1` to `64`.
* `clzPopc_table`: the popcount of `~(2^(L+1) - 1)` is `63 - L`, for each of the 64
  values of `L` (`decide`). Together: `clz64_eq`, the leading-zero count is
  `63 - log2 x` (reusable by any builtin with the same `leading_zeros` lowering).
* `adj_toNat`: the branch-free increment `((t - ((t >> 63) & ~q)) >> 63)` is
  `[t ≥ 2^63 ∧ (t ≠ 2^63 ∨ q odd)]`.
* The rest is `Nat` arithmetic: `n = x · 2^(63-L) ∈ [2^63, 2^64)`, and by
  `roundExact_mul_pow` and `roundExact_normal` (`Builtins/Float/Round.lean`, with `P = 63`)
  the model's result is `(L + 1022)·2^52 + shiftRightRNE n 11`, which
  `shiftRightRNE_eq_add` splits into the same truncation and increment.
-/

namespace Builtins.Float

open Ieee754.Binary64

/-- `x | x>>1 | x>>2 | … | x>>63`, in the bytecode's six steps. -/
def clzSmear (x : BitVec 64) : BitVec 64 :=
  let a := x ||| x >>> 1
  let a := a ||| a >>> 2
  let a := a ||| a >>> 4
  let a := a ||| a >>> 8
  let a := a ||| a >>> 16
  a ||| a >>> 32

/-- The bytecode's SWAR popcount. -/
def clzPopc (v : BitVec 64) : BitVec 64 :=
  let v := v - ((v >>> 1) &&& 0x5555555555555555#64)
  let v := (v &&& 0x3333333333333333#64) + ((v >>> 2) &&& 0x3333333333333333#64)
  let v := (v + (v >>> 4)) &&& 0x0f0f0f0f0f0f0f0f#64
  (v * 0x0101010101010101#64) >>> 56

/-- The nonzero path of `__floatundidf`, operation by operation: `lz` leading zeros,
`n = x << lz`, `q = n >> 11` the truncated significand (implicit bit included),
`t = n << 53` the dropped bits (round bit at bit 63), and
`r0 = q - (lz << 52) + inc + 0x43d0000000000000` with `inc` the rounding increment. -/
def undidfCore (x : BitVec 64) : BitVec 64 :=
  let lz := clzPopc (clzSmear x ^^^ -1#64)
  let n := x <<< (lz.toNat % 64)
  let q := n >>> 11
  let t := n <<< 53
  q - (lz <<< 52) + ((t - ((t >>> 63) &&& (q ^^^ -1#64))) >>> 63) + 0x43d0000000000000#64

/-! ## Leading-zero count -/

/-- Bit `i` of `z` is the OR of bits `i, …, i + K - 1` of `y`. -/
def ClzSmearInv (y z : BitVec 64) (K : Nat) : Prop :=
  ∀ i, z.getLsbD i = true ↔ ∃ j, j < K ∧ y.getLsbD (i + j) = true

theorem clzSmearInv_base (y : BitVec 64) : ClzSmearInv y y 1 := by
  intro i
  constructor
  · intro h; exact ⟨0, by omega, by simpa using h⟩
  · rintro ⟨j, hj, h⟩
    rw [show j = 0 by omega] at h
    simpa using h

theorem clzSmearInv_step {y z : BitVec 64} {K : Nat} (h : ClzSmearInv y z K) :
    ClzSmearInv y (z ||| z >>> K) (K + K) := by
  intro i
  rw [BitVec.getLsbD_or, BitVec.getLsbD_ushiftRight, Bool.or_eq_true, h i, h (K + i)]
  constructor
  · rintro (⟨j, hj, hb⟩ | ⟨j, hj, hb⟩)
    · exact ⟨j, by omega, hb⟩
    · exact ⟨K + j, by omega, by rw [show i + (K + j) = K + i + j by omega]; exact hb⟩
  · rintro ⟨j, hj, hb⟩
    by_cases hjk : j < K
    · exact Or.inl ⟨j, hjk, hb⟩
    · exact Or.inr ⟨j - K, by omega, by rw [show K + i + (j - K) = i + j by omega]; exact hb⟩

theorem clzSmearInv_smear (x : BitVec 64) : ClzSmearInv x (clzSmear x) 64 :=
  clzSmearInv_step (clzSmearInv_step (clzSmearInv_step (clzSmearInv_step (clzSmearInv_step
    (clzSmearInv_step (clzSmearInv_base x))))))

/-- Smearing a nonzero `x` sets exactly the bits `0 .. log2 x`. -/
theorem clzSmear_eq (x : BitVec 64) (hx : x ≠ 0) :
    clzSmear x = BitVec.ofNat 64 (2 ^ (Nat.log2 x.toNat + 1) - 1) := by
  have hm : x.toNat ≠ 0 := fun h => hx (BitVec.eq_of_toNat_eq (by simp [h]))
  obtain ⟨h1, h2⟩ := log2_bounds hm
  have hL : Nat.log2 x.toNat < 64 := (Nat.log2_lt hm).2 x.isLt
  generalize Nat.log2 x.toNat = L at h1 h2 hL
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  rw [BitVec.getLsbD_ofNat, Nat.testBit_two_pow_sub_one]
  simp only [hi, decide_true, Bool.true_and]
  apply Bool.eq_iff_iff.2
  rw [clzSmearInv_smear x i, decide_eq_true_iff]
  simp only [← BitVec.testBit_toNat, Nat.testBit_eq_decide_div_mod_eq, decide_eq_true_iff]
  constructor
  · rintro ⟨j, -, hb⟩
    apply Classical.byContradiction
    intro hlt
    have : x.toNat < 2 ^ (i + j) :=
      Nat.lt_of_lt_of_le h2 (Nat.pow_le_pow_right (by decide) (by omega))
    rw [Nat.div_eq_of_lt this] at hb
    simp at hb
  · intro hle
    refine ⟨L - i, by omega, ?_⟩
    rw [show i + (L - i) = L by omega]
    have hp := Nat.two_pow_pos L
    have lo : 1 ≤ x.toNat / 2 ^ L := (Nat.le_div_iff_mul_le hp).2 (by omega)
    have hi' : x.toNat / 2 ^ L < 2 :=
      (Nat.div_lt_iff_lt_mul hp).2 (by rw [Nat.pow_succ] at h2; omega)
    omega

/-- The popcount of `~(2^(L+1) - 1)` is `63 - L` (each of the 64 cases by evaluation). -/
theorem clzPopc_table :
    ∀ L : Fin 64, clzPopc (BitVec.ofNat 64 (2 ^ (L.val + 1) - 1) ^^^ -1#64) =
      BitVec.ofNat 64 (63 - L.val) := by
  decide

/-- The bytecode's leading-zero count of a nonzero `x` is `63 - log2 x`. -/
theorem clz64_eq (x : BitVec 64) (hx : x ≠ 0) :
    clzPopc (clzSmear x ^^^ -1#64) = BitVec.ofNat 64 (63 - Nat.log2 x.toNat) := by
  have hm : x.toNat ≠ 0 := fun h => hx (BitVec.eq_of_toNat_eq (by simp [h]))
  have hL : Nat.log2 x.toNat < 64 := (Nat.log2_lt hm).2 x.isLt
  rw [clzSmear_eq x hx]; exact clzPopc_table ⟨_, hL⟩

/-! ## The rounding increment -/

/-- The branch-free round-to-nearest-even increment: `t` holds the dropped bits (round
bit at bit 63), `q` the truncated significand. -/
theorem adj_toNat (t q : BitVec 64) :
    ((t - ((t >>> 63) &&& (q ^^^ -1#64))) >>> 63).toNat =
      if 2 ^ 63 ≤ t.toNat ∧ (t.toNat ≠ 2 ^ 63 ∨ q.toNat % 2 = 1) then 1 else 0 := by
  have ht := t.isLt
  have hq := q.isLt
  have hnot : (q ^^^ -1#64).toNat = 2 ^ 64 - 1 - q.toNat := by
    rw [BitVec.neg_one_eq_allOnes, BitVec.xor_allOnes, BitVec.toNat_not]
  by_cases hr : 2 ^ 63 ≤ t.toNat
  · have h1 : t >>> 63 = 1#64 := by
      apply BitVec.eq_of_toNat_eq
      rw [BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow]
      simp only [Nat.reducePow] at ht hr ⊢
      simp only [BitVec.toNat_ofNat]
      omega
    have h2 : (1#64 &&& (q ^^^ -1#64)).toNat = 1 - q.toNat % 2 := by
      rw [BitVec.toNat_and, show (1#64).toNat = 1 from rfl, Nat.one_and_eq_mod_two, hnot]
      omega
    rw [h1, BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow, BitVec.toNat_sub, h2]
    simp only [Nat.reducePow] at ht hr ⊢
    split <;> omega
  · have h1 : t >>> 63 = 0#64 := by
      apply BitVec.eq_of_toNat_eq
      rw [BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow]
      simp only [Nat.reducePow] at ht hr ⊢
      simp only [BitVec.toNat_ofNat]
      omega
    rw [h1, BitVec.zero_and, BitVec.sub_zero, BitVec.toNat_ushiftRight,
      Nat.shiftRight_eq_div_pow]
    simp only [Nat.reducePow] at ht hr ⊢
    split <;> omega

/-! ## The main theorem -/

/-- On a nonzero input, the bytecode's algorithm is `ofNat64`: `u64 → f64`, nearest,
ties to even. -/
theorem undidfCore_eq (x : BitVec 64) (hx : x ≠ 0) : undidfCore x = ofNat64 x := by
  have hm : x.toNat ≠ 0 := fun h => hx (BitVec.eq_of_toNat_eq (by simp [h]))
  have hx64 := x.isLt
  obtain ⟨h1, h2⟩ := log2_bounds hm
  have hL : Nat.log2 x.toNat < 64 := (Nat.log2_lt hm).2 hx64
  unfold undidfCore ofNat64
  simp only [clz64_eq x hx]
  generalize Nat.log2 x.toNat = L at h1 h2 hL
  generalize hm' : x.toNat = m at h1 h2 hx64 hm
  -- The normalized significand `N = m · 2^(63 - L) ∈ [2^63, 2^64)`.
  have hsh : (BitVec.ofNat 64 (63 - L)).toNat % 64 = 63 - L := by
    rw [BitVec.toNat_ofNat]; omega
  have hpow : 2 ^ L * 2 ^ (63 - L) = 2 ^ 63 := by rw [← Nat.pow_add]; congr 1; omega
  have hpow1 : 2 ^ (L + 1) * 2 ^ (63 - L) = 2 ^ 64 := by rw [← Nat.pow_add]; congr 1; omega
  have hpos := Nat.two_pow_pos (63 - L)
  have hN1 : 2 ^ 63 ≤ m * 2 ^ (63 - L) := hpow ▸ Nat.mul_le_mul_right _ h1
  have hN2 : m * 2 ^ (63 - L) < 2 ^ 64 := hpow1 ▸ Nat.mul_lt_mul_of_pos_right h2 hpos
  have hn : (x <<< (63 - L)).toNat = m * 2 ^ (63 - L) := by
    rw [BitVec.toNat_shiftLeft, Nat.shiftLeft_eq, hm', Nat.mod_eq_of_lt hN2]
  -- The model's side: `(L + 1022)·2^52 + shiftRightRNE N 11`.
  have hmodel : roundExact false m 0 =
      BitVec.ofNat 64 ((L + 1022) * 2 ^ 52 + shiftRightRNE (m * 2 ^ (63 - L)) 11) := by
    rw [← roundExact_mul_pow false m 0 (63 - L),
      roundExact_normal false (P := 63) _ (by omega) hN1 hN2 (by omega)]
    have hB : ((0 : Int) - ((63 - L : Nat) : Int) + ((63 : Nat) : Int) + 1022).toNat =
        L + 1022 := by omega
    rw [hB]
    have hb := (shiftRightRNE_normal_bounds (P := 63) (by omega) hN1 hN2).2
    simp only [Nat.reducePow, Nat.reduceSub] at hb ⊢
    rw [ite_eq_right (by omega)]
    simp [signBit]
  rw [hmodel, hsh]
  generalize x <<< (63 - L) = n at hn
  generalize m * 2 ^ (63 - L) = N at hN1 hN2 hn
  rw [shiftRightRNE_eq_add N (by decide : 0 < 11)]
  -- The bytecode's side, in `Nat`.
  have hq : (n >>> 11).toNat = N / 2 ^ 11 := by
    rw [BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow, hn]
  have ht : (n <<< 53).toNat = N % 2 ^ 11 * 2 ^ 53 := by
    rw [BitVec.toNat_shiftLeft, Nat.shiftLeft_eq, hn,
      show 2 ^ 64 = 2 ^ 11 * 2 ^ 53 by rfl, Nat.mul_mod_mul_right]
  have hlz52 : (BitVec.ofNat 64 (63 - L) <<< 52).toNat = (63 - L) * 2 ^ 52 := by
    rw [BitVec.toNat_shiftLeft, Nat.shiftLeft_eq, BitVec.toNat_ofNat]
    simp only [Nat.reducePow]
    omega
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_add, BitVec.toNat_add, BitVec.toNat_sub, adj_toNat, hq, ht, hlz52,
    BitVec.toNat_ofNat, BitVec.toNat_ofNat]
  simp only [Nat.reducePow, Nat.reduceSub, Nat.reduceMod] at hN1 hN2 ⊢
  split <;> split <;> omega

end Builtins.Float
