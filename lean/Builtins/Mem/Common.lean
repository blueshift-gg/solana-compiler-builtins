import Sbpf.VcgenTac
import Builtins.Generated.Program
import Builtins.Generated.Entries
import Builtins.Correct

/-!
# Shared definitions for the memory builtins

* Preconditions: `V3` (the v3 region table, input at most 4 GiB so no range wraps),
  `StackOk` (`r10` a frame in the stack region), `Readable`/`Writable` (one access covers
  the range, or it is empty), `Disjoint`, and for every pointer argument `OffScratch`
  (`Builtins/Correct.lean`: the range misses the callee's frame and the frames above it,
  where any build may spill; `offScratch_def`).
* Postconditions: `Copied` (prefix copied), `Filled` (prefix set), and for the
  comparisons `PrefixEq` (prefix equal) and `firstDiff` (the length of the longest
  equal prefix), with the syscall's reference result `memcmpResult` in terms of them
  (`memcmpResult_eq`) and as a lexicographic comparison (`memcmpResult_neg_iff`,
  `memcmpResult_eq_zero_iff`, `memcmpResult_pos_iff`).
* The loop steps of the inline `memcmp`: `word_step` (an 8-byte compare either
  extends the equal prefix by 8 or finds the first difference within those 8, through
  `wordAt`, the word the code assembles from bytes) and `byte_step`.
* `memEntry`: concrete call-entry states for the `Feasible` checks.
* `mem_vcgen`: `vcgen_unfold` and the solvers, with a fallback that case-splits a
  byte index below 2 (the unrolled inline paths).
-/

namespace Builtins.Mem

open Sbpf

/-- The v3 region table, with an input region of at most 4 GiB (so no access wraps). -/
def V3 (s : State) : Prop := ∃ len, len ≤ 2 ^ 32 ∧ s.regions = v3Regions len

/-- `r10` inside the stack region, at least one frame above its start, and 4-aligned: a
frame the function may store to (at a call entry `r10` is a frame boundary, `CallEntry`). -/
def StackOk (s : State) : Prop :=
  0x200000000 + 4096 ≤ (s.regs 10).toNat ∧ (s.regs 10).toNat ≤ 0x200040000 ∧ (s.regs 10).toNat % 4 = 0

/-- `OffScratch` (`Builtins/Correct.lean`) with the constants as numbers, for `simp` and
`omega`: the range misses `[r10 - 4096, 0x200040000)`. -/
theorem offScratch_def (s : State) (a : BitVec 64) (n : Nat) :
    OffScratch s a n ↔
      n = 0 ∨ a.toNat + n ≤ (s.regs 10).toNat - 4096 ∨ 0x200040000 ≤ a.toNat :=
  Iff.rfl

/-- `[a, a + n)` and `[b, b + n)` do not overlap (as ranges of naturals). -/
def Disjoint (a b : BitVec 64) (n : Nat) : Prop := a.toNat + n ≤ b.toNat ∨ b.toNat + n ≤ a.toNat

/-- `[a, a + n)` is readable by one access (or `n = 0`). -/
def Readable (s : State) (a : BitVec 64) (n : Nat) : Prop := n = 0 ∨ AccOk s.regions false a n

/-- `[a, a + n)` is writable by one access (or `n = 0`). -/
def Writable (s : State) (a : BitVec 64) (n : Nat) : Prop := n = 0 ∨ AccOk s.regions true a n

/-- The first `n` bytes at `dst` in `m'` are the first `n` bytes at `src` in `m`. -/
def Copied (m' m : Mem) (dst src : BitVec 64) (n : Nat) : Prop :=
  ∀ k, k < n → m' (dst + BitVec.ofNat 64 k) = m (src + BitVec.ofNat 64 k)

/-- The first `n` bytes at `dst` in `m` are `c`. -/
def Filled (m : Mem) (dst : BitVec 64) (n : Nat) (c : BitVec 8) : Prop :=
  ∀ k, k < n → m (dst + BitVec.ofNat 64 k) = c

/-! ## Prefix equality and the first difference -/

/-- Byte `j` of `[a, …)` and `[b, …)` agree in `m`. -/
def ByteEq (m : Mem) (a b : BitVec 64) (j : Nat) : Prop :=
  m (a + BitVec.ofNat 64 j) = m (b + BitVec.ofNat 64 j)

/-- The first `i` bytes at `a` and at `b` agree in `m`. -/
def PrefixEq (m : Mem) (a b : BitVec 64) (i : Nat) : Prop := ∀ j, j < i → ByteEq m a b j

/-- The first index `≥ i` (scanning `k` bytes) where `a` and `b` differ, or `i + k`. -/
def fdFrom (m : Mem) (a b : BitVec 64) : Nat → Nat → Nat
  | 0, i => i
  | k + 1, i => if m (a + BitVec.ofNat 64 i) = m (b + BitVec.ofNat 64 i) then fdFrom m a b k (i + 1) else i

/-- The index of the first byte where `[a, a + n)` and `[b, b + n)` differ in `m`, or
`n` if they agree. -/
def firstDiff (m : Mem) (a b : BitVec 64) (n : Nat) : Nat := fdFrom m a b n 0

theorem fdFrom_spec (m : Mem) (a b : BitVec 64) :
    ∀ k i, i ≤ fdFrom m a b k i ∧ fdFrom m a b k i ≤ i + k ∧
      (∀ j, i ≤ j → j < fdFrom m a b k i → ByteEq m a b j) ∧
      (fdFrom m a b k i < i + k → ¬ ByteEq m a b (fdFrom m a b k i))
  | 0, i => by simp [fdFrom]; intro j h1 h2; omega
  | k + 1, i => by
    obtain ⟨h1, h2, h3, h4⟩ := fdFrom_spec m a b k (i + 1)
    by_cases h : m (a + BitVec.ofNat 64 i) = m (b + BitVec.ofNat 64 i)
    · simp only [fdFrom, h, ite_true]
      refine ⟨by omega, by omega, fun j hj hj' => ?_, fun hl => h4 (by omega)⟩
      by_cases hji : j = i
      · subst hji; exact h
      · exact h3 j (by omega) hj'
    · simp only [fdFrom, h, ite_false]
      exact ⟨Nat.le_refl _, by omega, fun j hj hj' => by omega, fun _ => h⟩

theorem firstDiff_le (m : Mem) (a b : BitVec 64) (n : Nat) : firstDiff m a b n ≤ n := by
  have := (fdFrom_spec m a b n 0).2.1; simpa [firstDiff] using this

theorem byteEq_of_lt_firstDiff {m : Mem} {a b : BitVec 64} {n j : Nat}
    (h : j < firstDiff m a b n) : ByteEq m a b j :=
  (fdFrom_spec m a b n 0).2.2.1 j (Nat.zero_le _) h

theorem not_byteEq_firstDiff {m : Mem} {a b : BitVec 64} {n : Nat}
    (h : firstDiff m a b n < n) : ¬ ByteEq m a b (firstDiff m a b n) :=
  (fdFrom_spec m a b n 0).2.2.2 (by unfold firstDiff at h; omega)

theorem prefixEq_iff_le_firstDiff {m : Mem} {a b : BitVec 64} {n i : Nat} (hi : i ≤ n) :
    PrefixEq m a b i ↔ i ≤ firstDiff m a b n := by
  constructor
  · intro h
    apply Nat.not_lt.mp
    intro hlt
    exact not_byteEq_firstDiff (by omega) (h _ hlt)
  · intro h j hj
    exact byteEq_of_lt_firstDiff (n := n) (by omega)

/-- One more equal byte extends the prefix. -/
theorem firstDiff_step {m : Mem} {a b : BitVec 64} {n i : Nat} (hi : i < n)
    (hfd : i ≤ firstDiff m a b n) (he : ByteEq m a b i) : i + 1 ≤ firstDiff m a b n := by
  apply Nat.not_lt.mp
  intro hlt
  have : firstDiff m a b n = i := by omega
  exact not_byteEq_firstDiff (n := n) (by omega) (this ▸ he)

/-- A differing byte after an equal prefix is the first difference. -/
theorem firstDiff_eq_of_ne {m : Mem} {a b : BitVec 64} {n i : Nat}
    (hfd : i ≤ firstDiff m a b n) (hne : ¬ ByteEq m a b i) : firstDiff m a b n = i := by
  apply Nat.le_antisymm _ hfd
  apply Nat.not_lt.mp
  intro hlt
  exact hne (byteEq_of_lt_firstDiff hlt)

theorem memcmpResult_go_eq (m : Mem) (a b : BitVec 64) :
    ∀ k i, memcmpResult.go m a b k i =
      if fdFrom m a b k i < i + k then
        ((m (a + BitVec.ofNat 64 (fdFrom m a b k i))).toNat : Int) -
          ((m (b + BitVec.ofNat 64 (fdFrom m a b k i))).toNat : Int)
      else 0
  | 0, i => by simp [memcmpResult.go, fdFrom]
  | k + 1, i => by
    by_cases h : m (a + BitVec.ofNat 64 i) = m (b + BitVec.ofNat 64 i)
    · simp only [memcmpResult.go, fdFrom, h, ite_true]
      rw [memcmpResult_go_eq m a b k (i + 1)]
      have : i + 1 + k = i + (k + 1) := by omega
      rw [this]
    · simp only [memcmpResult.go, fdFrom, h, ite_false]
      have : i < i + (k + 1) := by omega
      simp [this]

@[simp] theorem memcmpResult_zero (m : Mem) (a b : BitVec 64) : memcmpResult m a b 0 = 0 := rfl

/-- The syscall's result in terms of the first difference. -/
theorem memcmpResult_eq (m : Mem) (a b : BitVec 64) (n : Nat) :
    memcmpResult m a b n =
      if firstDiff m a b n < n then
        ((m (a + BitVec.ofNat 64 (firstDiff m a b n))).toNat : Int) -
          ((m (b + BitVec.ofNat 64 (firstDiff m a b n))).toNat : Int)
      else 0 := by
  have := memcmpResult_go_eq m a b n 0
  simp only [Nat.zero_add] at this
  exact this

/-- `memcmpResult` reads only `[a, a + n)` and `[b, b + n)`. -/
theorem memcmpResult_congr {m m' : Mem} {a b : BitVec 64} {n : Nat}
    (h : ∀ j, j < n → m' (a + BitVec.ofNat 64 j) = m (a + BitVec.ofNat 64 j) ∧
      m' (b + BitVec.ofNat 64 j) = m (b + BitVec.ofNat 64 j)) :
    memcmpResult m' a b n = memcmpResult m a b n := by
  have key : ∀ k i, i + k ≤ n → memcmpResult.go m' a b k i = memcmpResult.go m a b k i := by
    intro k
    induction k with
    | zero => intro i _; rfl
    | succ k ih =>
      intro i hik
      obtain ⟨ha, hb⟩ := h i (by omega)
      simp only [memcmpResult.go, ha, hb, ih (i + 1) (by omega)]
  exact key n 0 (by omega)

/-- `|memcmpResult| ≤ 255`. -/
theorem memcmpResult_bound (m : Mem) (a b : BitVec 64) (n : Nat) :
    -255 ≤ memcmpResult m a b n ∧ memcmpResult m a b n ≤ 255 := by
  rw [memcmpResult_eq]
  split
  · have h1 := (m (a + BitVec.ofNat 64 (firstDiff m a b n))).isLt
    have h2 := (m (b + BitVec.ofNat 64 (firstDiff m a b n))).isLt
    omega
  · omega

/-! ## The result as a lexicographic comparison -/

theorem byteEq_iff (m : Mem) (a b : BitVec 64) (j : Nat) :
    ByteEq m a b j ↔ (m (a + BitVec.ofNat 64 j)).toNat = (m (b + BitVec.ofNat 64 j)).toNat := by
  unfold ByteEq; exact ⟨fun h => by rw [h], fun h => BitVec.eq_of_toNat_eq h⟩

/-- `memcmpResult` is `0` exactly when the ranges are equal. -/
theorem memcmpResult_eq_zero_iff (m : Mem) (a b : BitVec 64) (n : Nat) :
    memcmpResult m a b n = 0 ↔ PrefixEq m a b n := by
  rw [memcmpResult_eq, prefixEq_iff_le_firstDiff (Nat.le_refl n)]
  have hle := firstDiff_le m a b n
  split
  · rename_i h
    have hne := not_byteEq_firstDiff h
    rw [byteEq_iff] at hne
    constructor
    · intro h0; omega
    · intro h'; omega
  · constructor
    · intro _; omega
    · intro _; rfl

/-- `memcmpResult` is negative exactly when `[a, a + n)` is lexicographically smaller:
after an equal prefix of length `i < n`, the byte of `a` is below the byte of `b`
(as unsigned bytes). -/
theorem memcmpResult_neg_iff (m : Mem) (a b : BitVec 64) (n : Nat) :
    memcmpResult m a b n < 0 ↔
      ∃ i, i < n ∧ PrefixEq m a b i ∧ m (a + BitVec.ofNat 64 i) < m (b + BitVec.ofNat 64 i) := by
  rw [memcmpResult_eq]
  have hle := firstDiff_le m a b n
  constructor
  · intro h
    split at h
    · rename_i hlt
      refine ⟨_, hlt, (prefixEq_iff_le_firstDiff (Nat.le_of_lt hlt)).mpr (Nat.le_refl _), ?_⟩
      rw [BitVec.lt_def]; omega
    · omega
  · rintro ⟨i, hi, hp, hlt⟩
    have hfd := (prefixEq_iff_le_firstDiff (Nat.le_of_lt hi)).mp hp
    have hne : ¬ ByteEq m a b i := by
      unfold ByteEq; intro he; rw [he] at hlt; exact BitVec.lt_irrefl _ hlt
    have heq := firstDiff_eq_of_ne hfd hne
    rw [heq]; simp only [hi, ite_true]
    rw [BitVec.lt_def] at hlt; omega

/-- `memcmpResult` is positive exactly when `[a, a + n)` is lexicographically larger. -/
theorem memcmpResult_pos_iff (m : Mem) (a b : BitVec 64) (n : Nat) :
    0 < memcmpResult m a b n ↔
      ∃ i, i < n ∧ PrefixEq m a b i ∧ m (b + BitVec.ofNat 64 i) < m (a + BitVec.ofNat 64 i) := by
  rw [memcmpResult_eq]
  have hle := firstDiff_le m a b n
  constructor
  · intro h
    split at h
    · rename_i hlt
      refine ⟨_, hlt, (prefixEq_iff_le_firstDiff (Nat.le_of_lt hlt)).mpr (Nat.le_refl _), ?_⟩
      rw [BitVec.lt_def]; omega
    · omega
  · rintro ⟨i, hi, hp, hlt⟩
    have hfd := (prefixEq_iff_le_firstDiff (Nat.le_of_lt hi)).mp hp
    have hne : ¬ ByteEq m a b i := by
      unfold ByteEq; intro he; rw [he] at hlt; exact BitVec.lt_irrefl _ hlt
    have heq := firstDiff_eq_of_ne hfd hne
    rw [heq]; simp only [hi, ite_true]
    rw [BitVec.lt_def] at hlt; omega

/-- A small result survives the `i32` round trip. -/
theorem toInt_ofInt32 (r : Int) (h1 : -255 ≤ r) (h2 : r ≤ 255) : (BitVec.ofInt 32 r).toInt = r := by
  rw [BitVec.toInt_ofInt]
  simp only [Int.bmod]
  omega

/-! ## The word loop of the inline `memcmp` -/

/-- The 64-bit word the inline `memcmp` word loop assembles, byte by byte, from the 8
bytes at `x` (the exact term symbolic execution of its 48 loads and shifts gives). -/
def wordAt (m : Mem) (x : BitVec 64) : BitVec 64 :=
  ((m (x + 7#64)).setWidth 64 <<< 24 ||| (m (x + 6#64)).setWidth 64 <<< 16 |||
      ((m (x + 5#64)).setWidth 64 <<< 8 ||| (m (x + 4#64)).setWidth 64)) <<< 32 |||
    ((m (x + 3#64)).setWidth 64 <<< 24 ||| (m (x + 2#64)).setWidth 64 <<< 16 |||
      ((m (x + 1#64)).setWidth 64 <<< 8 ||| (m x).setWidth 64))

theorem wordAt_getLsbD (m : Mem) (x : BitVec 64) (k j : Nat) (hk : k < 8) (hj : j < 8) :
    (wordAt m x).getLsbD (8 * k + j) = (m (x + BitVec.ofNat 64 k)).getLsbD j := by
  have hk' : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 ∨ k = 4 ∨ k = 5 ∨ k = 6 ∨ k = 7 := by omega
  have hj' : j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 ∨ j = 4 ∨ j = 5 ∨ j = 6 ∨ j = 7 := by omega
  rcases hk' with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    rcases hj' with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    simp [wordAt]

/-- Equal words are equal bytes. -/
theorem wordAt_eq_iff (m : Mem) (x y : BitVec 64) :
    wordAt m x = wordAt m y ↔ ∀ k, k < 8 → m (x + BitVec.ofNat 64 k) = m (y + BitVec.ofNat 64 k) := by
  constructor
  · intro h k hk
    apply BitVec.eq_of_getLsbD_eq
    intro j hj
    rw [← wordAt_getLsbD m x k j hk hj, ← wordAt_getLsbD m y k j hk hj, h]
  · intro h
    have e : ∀ k, k < 8 → m (x + BitVec.ofNat 64 k) = m (y + BitVec.ofNat 64 k) := h
    have h0 := e 0 (by omega); have h1 := e 1 (by omega); have h2 := e 2 (by omega)
    have h3 := e 3 (by omega); have h4 := e 4 (by omega); have h5 := e 5 (by omega)
    have h6 := e 6 (by omega); have h7 := e 7 (by omega)
    simp only [BitVec.add_zero] at h0
    unfold wordAt
    rw [h0, h1, h2, h3, h4, h5, h6, h7]

/-- A load address `a + i + c` as `a + (i + c)`. -/
theorem add_add_ofNat (a i : BitVec 64) (c : Nat) :
    a + i + BitVec.ofNat 64 c = a + BitVec.ofNat 64 (i.toNat + c) := by
  rw [BitVec.add_assoc]; congr 1
  apply BitVec.eq_of_toNat_eq; simp

/-- The word compare at index `i` (inside `[0, n)`, after an equal prefix) either
extends the equal prefix by 8 or locates the first difference within those 8. -/
theorem word_step (m : Mem) (a b i : BitVec 64) (n : Nat) (hi : i.toNat + 8 ≤ n)
    (hfd : i.toNat ≤ firstDiff m a b n) :
    (wordAt m (a + i) = wordAt m (b + i) ∧ i.toNat + 8 ≤ firstDiff m a b n) ∨
      (¬ wordAt m (a + i) = wordAt m (b + i) ∧ firstDiff m a b n < i.toNat + 8) := by
  by_cases h : wordAt m (a + i) = wordAt m (b + i)
  · left
    refine ⟨h, ?_⟩
    rw [wordAt_eq_iff] at h
    have hb : ∀ k, k < 8 → ByteEq m a b (i.toNat + k) := by
      intro k hk
      have := h k hk
      unfold ByteEq; rw [← add_add_ofNat, ← add_add_ofNat]; exact this
    have := firstDiff_step (by omega) hfd (by simpa using hb 0 (by omega))
    have := firstDiff_step (by omega) this (hb 1 (by omega))
    have := firstDiff_step (by omega) this (hb 2 (by omega))
    have := firstDiff_step (by omega) this (hb 3 (by omega))
    have := firstDiff_step (by omega) this (hb 4 (by omega))
    have := firstDiff_step (by omega) this (hb 5 (by omega))
    have := firstDiff_step (by omega) this (hb 6 (by omega))
    have := firstDiff_step (by omega) this (hb 7 (by omega))
    omega
  · right
    refine ⟨h, ?_⟩
    apply Nat.not_le.mp
    intro hle
    apply h
    rw [wordAt_eq_iff]
    intro k hk
    have := byteEq_of_lt_firstDiff (m := m) (a := a) (b := b) (n := n) (j := i.toNat + k) (by omega)
    unfold ByteEq at this; rw [← add_add_ofNat, ← add_add_ofNat] at this; exact this

/-- The byte compare at index `i` (inside `[0, n)`, after an equal prefix). -/
theorem byte_step (m : Mem) (a b i : BitVec 64) (n : Nat) (hi : i.toNat < n)
    (hfd : i.toNat ≤ firstDiff m a b n) :
    (m (a + i) = m (b + i) ∧ i.toNat + 1 ≤ firstDiff m a b n) ∨
      (¬ m (a + i) = m (b + i) ∧ firstDiff m a b n = i.toNat) := by
  have e : ∀ c : BitVec 64, c + i = c + BitVec.ofNat 64 i.toNat := by intro c; simp
  by_cases h : m (a + i) = m (b + i)
  · left
    exact ⟨h, firstDiff_step hi hfd (by unfold ByteEq; rw [← e, ← e]; exact h)⟩
  · right
    exact ⟨h, firstDiff_eq_of_ne hfd (by unfold ByteEq; rw [← e, ← e]; exact h)⟩

/-! ## Results -/

/-- The inline `memcmp`'s result `a - b` of two zero-extended bytes, as an `i32`. -/
theorem setWidth32_sub_bytes (x y : BitVec 8) :
    (x.setWidth 64 - y.setWidth 64).setWidth 32 = BitVec.ofInt 32 ((x.toNat : Int) - y.toNat) := by
  apply BitVec.eq_of_toNat_eq
  have hx := x.isLt
  have hy := y.isLt
  simp only [BitVec.toNat_setWidth, BitVec.toNat_sub, BitVec.toNat_ofInt]
  omega

/-- The syscall's `i32` result, stored as the low 4 bytes of `ofInt 64`. -/
theorem setWidth32_ofInt64 (r : Int) : (BitVec.ofInt 64 r).setWidth 32 = BitVec.ofInt 32 r := by
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_setWidth, BitVec.toNat_ofInt]
  omega

/-- An access inside the stack region of the v3 table translates to it. -/
theorem translate_v3_stack {len : Nat} {st : Bool} {a : BitVec 64} {n : Nat}
    (h1 : 0x200000000 ≤ a.toNat) (h2 : a.toNat + n ≤ 0x200040000) :
    translate (v3Regions len) st a n =
      .ok { start := mmStackStart, len := maxCallDepth * stackFrameSize, writable := true } := by
  unfold translate findRegion v3Regions
  simp only [List.foldl, mmStackStart, mmHeapStart, mmInputStart, maxCallDepth, stackFrameSize]
  have h3 : ¬ (0x300000000 ≤ a.toNat) := by omega
  have h4 : ¬ (0x400000000 ≤ a.toNat) := by omega
  simp [BitVec.le_def, h1, h3, h4]
  omega

/-- `memcmpResult` after a store that misses both compared ranges (no range wraps). -/
theorem memcmpResult_writeLE {m : Mem} {p v a b : BitVec 64} {k n : Nat}
    (ha : n = 0 ∨ a.toNat + n ≤ p.toNat ∨ p.toNat + k ≤ a.toNat)
    (hb : n = 0 ∨ b.toNat + n ≤ p.toNat ∨ p.toNat + k ≤ b.toNat)
    (hp : p.toNat + k ≤ 2 ^ 64) (han : a.toNat + n ≤ 2 ^ 64) (hbn : b.toNat + n ≤ 2 ^ 64) :
    memcmpResult (writeLE m p k v) a b n = memcmpResult m a b n := by
  apply memcmpResult_congr
  intro j hj
  have hA := a.isLt
  have hB := b.isLt
  have hP := p.isLt
  constructor <;> apply writeLE_of_not_mem <;>
    rw [BitVec.toNat_sub, BitVec.toNat_add, BitVec.toNat_ofNat] <;>
    simp only [Nat.reducePow] at * <;> omega

theorem add_sub_cancel_left' (a b : BitVec 64) : a + b - a = b := by
  rw [BitVec.add_comm, BitVec.add_sub_cancel]

/-- A call entry from depth 0 into slot `pc`: one frame, `r10` at its base, the v3
regions with a 48-byte input, arguments `r1 r2 r3 r4`, `cu` compute units, memory
zero. -/
def memEntry (pc cu : Nat) (r1 r2 r3 r4 : BitVec 64) : State :=
  { regs := regsOf 0 r1 r2 r3 r4 0 0 0 0 0 (mmStackStart + BitVec.ofNat 64 (2 * stackFrameSize)),
    pc, mem := fun _ => 0,
    frames := [{ retPc := 0, savedRegs := fun _ => 0, savedFp := mmStackStart + 4096 }], cu,
    regions := v3Regions 48 }

theorem memEntry_callEntry (p : Program) (pc cu : Nat) (r1 r2 r3 r4 : BitVec 64) :
    CallEntry p (memEntry pc cu r1 r2 r3 r4) :=
  ⟨by simp [memEntry], by simp [memEntry, maxCallDepth], rfl,
    48, by simp [ValidInputLen], rfl⟩

/-- A spec is feasible at `pc` if some `memEntry` meets its `pre` and bound. -/
theorem feasible_of_memEntry {p : Program} {pc cu : Nat} {r1 r2 r3 r4 : BitVec 64} {sp : Spec}
    (hpre : sp.pre (memEntry pc cu r1 r2 r3 r4)) (hcu : sp.cuBound (memEntry pc cu r1 r2 r3 r4) ≤ cu) :
    sp.Feasible p pc :=
  ⟨_, memEntry_callEntry p pc cu r1 r2 r3 r4, rfl, hpre, hcu⟩

theorem exists_v3_48 : ∃ len, len ≤ 2 ^ 32 ∧ v3Regions 48 = v3Regions len := ⟨48, by decide, rfl⟩

/-- The simp set for feasibility goals about `memEntry`. -/
macro "mem_feasible" " [" args:Lean.Parser.Tactic.simpLemma,* "]" : tactic => `(tactic| (
  simp [memEntry, regsOf_1, regsOf_2, regsOf_3, regsOf_4, regsOf_10, accOk_v3Regions, Readable, Writable, exists_v3_48,
    memOpCost, memOpBaseCost, cpiBytesPerUnit, mmStackStart, stackFrameSize, StackOk, offScratch_def,
    $args,*]))

end Builtins.Mem

open Lean Elab Tactic Meta in
/-- Case-split a natural-number local `k` (an index into a range of at most 2 bytes)
into `k = 0` and `k = 1`, when `omega` shows `k < 2`. -/
elab "mem_small_cases" : tactic => do
  let g ← getMainGoal
  let ks ← g.withContext do
    let mut ks := #[]
    for d in (← getLCtx) do
      if d.isImplementationDetail then continue
      if (← whnfR (← instantiateMVars d.type)).isConstOf ``Nat then ks := ks.push d.fvarId
    return ks
  for k in ks do
    let g ← getMainGoal
    let g' ← g.rename k `memK
    replaceMainGoal [g']
    try
      let kId := mkIdent `memK
      evalTactic (← `(tactic| obtain rfl | rfl : $kId = 0 ∨ $kId = 1 := by omega))
      return
    catch _ => replaceMainGoal [g]
  throwError "mem_small_cases: no index below 2"

/-- `vcgen_unfold`, then split, destructure, canonicalize and solve every goal (fails
if one is left). -/
syntax (name := memVcgen) "mem_vcgen" (" (" &"a" " := " term ")")?
  (" [" Lean.Parser.Tactic.simpArg,* "]")? : tactic

macro_rules
  | `(tactic| mem_vcgen $[(a := $a)]? $[[$args,*]]?) =>
    `(tactic| (
      vcgen_unfold $[(a := $a)]? $[[$args,*]]?
      all_goals vcgen_split
      all_goals vcgen_destruct
      all_goals vcgen_canon
      all_goals first | vcgen_solve | (mem_small_cases <;> vcgen_solve)))
