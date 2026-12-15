import Lean
import Builtins.Code
import Builtins.Reloc
import Sbpf.Cfg

/-!
# Where a program holds a code

* `Contains p e c`: the program `p` holds the code `c` (`Builtins/Code.lean`) from slot `e`, up
  to the `imm` of the internal calls; `CallsTo p site t` (`Builtins/Reloc.lean`) fixes such a
  call's target.
* `Link.of_layout`: `Contains` and `CallsTo` for each piece of a local program give the
  `Link` that moves its proofs (`Verified.reloc`, `Satisfies.reloc`, `runRet_reloc`); the
  facts about the local program alone (`layoutOk`) are decided once, in the builtin's own
  modules. `Code.LeafOk` and the `*.at_leaf` theorems are the one-piece case.

`decide +kernel` decides `Contains` (`contains_of_view`; `contains_of_chunks` for the harness),
`layoutOk` (`leaf_ok`) and `CallsTo` (`callsTo_of_view`) through the texts' `TextView`s, reading
only the slots it checks.
-/

namespace Sbpf

instance (c : Code) : TextView c.text := TextView.ofChunks _ _ _
instance (c : Code) : TextView c.prog.text := TextView.ofChunks _ _ _
instance (main : Code) (cs : List Code) (sites : List (Nat × Nat)) :
    TextView (Code.local main cs sites).text := TextView.ofChunks _ _ _

/-- `TextView.decode_eq` as an equation of functions, to rewrite a decoder passed as an
argument (`layoutOk`). -/
theorem TextView.decode_fun (text : ByteArray) [v : TextView text] :
    decode text = decodeV v.size v.byte :=
  funext (TextView.decode_eq text)

/-! ## Where a program holds a code -/

/-- `p` holds the code `c` from slot `e`: every slot decodes the same, up to the `imm` of an
internal call (`slotMatch`). -/
def Contains (p : Program) (e : Nat) (c : Code) : Prop :=
  ∀ k < c.len, slotMatch (decode c.text k) (decode p.text (e + k)) = true

/-- `Contains`, with the texts read through decoders (for `decide`). -/
def containsV (dc dp : Nat → Option (Insn × Nat)) (e len : Nat) : Bool :=
  (List.range len).all fun k => slotMatch (dc k) (dp (e + k))

/-- `Contains` from its `Bool` form through the texts' views: `decide +kernel` proves the
hypothesis. -/
theorem contains_of_view (p : Program) [vp : TextView p.text] (e : Nat) (c : Code)
    (h : containsV (decodeV (TextView.size c.text) (TextView.byte c.text))
      (decodeV vp.size vp.byte) e c.len = true) : Contains p e c := by
  intro k hk
  rw [TextView.decode_eq c.text, TextView.decode_eq p.text]
  simp only [containsV, List.all_eq_true, List.mem_range] at h
  exact h k hk

/-- `CallsTo` through the text's view: `decide +kernel` proves the hypothesis. -/
theorem callsTo_of_view (p : Program) [vp : TextView p.text] (site t : Nat)
    (h : (match decodeV vp.size vp.byte site with
      | some (i, _) => i.isCall && ((site : Int) + 1 + i.imm.toInt == t)
      | none => false) = true) : CallsTo p site t := by
  rw [← TextView.decode_eq p.text] at h
  cases hd : decode p.text site with
  | none => rw [hd] at h; simp at h
  | some d =>
    obtain ⟨i, w⟩ := d
    rw [hd] at h
    simp only [Bool.and_eq_true, beq_iff_eq] at h
    exact ⟨i, w, hd, h.1, h.2⟩

/-! ## The harness: windows of a chunked text

`contains_of_view` reads each byte of `p` through its `TextView`; for the harness program the
kernel then looks a chunk of `Builtins.Generated.chunks` up for every byte it reads, which costs
about 4 MB and 10 ms a byte. `contains_of_chunks` reads the code's window of the text once
instead (`joinChunks`, a shift and a `%`), and decodes it as a small text of its own
(`decode_of_window`). -/

/-- The little-endian concatenation of chunks of `c` bytes. -/
def joinChunks (c : Nat) : List Nat → Nat
  | [] => 0
  | x :: xs => x + (joinChunks c xs <<< (8 * c))

theorem natByte_eq (n j : Nat) : natByte n j = (n / 2 ^ (8 * j) % 256).toUInt8 := by
  simp [natByte, Nat.shiftRight_eq_div_pow]

theorem low_byte {x y c i : Nat} (hi : i < c) :
    (x + y * 2 ^ (8 * c)) / 2 ^ (8 * i) % 256 = x / 2 ^ (8 * i) % 256 := by
  have hK : 2 ^ (8 * c) = 2 ^ (8 * i) * (256 * 2 ^ (8 * (c - i - 1))) := by
    rw [show (256 : Nat) = 2 ^ 8 from rfl, ← Nat.pow_add, ← Nat.pow_add]; congr 1; omega
  rw [hK, show y * (2 ^ (8 * i) * (256 * 2 ^ (8 * (c - i - 1)))) =
      (y * 2 ^ (8 * (c - i - 1))) * 256 * 2 ^ (8 * i) by
    simp only [Nat.mul_comm, Nat.mul_left_comm, Nat.mul_assoc],
    Nat.add_mul_div_right _ _ (Nat.two_pow_pos _), Nat.add_mul_mod_self_right]

theorem high_bytes {x y c i : Nat} (hx : x < 2 ^ (8 * c)) (hi : c ≤ i) :
    (x + y * 2 ^ (8 * c)) / 2 ^ (8 * i) = y / 2 ^ (8 * (i - c)) := by
  have h1 : (x + y * 2 ^ (8 * c)) / 2 ^ (8 * c) = y := by
    rw [Nat.add_mul_div_right _ _ (Nat.two_pow_pos _), Nat.div_eq_of_lt hx, Nat.zero_add]
  rw [show 8 * i = 8 * c + 8 * (i - c) by omega, Nat.pow_add, ← Nat.div_div_eq_div_mul, h1]

theorem natByte_joinChunks (c : Nat) (hc : 0 < c) :
    ∀ (cs : List Nat), (∀ x ∈ cs, x < 2 ^ (8 * c)) → ∀ i,
      natByte (joinChunks c cs) i = natByte (cs.getD (i / c) 0) (i % c)
  | [], _, i => by simp [joinChunks, natByte_eq]
  | x :: xs, h, i => by
    have hx := h x List.mem_cons_self
    have ih := natByte_joinChunks c hc xs (fun y hy => h y (List.mem_cons_of_mem _ hy))
    simp only [joinChunks, Nat.shiftLeft_eq]
    by_cases hi : i < c
    · rw [Nat.div_eq_of_lt hi, Nat.mod_eq_of_lt hi]
      simp only [List.getD_cons_zero, natByte_eq]
      rw [low_byte hi]
    · have hci : c ≤ i := by omega
      rw [Nat.div_eq_sub_div hc hci, Nat.mod_eq_sub_mod hci, List.getD_cons_succ, ← ih,
        natByte_eq, natByte_eq, high_bytes hx hci]

theorem natByte_window (N e L i : Nat) (hi : i < 8 * L) :
    natByte ((N >>> (64 * e)) % 2 ^ (64 * L)) i = natByte N (8 * e + i) := by
  rw [natByte_eq, natByte_eq, Nat.shiftRight_eq_div_pow]
  have hK : 2 ^ (64 * L) = 2 ^ (8 * i) * (256 * 2 ^ (64 * L - 8 * i - 8)) := by
    rw [show (256 : Nat) = 2 ^ 8 from rfl, ← Nat.pow_add, ← Nat.pow_add]; congr 1; omega
  rw [hK, Nat.mod_mul_right_div_self, Nat.mod_mod_of_dvd _ (Nat.dvd_mul_right 256 _),
    Nat.div_div_eq_div_mul, ← Nat.pow_add, show 8 * (8 * e + i) = 64 * e + 8 * i by omega]

theorem rawSlotV_congr {b1 b2 : Nat → UInt8} {p1 p2 : Nat}
    (h : ∀ j, j < 8 → b1 (8 * p1 + j) = b2 (8 * p2 + j)) : rawSlotV b1 p1 = rawSlotV b2 p2 := by
  have h0 := h 0 (by decide)
  have h1 := h 1 (by decide)
  have h2 := h 2 (by decide)
  have h3 := h 3 (by decide)
  have h4 := h 4 (by decide)
  have h5 := h 5 (by decide)
  have h6 := h 6 (by decide)
  have h7 := h 7 (by decide)
  simp only [Nat.add_zero] at h0
  unfold rawSlotV
  simp only [Nat.add_zero, h0, h1, h2, h3, h4, h5, h6, h7]

/-- A slot that decodes in a window of `L` slots whose bytes a text holds from slot `e` decodes
the same in the text, at `e` plus its slot. -/
theorem decode_of_window {text : ByteArray} {W e L k : Nat} {d : Insn × Nat}
    (hsize : 8 * (e + L) ≤ text.size)
    (hw : ∀ i, i < 8 * L → byteAt text (8 * e + i) = natByte W i)
    (hd : decodeV (8 * L) (natByte W) k = some d) : decode text (e + k) = some d := by
  have hs : ∀ m, m < L → rawSlot text (e + m) = rawSlotV (byteV (8 * L) (natByte W)) m := by
    intro m hm
    rw [rawSlot_eq_rawSlotV]
    apply rawSlotV_congr
    intro j hj
    rw [show 8 * (e + m) + j = 8 * e + (8 * m + j) by omega, hw _ (by omega)]
    simp only [byteV]
    rw [ite_eq_left_iff.mpr (fun h => absurd (by omega) h)]
  unfold decodeV at hd
  unfold decode
  by_cases hk : 8 * k + 8 ≤ 8 * L
  · have hk' : 8 * (e + k) + 8 ≤ text.size := by omega
    simp only [hk, hk', ite_true, hs k (by omega)] at hd ⊢
    by_cases hw2 : isWide (rawSlotV (byteV (8 * L) (natByte W)) k).opc = true
    · by_cases hk2 : 8 * (k + 1) + 8 ≤ 8 * L
      · have hk3 : 8 * (e + k + 1) + 8 ≤ text.size := by omega
        rw [show e + k + 1 = e + (k + 1) by omega, hs (k + 1) (by omega)]
        simp only [hw2, hk2, ite_true] at hd ⊢
        rw [show e + (k + 1) = e + k + 1 by omega]
        simp only [hk3, ite_true]
        exact hd
      · simp only [hw2, hk2, ite_true, ite_false] at hd
        split at hd <;> simp at hd
    · simp only [hw2, Bool.false_eq_true, ite_false] at hd ⊢
      exact hd
  · simp [hk] at hd

theorem slotMatch_mono {a o1 o2 : Option (Insn × Nat)} (h : ∀ x, o1 = some x → o2 = some x)
    (hm : slotMatch a o1 = true) : slotMatch a o2 = true := by
  cases a with
  | none => rfl
  | some d =>
    obtain ⟨i, w⟩ := d
    cases hc : i.isCall
    · rw [h _ (slotMatch_ord hm hc)]; simp [slotMatch, hc]
    · obtain ⟨m, hm'⟩ := slotMatch_call hm hc
      rw [h _ hm']; simp [slotMatch, hc]

theorem Array.getD_toList (cs : Array Nat) (i : Nat) : cs.getD i 0 = cs.toList.getD i 0 := by
  simp [Array.getD_eq_getD_getElem?, List.getD_eq_getElem?_getD]

/-- `Contains` for a program whose text is chunked (`ofChunks`, the harness program), from the
window of its bytes the code would take, computed once: `decide +kernel` proves the hypothesis
reading each chunk once (`contains_of_view` would look a chunk up for every byte). -/
theorem contains_of_chunks {p : Program} {cs : Array Nat} {C size e : Nat} (c : Code)
    (hp : p.text = ofChunks cs C size) (hC : 0 < C)
    (h : (decide (8 * (e + c.len) ≤ size) && cs.toList.all (· < 2 ^ (8 * C)) &&
      containsV (decodeV (TextView.size c.text) (TextView.byte c.text))
        (decodeV (8 * c.len) (natByte ((joinChunks C cs.toList >>> (64 * e)) % 2 ^ (64 * c.len))))
        0 c.len) = true) :
    Contains p e c := by
  simp only [Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at h
  obtain ⟨⟨hsize, hall⟩, hcv⟩ := h
  intro k hk
  rw [TextView.decode_eq c.text]
  simp only [containsV, List.all_eq_true, List.mem_range, Nat.zero_add] at hcv
  refine slotMatch_mono (fun x hx => decode_of_window ?_ ?_ hx) (hcv k hk)
  · rw [hp, size_ofChunks]; exact hsize
  · intro i hi
    rw [natByte_window _ _ _ _ hi, hp, byteAt_ofChunks, ite_eq_left_iff.mpr (fun h => absurd (by omega) h),
      natByte_joinChunks C hC _ (fun x hx => by simpa using hall x hx), Array.getD_toList]


/-! ## Layouts -/

theorem slotMatch_isSome {d o : Option (Insn × Nat)} (h : slotMatch d o = true)
    (hd : d.isSome = true) : o.isSome = true := by
  obtain ⟨⟨i, w⟩, rfl⟩ := Option.isSome_iff_exists.mp hd
  cases hc : i.isCall
  · rw [slotMatch_ord h hc]; rfl
  · obtain ⟨m, hm⟩ := slotMatch_call h hc
    rw [hm]; rfl

theorem slotMatch_trans {a b c : Option (Insn × Nat)} (h1 : slotMatch a b = true)
    (h2 : slotMatch b c = true) : slotMatch a c = true := by
  cases a with
  | none => rfl
  | some d =>
    obtain ⟨i, w⟩ := d
    cases hc : i.isCall
    · rw [slotMatch_ord h1 hc] at h2
      rw [slotMatch_ord h2 hc]
      simp [slotMatch, hc]
    · obtain ⟨m, rfl⟩ := slotMatch_call h1 hc
      have hc' : ({ i with imm := m } : Insn).isCall = true := hc
      obtain ⟨m', rfl⟩ := slotMatch_call h2 hc'
      simp [slotMatch, hc]

/-- The facts about a local program alone (decided once; see `Link.of_layout`): `localOk`, and
for each piece `x` (holding `codeOf x`, through the decoder `dc x`): it is not empty, its first
slot decodes, it matches the code slot by slot, and each internal call in it is listed in
`sites` as `(its slot, the start of the piece it calls)`. -/
def layoutOk (dq : Nat → Option (Insn × Nat)) (dc : Piece → Nat → Option (Insn × Nat))
    (codeLen : Piece → Nat) (ps : List Piece) (sites : List (Nat × Nat)) : Bool :=
  localOk dq ps &&
  ps.all fun x =>
    decide (0 < x.len) && x.len == codeLen x && (dc x 0).isSome &&
    (List.range x.len).all fun k =>
      slotMatch (dq (x.qs + k)) (dc x k) &&
      match dq (x.qs + k) with
      | some (i, _) => !i.isCall || ps.any fun y =>
          sites.contains (x.qs + k, y.qs) && ((x.qs : Int) + k + 1 + i.imm.toInt == y.qs)
      | none => true

theorem inProgram_of_decode {p : Program} {t : Nat} {d : Insn × Nat}
    (h : decode p.text t = some d) : inProgram p t = true := by
  have : 8 * t + 8 ≤ p.text.size := by
    unfold decode at h
    split at h
    · assumption
    · simp at h
  simp only [inProgram, decide_eq_true_eq]
  omega

/-- The `Link` of a local program `q` into `p`, from the facts about `q` alone (`layoutOk`),
`Contains` for each piece, and `CallsTo` for each internal call. -/
theorem Link.of_layout {q p : Program} {L : List (Piece × Nat)} (codeOf : Piece → Code)
    (sites : List (Nat × Nat))
    (hq : layoutOk (decode q.text) (fun x => decode (codeOf x).text) (fun x => (codeOf x).len)
      (L.map Prod.fst) sites = true)
    (hc : ∀ x ∈ L, Contains p x.2 (codeOf x.1))
    (hs : ∀ x ∈ L, ∀ y ∈ L, ∀ k < x.1.len, (x.1.qs + k, y.1.qs) ∈ sites →
      CallsTo p (x.2 + k) y.2) :
    Link q p L := by
  simp only [layoutOk, Bool.and_eq_true, List.all_eq_true, List.mem_range, decide_eq_true_eq,
    beq_iff_eq] at hq
  obtain ⟨hok, hps⟩ := hq
  have hpiece : ∀ x ∈ L, _ := fun x hx => hps x.1 (List.mem_map_of_mem hx)
  refine ⟨hok, fun x hx => (hpiece x hx).1.1.1, ?_, ?_, ?_⟩
  · intro x hx k hk
    obtain ⟨⟨⟨-, hlen⟩, -⟩, hall⟩ := hpiece x hx
    have h1 := (hall k hk).1
    have h2 := hc x hx k (by rw [← hlen]; exact hk)
    exact slotMatch_trans h1 h2
  · intro x hx k hk i w hd hcall
    obtain ⟨-, hall⟩ := hpiece x hx
    have h := (hall k hk).2
    rw [hd] at h
    simp only [hcall, Bool.not_true, Bool.false_or, List.any_eq_true, Bool.and_eq_true,
      List.elem_eq_mem, decide_eq_true_eq, beq_iff_eq] at h
    obtain ⟨y', hy', hsite, ht⟩ := h
    obtain ⟨y, hy, rfl⟩ := List.mem_map.mp hy'
    exact ⟨y, hy, ht, hs x hx y hy k hk hsite⟩
  · intro y hy
    obtain ⟨⟨⟨hpos, hlen⟩, hsome⟩, -⟩ := hpiece y hy
    have h := hc y hy 0 (by rw [← hlen]; exact hpos)
    obtain ⟨d, hd⟩ := Option.isSome_iff_exists.mp (slotMatch_isSome h hsome)
    rw [Nat.add_zero] at hd
    exact inProgram_of_decode hd

/-! ## Functions with one callee -/

/-- The pieces of `Code.local m [c] _`: `m` from slot 0 and `c` after it, at `e` and `e'` in
`p`. -/
def calleePieces (m c : Code) (e e' : Nat) : List (Piece × Nat) :=
  [(⟨0, m.len⟩, e), (⟨m.len, c.len⟩, e')]

/-- The facts about the local program `q` of a function `m` with one callee `c` (`m` from slot 0,
`c` after it) and the call sites `sites` of `m`, decided once by `leaf_ok`. -/
def CalleeOk (q : Program) (m c : Code) (sites : List Nat) : Prop :=
  layoutOk (decode q.text) (fun x => decode (if x.qs = 0 then m else c).text)
    (fun x => (if x.qs = 0 then m else c).len) [⟨0, m.len⟩, ⟨m.len, c.len⟩]
    (sites.map (·, m.len)) = true ∧ 0 < m.len ∧ ∀ k ∈ sites, k < m.len

/-- The `Link` of the local program of a function with one callee: `p` holds `m` at `e` and
`c` at `e'`, and each call site `k` of `m` at `e + k` calls `e'`. -/
theorem Link.of_callee {q p : Program} {m c : Code} {sites : List Nat}
    (hq : CalleeOk q m c sites) {e e' : Nat} (hm : Contains p e m) (hc : Contains p e' c)
    (hs : ∀ k ∈ sites, CallsTo p (e + k) e') : Link q p (calleePieces m c e e') := by
  obtain ⟨hl, hpos, hlt⟩ := hq
  have hne : m.len ≠ 0 := by omega
  refine Link.of_layout (fun x => if x.qs = 0 then m else c) _ hl ?_ ?_
  · intro x hx
    simp only [calleePieces, List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl
    · simpa using hm
    · simpa [hne] using hc
  · intro x hx y hy k hk hxy
    simp only [calleePieces, List.mem_cons, List.not_mem_nil, or_false] at hx hy
    obtain ⟨k', hk', hkk⟩ := List.mem_map.mp hxy
    simp only [Prod.mk.injEq] at hkk
    obtain ⟨h1, h2⟩ := hkk
    have := hlt k' hk'
    rcases hy with rfl | rfl
    · simp at h2; omega
    · rcases hx with rfl | rfl
      · simp only [Nat.zero_add] at h1 ⊢
        rw [← h1]; exact hs k' hk'
      · simp at h1; omega

/-! ## Leaves -/

/-- The facts about a leaf's code alone (`layoutOk` with one piece and no call), decided once
for each builtin by `leaf_ok`. -/
def Code.LeafOk (c : Code) : Prop :=
  layoutOk (decode c.prog.text) (fun _ => decode c.text) (fun _ => c.len) [⟨0, c.len⟩] [] = true

theorem Code.link_leaf {c : Code} (hc : c.LeafOk) {p : Program} {e : Nat} (h : Contains p e c) :
    Link c.prog p [(⟨0, c.len⟩, e)] :=
  Link.of_layout (fun _ => c) [] hc (fun x hx => by
      simp only [List.mem_singleton] at hx; subst hx; exact h)
    (fun _ _ _ _ _ _ hs => absurd hs (List.not_mem_nil))

/-- A leaf's `Verified` at slot 0 of its code holds wherever a program holds the code. -/
theorem Verified.at_leaf {c : Code} (hc : c.LeafOk) {p : Program} {e : Nat} (h : Contains p e c)
    {sp : Spec} (hfree : sp.PcFree) (hv : Verified c.prog 0 sp) : Verified p e sp :=
  Verified.reloc (x := (⟨0, c.len⟩, e)) (c.link_leaf hc h) (List.mem_singleton_self _) hfree hv

/-- A leaf's `Satisfies` at slot 0 of its code holds wherever a program holds the code. -/
theorem Satisfies.at_leaf {c : Code} (hc : c.LeafOk) {p : Program} {e : Nat}
    (h : Contains p e c) {sp : Spec} (hfree : sp.PcFree) (hv : Satisfies c.prog 0 sp) :
    Satisfies p e sp :=
  Satisfies.reloc (x := (⟨0, c.len⟩, e)) (c.link_leaf hc h) (List.mem_singleton_self _) hfree hv

/-- A run of a leaf's code from slot 0 that faults without reading the text faults the same way
wherever a program holds the code: from `t`, the entry state `s` at slot `e`. -/
theorem runRet_at_leaf {c : Code} (hc : c.LeafOk) {p : Program} {e : Nat} (h : Contains p e c)
    {s t : State} (hpc : s.pc = 0) (hne : s.frames ≠ []) (ht : t = { s with pc := e }) {n : Nat}
    {f : Fault} (hr : (runRet c.prog n s).faultOf = some f) (hf : TextIndep f) :
    (runRet p n t).isFault = true := by
  rw [ht, runRet_reloc (x := (⟨0, c.len⟩, e)) (c.link_leaf hc h) (List.mem_singleton_self _) hpc
    hne (Step.eq_fault hr) hf]
  rfl

end Sbpf

/-- Decide `Code.LeafOk` (or a `layoutOk` goal) through the texts' views. -/
macro "leaf_ok" : tactic => `(tactic| (
  simp only [Sbpf.Code.LeafOk, Sbpf.CalleeOk, Sbpf.TextView.decode_fun]
  set_option maxRecDepth 100000 in decide +kernel))

/-- `Spec.PcFree` of a spec that never mentions `pc` (every builtin spec): each part is the
same term at both entry slots. -/
macro "pc_free" : tactic => `(tactic|
  exact fun _ _ => ⟨Iff.rfl, fun _ => Iff.rfl, rfl, rfl⟩)

open Lean Elab Tactic Meta in
/-- `decide` a goal about a state at a variable slot (a witness at entry `e`, the feasibility
of a spec at `e`) that does not depend on the slot: every free `Nat` of the goal is replaced
by `0` (the kernel checks that the two goals are the same), then `decide`. -/
elab "decide_pc" : tactic => do
  let g ← getMainGoal
  let t ← instantiateMVars (← g.getType)
  let mut t' := t
  for d in (← getLCtx) do
    if d.isImplementationDetail then continue
    if t'.containsFVar d.fvarId then
      if (← whnfR d.type).isConstOf ``Nat then
        t' := t'.replaceFVar (mkFVar d.fvarId) (mkNatLit 0)
  let g' ← g.replaceTargetDefEq t'
  replaceMainGoal [g']
  evalTactic (← `(tactic| decide))
