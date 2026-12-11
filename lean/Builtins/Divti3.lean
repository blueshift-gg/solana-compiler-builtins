import Builtins.Divti3.Spec
import Builtins.Divti3.Lemmas
import Builtins.Divti3.Worst
import Builtins.Udivti3.Mag
import Builtins.Float.Entry
import Builtins.NoVacuity
import Builtins.Correct
import Sbpf.VcgenTac

/-!
# `__divti3`: i128 division (proved)

ABI (the harness wrapper's call site, as for `__udivti3`): `a = r2:r1` (hi:lo), `b = r4:r3`,
the quotient in `r2:r0`.

`__divti3` takes the magnitudes of `a` and `b` (negating each negative one on its halves:
`lo' = -lo`, `hi' = -hi` or `-1 - hi` by whether `lo = 0`), calls the proved `__udivti3` on them,
and negates the quotient the same way when the signs differ. It is 24 instructions and one
nested `call`, so it writes no memory of its own; its `pre` gives what the call needs
(`Builtins/Divti3/Spec.lean`).

Proof: `impl` runs the 27 paths with `vcgen_tac`'s symbolic execution, the nested call
summarized by `__udivti3`'s proved spec on `i128` magnitudes (`Udivti3.satisfiesMag`,
`Builtins/Udivti3/Mag.lean`, with its post flipped, `udivSpec`, so that `simp` rewrites the
quotient into the returned registers): `r2:r0 = a.sdiv b`, core's signed division
(`BitVec.sdiv`: the magnitudes' quotient, negated when the signs differ). `neg_append` reads
the bytecode's negations, `msb_append` and `nonneg_iff` its sign tests, `hi_le_of_msb_false`,
`neg_hi_le` and `notneg_hi_le` the magnitudes' high words, at most `2^63`, that `specMag`
needs (`Builtins/Divti3/Lemmas.lean`). Then `ofInt_tdiv` (core's `BitVec.toInt_sdiv`) turns
`a.sdiv b` into `Int.tdiv` wrapped to 128 bits, the spec's post.

**CU bound** (259, tight): the wrapper's path plus `__udivti3`'s bound on the magnitudes.
`__udivti3` costs at most 244, but at most 241 on magnitudes (`n_hi ≤ 2^63`: its first digit
loop then takes at most one correction, `kle1`), and at most 240 when the quotient's low
word is 0 (off its quotient paths, `qb_le_lo`), which `udivSpec`'s bound states. The
wrapper's paths cost at most 18 with a nonzero low word: two of its three negations (the
signs differ, so `a` or `b` is negative, but not both), one of them on a zero low half;
and 19 with a zero low word (the quotient's negation costs one more): 18 + 241 = 19 + 240 =
259. The paths with all three negations (24 CUs) are infeasible, and `impl` rules them out.

259 is reached: `a = i128::MIN` over `b = 0x40242031_ec2ca713651d06ec` costs 259
(`Builtins/Divti3/Worst.lean`: `__udivti3` 241, the wrapper 18), and `divti3_not_cu258`
refutes every bound below it.

No vacuity: `divti3_not_wrong_post` refutes the post with the quotient plus one (on
`-7 / 2 = -3`).
-/

open Sbpf

namespace Builtins.Divti3

/-- The entry slot of `__udivti3`. -/
def udivEntry : Nat := (Generated.entry "udivti3").getD 0

/-- `__udivti3`'s proved spec with its post flipped (`quotient = r2:r0`), so that `simp`
rewrites the quotient into the returned registers. -/
def udivSpec : Spec :=
  { Udivti3.specMag with
    post := fun s s' => (s.regs 2 ++ s.regs 1) / (s.regs 4 ++ s.regs 3) = s'.regs 2 ++ s'.regs 0
    cuBound := fun s =>
      if ((s.regs 2 ++ s.regs 1) / (s.regs 4 ++ s.regs 3)).setWidth 64 = 0#64 then 240 else 241 }

theorem udiv_sat : Satisfies Generated.program udivEntry udivSpec :=
  Udivti3.satisfiesMag.mono (fun _ h => h) (fun _ _ _ h => h.symm) (fun _ _ _ h => h)
    (fun s _ => Udivti3.qb_le_lo s)

/-- The nested call (slot `e + 14`) summarized by `__udivti3`'s spec. -/
def annot : Annot Generated.program where
  calls j := if j = entry + 14 then some ⟨udivEntry, udivSpec, udiv_sat⟩ else none

/-- The bytecode spec: `r2:r0 = a.sdiv b`. -/
def implSpec : Spec := { spec with post := fun s s' => s'.regs 2 ++ s'.regs 0 = (A s).sdiv (B s) }

set_option maxHeartbeats 1000000 in
/-- `__divti3` returns `a.sdiv b` within 259 CUs. -/
theorem impl : Satisfies Generated.program entry implSpec := by
  vcgen_unfold (a := annot) [implSpec, spec, annot, entry, udivEntry, udivSpec, Udivti3.specMag,
    Udivti3.spec, A, B, FrameOk, Udivmod128.DivPre]
  vcgen_split
  vcgen_destruct
  all_goals (try simp only [nonneg_iff, nonneg_false, BitVec.msb_xor] at *)
  all_goals vcgen_destruct
  all_goals first
    | omega
    | (exfalso; apply lo_zero_contra <;> with_reducible assumption)
    | exact ⟨_, rfl⟩
    | exact ⟨_, ‹_ = v3Regions _›⟩
    | (simp_all [BitVec.sdiv_eq, msb_append, neg_append]; done)
    | bv_omega
    | (simp only [BitVec.msb_eq_decide, decide_eq_true_eq, decide_eq_false_iff_not] at *; bv_omega)

/-- Every call entry with a free call level meets the `pre`. -/
theorem pre_of_callEntry {s : State} (h : CallEntry Generated.program s)
    (hd : s.frames.length + 1 < maxCallDepth) : spec.pre s := by
  refine ⟨hd, ?_, callEntry_frameOk h⟩
  obtain ⟨-, -, hr10, -⟩ := h
  have hm : mmStackStart.toNat = 0x200000000 := rfl
  rw [hr10, BitVec.toNat_add, hm, BitVec.toNat_ofNat]
  simp only [stackFrameSize, stackEnd, maxCallDepth] at hd ⊢
  omega

end Builtins.Divti3

namespace Builtins

open Builtins.Divti3

-- The extraction found the entry (otherwise the proofs would be about slot 0, the
-- `getD` default).
#guard (Builtins.Generated.entry "divti3").isSome

/-- The semantics of `__divti3`, the same for every build: `Divti3.spec` without its bound
(`Builtins/Correct.lean`). -/
def divti3Sem : SemSpec := Divti3.spec.sem

/-- `__divti3` meets its spec, non-vacuously. -/
theorem divti3_verified :
    Verified Builtins.Generated.program ((Builtins.Generated.entry "divti3").getD 0)
      (divti3Sem.withBound Divti3.spec.cuBound) :=
  show Verified Generated.program entry Divti3.spec from {
  sat := impl.mono (fun _ h => h)
    (fun s s' _ h => by
      show s'.regs 2 ++ s'.regs 0 = BitVec.ofInt 128 ((A s).toInt.tdiv (B s).toInt)
      rw [ofInt_tdiv]; exact h)
    (fun _ _ _ h => h) (fun _ _ => Nat.le_refl _)
  feasible := Float.feasible_of_entryState (cu := 259)
    (pre_of_callEntry (Float.entryState_callEntry _ _ _) (by decide)) (Nat.le_refl _)
  cuIndep := fun _ _ => rfl }

/-- Every build of `__divti3` must meet `divti3Sem`: this one does (within the harness bound). -/
theorem divti3_correct :
    Correct Builtins.Generated.program ((Builtins.Generated.entry "divti3").getD 0) divti3Sem :=
  divti3_verified.correct

/-- The post's quotient is exact (no wrap) on every input Rust divides: all but
`i128::MIN / -1` (`b = 0` gives `Int.tdiv a 0 = 0`). -/
theorem divti3_toInt (a b : BitVec 128) (h : a ≠ BitVec.intMin 128 ∨ b ≠ -1#128) :
    (BitVec.ofInt 128 (a.toInt.tdiv b.toInt)).toInt = a.toInt.tdiv b.toInt := by
  rw [ofInt_tdiv, BitVec.toInt_sdiv_of_ne_or_ne a b h]

/-! ## No vacuity -/

/-- `-7 / 2` (`a = r2:r1 = -7`, `b = r4:r3 = 2`): the quotient is `-3`. -/
def divti3Witness : State :=
  argState Divti3.entry 259 0xfffffffffffffff9#64 0xffffffffffffffff#64 2#64 0#64

/-- The quotient plus one. -/
def divti3PostPlusOne (s s' : State) : Prop :=
  s'.regs 2 ++ s'.regs 0 = BitVec.ofInt 128 ((A s).toInt.tdiv (B s).toInt) + 1#128

theorem divti3_not_wrong_post :
    ¬ Correct Builtins.Generated.program ((Builtins.Generated.entry "divti3").getD 0)
      { divti3Sem with post := divti3PostPlusOne } :=
  have hp : Divti3.spec.pre divti3Witness :=
    pre_of_callEntry (argState_callEntry Generated.program _ _ _ _ _ _) (by decide)
  Correct.refute_post (sp := Divti3.spec) divti3_verified.sat divti3_verified.cuIndep divti3Witness
    (fun _ => hp) (fun _ => hp) rfl (argState_frames _ _ _ _ _ _) fun _ s' h h' => by
      simp only [Divti3.spec, divti3PostPlusOne] at h h'
      rw [h] at h'
      simp at h'

/-- The bound is tight: the costliest input (`Builtins/Divti3/Worst.lean`) runs out of 258
CUs, so no bound below 259 holds. -/
theorem divti3_not_cu258 :
    ¬ Satisfies Builtins.Generated.program ((Builtins.Generated.entry "divti3").getD 0)
      { Divti3.spec with cuBound := fun _ => 258 } :=
  Satisfies.refute_fault (Divti3.Worst.witness 258)
    (pre_of_callEntry (argState_callEntry Generated.program _ _ _ _ _ _) (by decide)) rfl
    (argState_frames _ _ _ _ _ _) (Nat.le_refl _) Divti3.Worst.faults

/-- No bound below 258 holds either (`divti3_not_cu258`; the costliest input found before the
bound was tight cost 258). -/
theorem divti3_not_cu257 :
    ¬ Satisfies Builtins.Generated.program ((Builtins.Generated.entry "divti3").getD 0)
      { Divti3.spec with cuBound := fun _ => 257 } := fun h =>
  divti3_not_cu258 (h.mono (fun _ h => h) (fun _ _ _ h => h) (fun _ _ _ h => h)
    (fun _ _ => Nat.le_succ 257))

end Builtins
