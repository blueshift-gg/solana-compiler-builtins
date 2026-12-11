import Builtins.Modti3.Spec
import Builtins.Modti3.Worst
import Builtins.Divti3.Lemmas
import Builtins.Umodti3.Mag
import Builtins.Float.Entry
import Builtins.NoVacuity
import Builtins.Correct
import Sbpf.VcgenTac

/-!
# `__modti3`: i128 remainder (proved)

ABI (the harness wrapper's call site, as for `__umodti3`): `a = r2:r1` (hi:lo), `b = r4:r3`,
the remainder in `r2:r0`.

`__modti3` takes the magnitudes of `a` and `b` (negating each negative one on its halves:
`lo' = -lo`, `hi' = -hi` or `-1 - hi` by whether `lo = 0`), calls the proved `__umodti3` on them,
and negates the remainder the same way when `a` is negative. It is 23 instructions and one
nested `call`, so it writes no memory of its own; its `pre` gives what the call needs
(`Builtins/Modti3/Spec.lean`).

Proof: `impl` runs the 27 paths with `vcgen_tac`'s symbolic execution, the nested call
summarized by `__umodti3`'s proved spec with its CU potentials' bound (`Umodti3.satisfiesT`,
`Builtins/Umodti3/Mag.lean`), on `i128` magnitudes (`n ≤ 2^127`), its post flipped
(`umodSpec`, so that `simp` rewrites the remainder into the returned registers): `r2:r0 =
a.srem b`, core's signed remainder (`BitVec.srem`: the magnitudes' remainder, negated when
`a` is negative). The lemmas are `__divti3`'s (`Builtins/Divti3/Lemmas.lean`). Then core's
`BitVec.toInt_srem` gives the spec's post, `Int.tmod`, exactly.

**CU bound** (271, tight): the wrapper's path plus `__umodti3`'s bound on the magnitudes. The
wrapper's paths cost at most 20 plus one for each zero low word among the magnitudes `n`,
`d` and the remainder (each negation costs one more on a zero low word; all three negations
run when `a` and `b` are negative). `__umodti3` costs at most 253, and on magnitudes at most
251 minus one for each of them (`Umodti3.Uw`, `T37_le_uw`): 250 (its first digit loop takes
at most one correction), 249 when `n < 2^127` (`clz(d_hi) = 33` then never takes the 64-bit
quotient path), 239 when `d_lo = 0` (no correction in that loop), and 245 for `n = 2^127`
with a remainder whose low word is 0 (no costliest final correction). So every path costs
at most 271.

271 is reached: `a = i128::MIN` over `b = -0x40242031_ec2ca713651d06ec` costs 271
(`Builtins/Modti3/Worst.lean`: `__umodti3` 250, the wrapper 21), and `modti3_not_cu270`
refutes every bound below it.

No vacuity: `modti3_not_wrong_post` refutes the post with the remainder plus one (on
`-7 % 2 = -1`).
-/

open Sbpf Builtins.Divti3

namespace Builtins.Modti3

/-- The entry slot of `__umodti3`. -/
def umodEntry : Nat := (Generated.entry "umodti3").getD 0

/-- `__umodti3`'s proved spec with its post flipped (`remainder = r2:r0`), so that `simp`
rewrites the remainder into the returned registers. -/
def umodSpec : Spec :=
  { Umodti3.specT with
    pre := fun s => Udivmod128.DivPre s ∧ (s.regs 2).toNat ≤ 2 ^ 63 ∧
      ((s.regs 2).toNat = 2 ^ 63 → s.regs 1 = 0#64)
    post := fun s s' => (s.regs 2 ++ s.regs 1) % (s.regs 4 ++ s.regs 3) = s'.regs 2 ++ s'.regs 0
    cuBound := Umodti3.Uw }

theorem umod_sat : Satisfies Generated.program umodEntry umodSpec :=
  Umodti3.satisfiesT.mono (fun _ h => h.1) (fun _ _ _ h => h.symm) (fun _ _ _ h => h)
    (fun s h => Umodti3.T37_le_uw s h.2.1 h.2.2)

/-- The nested call (slot `e + 14`) summarized by `__umodti3`'s spec. -/
def annot : Annot Generated.program where
  calls j := if j = entry + 14 then some ⟨umodEntry, umodSpec, umod_sat⟩ else none

/-- The bytecode spec: `r2:r0 = a.srem b`. -/
def implSpec : Spec := { spec with post := fun s s' => s'.regs 2 ++ s'.regs 0 = (A s).srem (B s) }

set_option maxHeartbeats 1000000 in
/-- `__modti3` returns `a.srem b` within 271 CUs. -/
theorem impl : Satisfies Generated.program entry implSpec := by
  vcgen_unfold (a := annot) [implSpec, spec, annot, entry, umodEntry, umodSpec, Umodti3.specT,
    Umodti3.spec, Umodti3.Uw, A, B, FrameOk, Udivmod128.DivPre]
  vcgen_split
  vcgen_destruct
  all_goals (try simp only [nonneg_iff, nonneg_false] at *)
  all_goals vcgen_destruct
  all_goals first
    | omega
    | (exfalso; apply lo_zero_contra <;> with_reducible assumption)
    | (exfalso; apply lo_nonzero_contra <;> with_reducible assumption)
    | exact ⟨_, rfl⟩
    | exact ⟨_, ‹_ = v3Regions _›⟩
    | (simp_all [BitVec.srem_eq, msb_append, neg_append]; done)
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

end Builtins.Modti3

namespace Builtins

open Builtins.Modti3

-- The extraction found the entry (otherwise the proofs would be about slot 0, the
-- `getD` default).
#guard (Builtins.Generated.entry "modti3").isSome

/-- The semantics of `__modti3`, the same for every build: `Modti3.spec` without its bound
(`Builtins/Correct.lean`). -/
def modti3Sem : SemSpec := Modti3.spec.sem

/-- `__modti3` meets its spec, non-vacuously. -/
theorem modti3_verified :
    Verified Builtins.Generated.program ((Builtins.Generated.entry "modti3").getD 0)
      (modti3Sem.withBound Modti3.spec.cuBound) :=
  show Verified Generated.program entry Modti3.spec from {
  sat := impl.mono (fun _ h => h)
    (fun s s' _ h => by
      show (s'.regs 2 ++ s'.regs 0).toInt = (A s).toInt.tmod (B s).toInt
      rw [h, BitVec.toInt_srem])
    (fun _ _ _ h => h) (fun _ _ => Nat.le_refl _)
  feasible := Float.feasible_of_entryState (cu := 271)
    (pre_of_callEntry (Float.entryState_callEntry _ _ _) (by decide)) (Nat.le_refl _)
  cuIndep := fun _ _ => rfl }

/-- Every build of `__modti3` must meet `modti3Sem`: this one does (within the harness bound). -/
theorem modti3_correct :
    Correct Builtins.Generated.program ((Builtins.Generated.entry "modti3").getD 0) modti3Sem :=
  modti3_verified.correct

/-! ## No vacuity -/

/-- `-7 % 2` (`a = r2:r1 = -7`, `b = r4:r3 = 2`): the remainder is `-1`. -/
def modti3Witness : State :=
  argState Modti3.entry 271 0xfffffffffffffff9#64 0xffffffffffffffff#64 2#64 0#64

/-- The remainder plus one. -/
def modti3PostPlusOne (s s' : State) : Prop :=
  (s'.regs 2 ++ s'.regs 0).toInt = (A s).toInt.tmod (B s).toInt + 1

theorem modti3_not_wrong_post :
    ¬ Correct Builtins.Generated.program ((Builtins.Generated.entry "modti3").getD 0)
      { modti3Sem with post := modti3PostPlusOne } :=
  have hp : Modti3.spec.pre modti3Witness :=
    pre_of_callEntry (argState_callEntry Generated.program _ _ _ _ _ _) (by decide)
  Correct.refute_post (sp := Modti3.spec) modti3_verified.sat modti3_verified.cuIndep modti3Witness
    (fun _ => hp) (fun _ => hp) rfl (argState_frames _ _ _ _ _ _) fun _ s' h h' => by
      simp only [Modti3.spec, modti3PostPlusOne] at h h'
      rw [h] at h'
      omega

/-- The bound is tight: the costliest input (`Builtins/Modti3/Worst.lean`) runs out of 270
CUs, so no bound below 271 holds. -/
theorem modti3_not_cu270 :
    ¬ Satisfies Builtins.Generated.program ((Builtins.Generated.entry "modti3").getD 0)
      { Modti3.spec with cuBound := fun _ => 270 } :=
  Satisfies.refute_fault (Modti3.Worst.witness 270)
    (pre_of_callEntry (argState_callEntry Generated.program _ _ _ _ _ _) (by decide)) rfl
    (argState_frames _ _ _ _ _ _) (Nat.le_refl _) Modti3.Worst.faults

/-- No bound below 270 holds either (`modti3_not_cu270`; the costliest input found before the
bound was tight cost 270). -/
theorem modti3_not_cu269 :
    ¬ Satisfies Builtins.Generated.program ((Builtins.Generated.entry "modti3").getD 0)
      { Modti3.spec with cuBound := fun _ => 269 } := fun h =>
  modti3_not_cu270 (h.mono (fun _ h => h) (fun _ _ _ h => h) (fun _ _ _ h => h)
    (fun _ _ => Nat.le_succ 269))

end Builtins
