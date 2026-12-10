import Sbpf.VcgenTac
import Builtins.Generated.Program
import Builtins.Generated.Entries
import Builtins.Float.Entry
import Builtins.Lemmas.Mul64
import Builtins.NoVacuity
import Builtins.Multi3.Spec
import Builtins.Correct

/-!
# `__multi3`: 128-bit multiplication (proved)

## ABI

From the harness wrapper's call site (`llvm-objdump -d` of
`program-test/target/bpfel-unknown-none/release/libprogram_test.so`, the `call` that
`Generated/Entries.lean` records for `multi3`):

```
r1 = *(u64 *)(r10 - 0x30)     ; a, low word
r2 = *(u64 *)(r10 - 0x28)     ; a, high word
r3 = *(u64 *)(r10 - 0x40)     ; b, low word
r4 = *(u64 *)(r10 - 0x38)     ; b, high word
call __multi3
*(u64 *)(r10 - 0x18) = r2     ; result, high word
*(u64 *)(r10 - 0x20) = r0     ; result, low word
```

So an `i128`/`u128` argument is passed in two registers, low word first:
`a = r2:r1`, `b = r4:r3`, and the result comes back in `r2:r0` (high:low), the
`u128` at `r10 - 0x20` being little-endian (`r0` at the lower address). The brief
expected `r0:r1` or a return slot, but the bytecode returns the high word in `r2`.

## The bytecode

Slots `e .. e + 35` of `Builtins.Generated.program` (`e = multi3Entry`), 36 instructions, straight-line
(no branch, call, load or store), compiler-rt's `__mulddi3` for the low words plus
the two cross products for the high word. With `a0`/`a1` the low/high 32-bit limbs
of `r1`, `b0`/`b1` those of `r3`:

```
r5 = r2 * r3                   ; ah·bl
r0 = r1 >> 32                  ; a1
r6 = r3 >> 32                  ; b1
r2 = b1 * a1 + ah·bl + bh·al   ; (r4 *= r1 is bh·al)
r3 = b0, r4 = b0 * a1, r1 = a0, r3 = b0 * a0
r0 = t = (b0·a0 >> 32) + b0·a1     ; fits in 64 bits
r2 += t >> 32
r0 = u = (t mod 2^32) + b1·a0      ; fits in 64 bits
r2 += u >> 32
r0 = (u << 32) | (b0·a0 mod 2^32)
exit
```

## Spec

`multi3Spec`: no precondition; on return `r2 ++ r0 = (r2 ++ r1) * (r4 ++ r3)` as
`BitVec 128` (that is, `(a * b) mod 2^128`); an empty footprint (the function stores
nothing, and `AbiOk` lets only its stack scratch change); and exactly 36 CUs, the
length of the only path (1 CU per instruction, the `exit` included).

The 52 CU `multi3` baseline of the harness counts the whole timed window: the
argument loads, the `call`, the callee, the result stores and the CU syscall around
them. The callee alone, from its first instruction through its `exit`, is 36.

## Proof

`vcgen_tac` executes the 36 instructions symbolically and closes everything but
the final equation, which is nonlinear. `multi3_core` proves that equation from
`Lemmas/Mul64.lean`: the four 32×32 limb products and the two cross products become
atoms, `mul_limbs` and `mul_double_mod` state the two nonlinear facts about them,
and `omega` checks the carry chain.

## No vacuity

Semantic checks, from the run itself (`Sbpf/NoVacuity.lean`): `multi3_run_example`
pins the result of a concrete run to the product computed outside Lean;
`multi3_not_wrong_post` refutes the post with the product plus one; `multi3_cu_exact`
shows that every run takes exactly 36 CUs, so `multi3_not_cu35` refutes the bound 35.

Every slot is relative to `e`, so a build that moves the function but leaves its bytes
alone needs no change here.
-/

namespace Builtins

open Sbpf Builtins.Mul64

/-- The final equation of `__multi3`, in the form symbolic execution leaves it: the
high word `r2` and the low word `r0` the bytecode computes from `al = r1`, `ah = r2`,
`bl = r3`, `bh = r4` form the 128-bit product.

The statement is spelled exactly as `vcgen_unfold` leaves the goal (so that
`multi3_satisfies` can close it with `exact` at reducible transparency); a change to the
bytecode or to the simp set changes it. Reading it with `lo x = x <<< 32 >>> 32` (low
32-bit limb) and `hi x = x >>> 32` (high limb), and the limb products
`p00 = lo bl * lo al`, `p01 = lo bl * hi al`, `p10 = hi bl * lo al`, `p11 = hi bl * hi al`:

* `t = hi p00 + p01` (the middle sum of `__mulddi3`, at most `2^64 - 2^32`),
* `u = lo t + p10`,
* high word: `p11 + ah * bl + bh * al + hi t + hi u` (the first three terms are the
  `r4 *= r1`, `r5 = r2 * r3` cross products, added to `b1 * a1`),
* low word: `(u <<< 32) ||| lo p00`.

The proof below follows that reading: the six products become atoms, with their `Nat`
values (`e00 .. e11`, `q1`, `q2`) and size bounds (`b00 .. b10`). -/
theorem multi3_core (al ah bl bh : BitVec 64) :
    (bl >>> 32 * al >>> 32 + ah * bl + bh * al +
          ((bl <<< 32 >>> 32 * al <<< 32 >>> 32) >>> 32 + bl <<< 32 >>> 32 * al >>> 32) >>> 32 +
        (((bl <<< 32 >>> 32 * al <<< 32 >>> 32) >>> 32 + bl <<< 32 >>> 32 * al >>> 32)
            <<< 32 >>> 32 + bl >>> 32 * al <<< 32 >>> 32) >>> 32) ++
      ((((bl <<< 32 >>> 32 * al <<< 32 >>> 32) >>> 32 + bl <<< 32 >>> 32 * al >>> 32)
            <<< 32 >>> 32 + bl >>> 32 * al <<< 32 >>> 32) <<< 32 |||
        (bl <<< 32 >>> 32 * al <<< 32 >>> 32) <<< 32 >>> 32) =
    (ah ++ al) * (bh ++ bl) := by
  -- Limb bounds and the six products, as atoms with their exact values.
  have hl := toNat_lo32_lt al; have hh := toNat_hi32_lt al
  have hl' := toNat_lo32_lt bl; have hh' := toNat_hi32_lt bl
  have e00 : (bl <<< 32 >>> 32 * al <<< 32 >>> 32).toNat =
      al.toNat % 2 ^ 32 * (bl.toNat % 2 ^ 32) := by
    rw [toNat_limb_mul hl' hl, toNat_lo32, toNat_lo32, Nat.mul_comm]
  have e01 : (bl <<< 32 >>> 32 * al >>> 32).toNat = al.toNat / 2 ^ 32 * (bl.toNat % 2 ^ 32) := by
    rw [toNat_limb_mul hl' hh, toNat_lo32, toNat_hi32, Nat.mul_comm]
  have e10 : (bl >>> 32 * al <<< 32 >>> 32).toNat = al.toNat % 2 ^ 32 * (bl.toNat / 2 ^ 32) := by
    rw [toNat_limb_mul hh' hl, toNat_hi32, toNat_lo32, Nat.mul_comm]
  have e11 : (bl >>> 32 * al >>> 32).toNat = al.toNat / 2 ^ 32 * (bl.toNat / 2 ^ 32) := by
    rw [toNat_limb_mul hh' hh, toNat_hi32, toNat_hi32, Nat.mul_comm]
  have q1 : (ah * bl).toNat = ah.toNat * bl.toNat % 2 ^ 64 := BitVec.toNat_mul _ _
  have q2 : (bh * al).toNat = al.toNat * bh.toNat % 2 ^ 64 := by
    rw [BitVec.toNat_mul, Nat.mul_comm]
  -- Limb products are at most `(2^32 - 1)^2`, so no partial sum below wraps.
  have b00 := limb_mul_le (Nat.mod_lt al.toNat (Nat.two_pow_pos 32))
    (Nat.mod_lt bl.toNat (Nat.two_pow_pos 32))
  have b01 := limb_mul_le (div_lt_of_lt_mul al.isLt) (Nat.mod_lt bl.toNat (Nat.two_pow_pos 32))
  have b10 := limb_mul_le (Nat.mod_lt al.toNat (Nat.two_pow_pos 32)) (div_lt_of_lt_mul bl.isLt)
  -- The two nonlinear facts: limbs of `al·bl`, and `a·b mod 2^128` from the words.
  have hm := mul_limbs al.toNat bl.toNat 32
  have hd := mul_double_mod ah.toNat al.toNat bh.toNat bl.toNat 64
  generalize bl <<< 32 >>> 32 * al <<< 32 >>> 32 = p00 at *
  generalize bl <<< 32 >>> 32 * al >>> 32 = p01 at *
  generalize bl >>> 32 * al <<< 32 >>> 32 = p10 at *
  generalize bl >>> 32 * al >>> 32 = p11 at *
  generalize ah * bl = c1 at *
  generalize bh * al = c2 at *
  rw [or_lo32_eq_add _ _ (by rw [BitVec.toNat_shiftLeft, Nat.shiftLeft_eq]; omega)]
  apply BitVec.eq_of_toNat_eq
  rw [toNat_append_eq, toNat_mul_append]
  simp only [toNat_add', toNat_hi32, BitVec.toNat_shiftLeft, Nat.shiftLeft_eq]
  have := al.isLt; have := bl.isLt
  omega

/-- `__multi3` meets `multi3Spec`. -/
theorem multi3_satisfies : Satisfies Generated.program multi3Entry multi3Spec := by
  vcgen_unfold [multi3Spec, multi3Entry]
  -- `simp` distributed `<<< 32` over two sums; undo it to match `multi3_core`.
  simp only [← BitVec.shiftLeft_add_distrib]
  with_reducible exact multi3_core _ _ _ _

/-- The semantics of `__multi3`, the same for every build: `multi3Spec` without its bound
(`Builtins/Correct.lean`). -/
def multi3Sem : SemSpec := multi3Spec.sem

theorem multi3_verified :
    Verified Generated.program multi3Entry (multi3Sem.withBound multi3Spec.cuBound) :=
  ⟨multi3_satisfies, Float.feasible_of_entryState (cu := 36) (callEntry_frameOk (Float.entryState_callEntry Generated.program _ _)) (Nat.le_refl _),
    fun _ _ => rfl⟩

/-- Every build of `__multi3` must meet `multi3Sem`: this one does (within the harness bound). -/
theorem multi3_correct : Correct Generated.program multi3Entry multi3Sem :=
  multi3_verified.correct

/-! ## No vacuity

All four are about the run (`Satisfies.refute`), not about a tactic failing. -/

/-- Every run of `__multi3` takes exactly 36 CUs (it is straight-line). -/
def multi3CuSpec : Spec :=
  { multi3Spec with pre := fun s => 36 ≤ s.cu, post := fun s s' => s'.cu + 36 = s.cu }

theorem multi3_cu_exact : Satisfies Generated.program multi3Entry multi3CuSpec := by
  vcgen_tac [multi3CuSpec, multi3Spec, multi3Entry]

/-- A concrete call: `a = 0x0123456789abcdef_fedcba9876543210`,
`b = 0xdeadbeefcafebabe_0f1e2d3c4b5a6978` (all four words nonzero, so the cross products
and both carries matter), 36 CUs. -/
def multi3Witness : State :=
  argState multi3Entry 36 0xfedcba9876543210#64 0x0123456789abcdef#64 0x0f1e2d3c4b5a6978#64
    0xdeadbeefcafebabe#64

/-- The run on `multi3Witness` returns `a * b mod 2^128`, written out as a literal
(computed outside Lean: `0x07ddb3b0561c5981_9aacd00449a00780`), in exactly 36 CUs. -/
theorem multi3_run_example :
    ∃ n s', runRet Generated.program n multi3Witness = .exit s' ∧
      s'.regs 2 = 0x07ddb3b0561c5981#64 ∧ s'.regs 0 = 0x9aacd00449a00780#64 ∧
      s'.cu + 36 = multi3Witness.cu := by
  obtain ⟨n, s', hr, hp, -, -⟩ := multi3_satisfies multi3Witness (callEntry_frameOk (argState_callEntry Generated.program _ _ _ _ _ _)) rfl
    (argState_frames _ _ _ _ _ _) (by decide)
  obtain ⟨m, s'', hr', hc, -, -⟩ := multi3_cu_exact multi3Witness (show 36 ≤ 36 from Nat.le_refl _)
    rfl (argState_frames _ _ _ _ _ _) (by decide)
  have := runDepth_det hr trivial hr' trivial
  simp only [Step.exit.injEq] at this
  subst this
  simp only [multi3Spec] at hp
  have h := hp.trans (by decide :
    ((multi3Witness.regs 2 ++ multi3Witness.regs 1) * (multi3Witness.regs 4 ++ multi3Witness.regs 3)) =
      0x07ddb3b0561c5981#64 ++ 0x9aacd00449a00780#64)
  exact ⟨n, s', hr, (append_inj64 h).1, (append_inj64 h).2, hc⟩

/-- The product plus one. -/
def multi3PostPlusOne (s s' : State) : Prop :=
  s'.regs 2 ++ s'.regs 0 = (s.regs 2 ++ s.regs 1) * (s.regs 4 ++ s.regs 3) + 1#128

theorem multi3_not_wrong_post :
    ¬ Correct Generated.program multi3Entry { multi3Sem with post := multi3PostPlusOne } :=
  have hp : multi3Spec.pre multi3Witness := (callEntry_frameOk (argState_callEntry Generated.program _ _ _ _ _ _))
  Correct.refute_post (sp := multi3Spec) multi3_verified.sat multi3_verified.cuIndep multi3Witness
    (fun _ => hp) (fun _ => hp) rfl (argState_frames _ _ _ _ _ _) fun _ s' h h' => by
      simp only [multi3Spec, multi3PostPlusOne] at h h'
      rw [h] at h'
      simp at h'

theorem multi3_not_cu35 :
    ¬ Satisfies Generated.program multi3Entry { multi3Spec with cuBound := fun _ => 35 } :=
  multi3_cu_exact.refute_cu multi3Witness (callEntry_frameOk (argState_callEntry Generated.program _ _ _ _ _ _)) (show 36 ≤ 36 from Nat.le_refl _) rfl
    (argState_frames _ _ _ _ _ _) (by decide) (by decide) (fun _ h => h) (by decide)

end Builtins
