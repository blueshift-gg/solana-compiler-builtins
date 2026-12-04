# `__divdf3`: choosing the division core

Up to v0.3.0, `__divdf3` divided with a restoring loop (one quotient bit per iteration, 880 CU on `normal`). This page records the candidates that were measured to replace it, how they were measured, which one won and why, and a rounding bug that was fixed along the way.

## Method

Every candidate changes only the core: the code between the operand normalization and the rounding tail. The special-case prelude and the subnormal-operand normalization stay byte-for-byte as in the original (v0.3.0) code, so the NaN, infinity and zero scenarios keep their CU.

Each core produces the same contract for the tail. It sets `quotient = floor(N * 2^54 / D)`, which lies in [2^54, 2^55): 53 significand bits plus 2 rounding bits. It also sets `remainder = N * 2^54 mod D`, exact, for the sticky bit. Here N and D are the significands with the implicit bit, and N is in [D, 2D) after the usual one-bit adjustment. `__divdf3` uses no `u128` arithmetic.

CU is measured with the harness in `program-test` (see CONTRIBUTING.md). On sBPF every instruction costs 1 CU, and native 64-bit `mul` and `udiv` cost 1 CU each. There is no 64x64->128 multiply.

The correctness gate for every candidate:
- `make program-test`
- `make fuzz`
- `FUZZ_ONLY=divdf3 FUZZ_ITERS=1000000 make fuzz` on 3 seeds (`0x5EEDCAFEF00DD00D`, `0x1234567`, `0xC0FFEE1234ABCD`)

**Selection rule.** The winner has the lowest CU sum over the normal-operand scenarios (`normal`, `vec_01`, `vec_02`, `vec_03`, `vec_15`, `vec_18`). Ties are broken by the lower maximum over all non-special scenarios. A candidate is eligible only if every non-special scenario costs less than with the original loop, and no scenario costs more.

## Candidates

| candidate | core | `normal` | normal sum (6) | normal set (9)¹ | max non-special | file sum |
|---|---|---|---|---|---|---|
| original | restoring loop, 55 iterations | 880 | 5528 | 8146 | 1075 | 15078 |
| A | 5 native `udiv` in base 2^11² | 129 | 770 | 1156 | 225 | 2614 |
| B | reciprocal `x = 2^63 / ((D>>21)+1)`, two 32x32 multiply steps, residual correction³ | 121 | 724 | 1088 | 217 | 2490 |
| **A2** | two native `udiv` by the rounded-up 32-bit divisor `(D>>21)+1`, residual correction | **119** | **702** | **1054** | **213** | **2428** |
| C (not built) | non-restoring, 1 bit per step | >= 158 (bound) | | | | |

¹ The 6 scenarios plus `just_below_binade`, `max_quotient_significand` and `exact_power_of_two`, which also have normal operands and a normal quotient.
² Planned as "128/64 long division"; the code (below) does five 64/64 divisions in base 2^11.
³ Planned as a Newton-Raphson reciprocal; the measured B has no Newton-Raphson steps (see "True Newton-Raphson" below).

The losing candidates are not in the history; their cores are reproduced below. Each replaced only the lines between the `numerator < denominator` adjustment and the rounding `shift` (all three set the rounding `shift` to 2 instead of the original 3, since their quotient carries two rounding bits, not three).

Candidates A, B and A2 were measured with the pre-fix (masked) tail. The comparison between them is fair, but each of them, as measured, has the `MIN_POSITIVE` bug described below.

### True Newton-Raphson

Candidate B started as the plan's port of compiler-rt `fp_div_impl.inc` (also in Rust `compiler_builtins`, `src/float/div.rs`). It was measured in two forms before the committed version:

| variant | `normal` | file sum |
|---|---|---|
| literal compiler-rt schedule: linear seed `0x1_7504F333 - b`, 3 half-width NR steps, 1 full-width NR step and the quotient product via `widen_mul_u64` (three emulated 64x64->128 products), correction loop | 186 | 3524 |
| linear seed + 3 half-width NR steps, then B's two 32x32 quotient steps (up to 2 corrections) | 156 | 3050 |
| `udiv` seed, no NR steps (committed B) | 121 | 2490 |

On sBPF a native `udiv` costs as much as a `mul`. A single division therefore gives a 32-bit reciprocal accurate to 3 units, and every Newton-Raphson step only adds cost. The NR variants were fuzzed but are not committed. Their bounds were checked exhaustively over all 2^31 values of `D >> 21`: after 3 steps, `x - 4` underestimates 2^84/D by at most 12.

### Candidate C

Candidate C (non-restoring division) was skipped by ruling. The tail and the shared prelude cost at least about 50 CU, and 54 iterations of at least 2 instructions each add 108 more, so its lower bound is at least 158 CU. That is above A's 129 on `normal`, so C could not win.

## Winner: A2

All three built candidates are eligible. Every non-special scenario costs less than with the original loop, and no scenario costs more. A2 has the lowest normal sum: 702 against B's 724 and A's 770. The tie-break is not needed, although A2 also has the lowest maximum (213). A2 is the current core.

Its core (`src/float/divdf3.rs`), with the bound written out in the source comment:

```rust
let d = (denominator >> 21) + 1;                 // U = d * 2^21, D < U <= D + 2^21
let q1 = (numerator << 8) / d;                   // floor(N 2^29 / U), T1 - q1 < 3/2
let r1 = (numerator << 29).wrapping_sub(q1.wrapping_mul(denominator)); // [0, 3D/2)
let q2 = (r1 << 4) / d;                          // floor(r1 2^25 / U), T2 - q2 < 1 + 2^-5
let mut quotient = (q1 << 25) + q2;              // Q or Q - 1
let mut remainder = (r1 << 25).wrapping_sub(q2.wrapping_mul(denominator)); // [0, 2D)
if remainder >= denominator { quotient += 1; remainder -= denominator; }
```

A2 beats A because dividing by a 32-bit divisor yields about 30 quotient bits per `udiv`. A divides by the full 53-bit divisor and gets only 11 bits per step, since `remainder << k` must stay below 2^64. A2 beats B because the reciprocal multiply is replaced by the division it approximates, which saves the seed division and two shifts. A2's residual and correction cost about 8 instructions that A does not need, but two divisions instead of five more than pay for that.

A single `if` correction costs less over the normal set (1054) than a `while` loop (1066), so the `if` is used. The bound proves that one step is enough.

The losers' cores, as measured. A (long division in base 2^11):

```rust
let mut quotient = (numerator << 10) / denominator;
let mut remainder = (numerator << 10) % denominator;
for _ in 0..4 {
    remainder <<= 11;
    quotient = (quotient << 11) | (remainder / denominator);
    remainder %= denominator;
}
```

B (reciprocal `x <= 2^84 / D`, under by less than 3, then two 32x32 quotient steps with an exact residual between them):

```rust
let x = (1u64 << 63) / ((denominator >> 21) + 1);
let q1 = ((numerator >> 22) * x) >> 33;
let r1 = (numerator << 29).wrapping_sub(q1.wrapping_mul(denominator));
let q2 = ((r1 >> 24) * x) >> 35;
let mut quotient = (q1 << 25) + q2;
let mut remainder = (r1 << 25).wrapping_sub(q2.wrapping_mul(denominator));
if remainder >= denominator {
    quotient += 1;
    remainder -= denominator;
}
```

A2 as measured is the core above with the pre-fix tail. The NR variants and C are described above only.

### cu-diff against the original loop

Candidate A:

```
== divdf3
exact_power_of_two                979      129     -850
inf_div_inf                        28       28       +0
inf_operand                        31       31       +0
just_below_binade                 816      128     -688
max_finite_quotient               816      128     -688
max_quotient_significand          823      129     -694
max_subnormal_result              833      136     -697
nan_operand                        19       19       +0
normal                            880      129     -751
overflow_inf                      819      125     -694
snan_operand                       19       19       +0
subnormal_operand                1075      225     -850
subnormal_result                  988      138     -850
subnormal_tie_even               1039      193     -846
underflow_zero                   1040      191     -849
vec_01                            973      129     -844
vec_02                            976      129     -847
vec_03                            896      127     -769
vec_05                             31       31       +0
vec_06                             29       29       +0
vec_07                             29       29       +0
vec_09                             35       35       +0
vec_10                             34       34       +0
vec_15                            979      129     -850
vec_18                            824      127     -697
zero_div_zero                      32       32       +0
zero_operand                       35       35       +0
sum                            15078     2614   -12464
```

Candidate B:

```
== divdf3
exact_power_of_two                979      121     -858
inf_div_inf                        28       28       +0
inf_operand                        31       31       +0
just_below_binade                 816      122     -694
max_finite_quotient               816      122     -694
max_quotient_significand          823      121     -702
max_subnormal_result              833      128     -705
nan_operand                        19       19       +0
normal                            880      121     -759
overflow_inf                      819      117     -702
snan_operand                       19       19       +0
subnormal_operand                1075      217     -858
subnormal_result                  988      130     -858
subnormal_tie_even               1039      184     -855
underflow_zero                   1040      182     -858
vec_01                            973      121     -852
vec_02                            976      121     -855
vec_03                            896      121     -775
vec_05                             31       31       +0
vec_06                             29       29       +0
vec_07                             29       29       +0
vec_09                             35       35       +0
vec_10                             34       34       +0
vec_15                            979      121     -858
vec_18                            824      119     -705
zero_div_zero                      32       32       +0
zero_operand                       35       35       +0
sum                            15078     2490   -12588
```

Candidate A2 (pre-fix tail):

```
== divdf3
exact_power_of_two                979      117     -862
inf_div_inf                        28       28       +0
inf_operand                        31       31       +0
just_below_binade                 816      118     -698
max_finite_quotient               816      118     -698
max_quotient_significand          823      117     -706
max_subnormal_result              833      124     -709
nan_operand                        19       19       +0
normal                            880      119     -761
overflow_inf                      819      113     -706
snan_operand                       19       19       +0
subnormal_operand                1075      213     -862
subnormal_result                  988      126     -862
subnormal_tie_even               1039      180     -859
underflow_zero                   1040      178     -862
vec_01                            973      117     -856
vec_02                            976      117     -859
vec_03                            896      117     -779
vec_05                             31       31       +0
vec_06                             29       29       +0
vec_07                             29       29       +0
vec_09                             35       35       +0
vec_10                             34       34       +0
vec_15                            979      117     -862
vec_18                            824      115     -709
zero_div_zero                      32       32       +0
zero_operand                       35       35       +0
sum                            15078     2428   -12650
```

## Bug fix: subnormal results that round up to `MIN_POSITIVE`

An adversarial review of the host model found a bug that predates the rewrite and is in every release up to v0.3.0. The tail packed the result as `sign | exponent_bits | (significand & SIGNIFICAND_MASK)`. When the result is subnormal (`exponent <= 0`) and rounds up to 2^52 units of 2^-1074, the carry into bit 52 is exactly what makes it `MIN_POSITIVE`, and the mask removed it, so the result came out as ±0. Example: `0x001F_FFFF_FFFF_FFFF / 2.0` is an exact tie between `MAX_SUB` (odd) and `MIN_POSITIVE` (even). It must give `0x0010_0000_0000_0000`.

The fix adds the significand, implicit bit included, to `(exponent - 1) << 52`, or to 0 for a subnormal result. The carry of a subnormal result that rounds up to 2^52 then lands in the exponent field and gives `MIN_POSITIVE`. The same addition would also absorb a normal significand rounding up to 2^53 (bumping the exponent, or overflowing from `0x7fe` to infinity), but those cases cannot occur in division: Q <= 2^55 - 3, so a normal significand is at most 2^53 - 1 after rounding. The explicit carry check of the old tail was therefore dead code.

It is also cheaper. It saves 10-12 CU per non-special scenario compared with the masked form. The select form `if exponent > 0 { exponent_bits | (significand & MASK) } else { significand }` measured +5 CU.

Why the fuzzer missed it: half of the divdf3 fuzz draws came from `near_div`, which produces normal quotients near a midpoint. Exact ties only exist among subnormal results, and uniform draws practically never produce a subnormal tie just below `MIN_POSITIVE`.

The fix adds three tests:
- Scenario `round_up_to_min_positive` (the example), plus a host test that pins it.
- `f64class::near_div_subnormal`, which draws subnormal rounding midpoints `(u + 1/2) * 2^-1074`. They are exact ties when the divisor is a power of two, and a quarter of them have u = 2^52 - 1. The divdf3 fuzz now draws half of its inputs from `near_div`, a quarter from `near_div_subnormal` and a quarter from the `f64class` draw.
- A host test that checks the draws are exact ties and reach `MIN_POSITIVE`.

Mutation check: with the old tail, the CI fuzz configuration (`FUZZ_ITERS=4096`, release, default seed) fails at divdf3 iteration 26. With the old generator it passed. A host port of the fixed function also matched the host's `a / b` on 400M inputs (raw bits, subnormal-result regions, subnormal ties, normal operands). The same port with the old tail gave 12.5M mismatches.

Final table (A2 with the fix) against the original loop:

```
== divdf3
exact_power_of_two                979      106     -873
inf_div_inf                        28       28       +0
inf_operand                        31       31       +0
just_below_binade                 816      107     -709
max_finite_quotient               816      107     -709
max_quotient_significand          823      106     -717
max_subnormal_result              833      112     -721
nan_operand                        19       19       +0
normal                            880      108     -772
overflow_inf                      819      103     -716
round_up_to_min_positive          new      120      new
snan_operand                       19       19       +0
subnormal_operand                1075      202     -873
subnormal_result                  988      114     -874
subnormal_tie_even               1039      168     -871
underflow_zero                   1040      166     -874
vec_01                            973      106     -867
vec_02                            976      106     -870
vec_03                            896      106     -790
vec_05                             31       31       +0
vec_06                             29       29       +0
vec_07                             29       29       +0
vec_09                             35       35       +0
vec_10                             34       34       +0
vec_15                            979      106     -873
vec_18                            824      104     -720
zero_div_zero                      32       32       +0
zero_operand                       35       35       +0
sum                            15078     2369   -12709
```
