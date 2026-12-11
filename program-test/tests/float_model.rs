//! Host model sweep of the float builtins.
//!
//! The builtin sources under `src/float/` are compiled into this test as
//! ordinary host modules (`#[path]`; their items carry no `cfg` and only
//! `no_mangle` is bpf-gated), and each one is compared with the host's native
//! IEEE-754 operation:
//!
//! - `__adddf3`, `__subdf3`, `__muldf3`, `__divdf3`, `__negdf2`,
//!   `__floatundidf`: bit-exact, any NaN where the host gives a NaN;
//! - `__fixunsdfdi`: Rust's saturating `as u64`;
//! - `__fixdfdi`: Rust's saturating `as i64`;
//! - `__floatdidf`, `__floatsidf`, `__floatunsidf`: bit-exact (`as f64` of
//!   the `i64`, and of the low 32 bits as `i32` or `u32`);
//! - `__gedf2` / `__gtdf2`: the libgcc predicate contract,
//!   `(ret >= 0) == (a >= b)` and `(ret > 0) == (a > b)`;
//! - `__ledf2`, `__ltdf2`, `__eqdf2`, `__nedf2`: compiler-builtins' exact
//!   value (`-1`, `0`, `1` from `partial_cmp`, `1` if unordered), and the
//!   caller's predicate (`< 0`, `<= 0`, `== 0`, `!= 0`);
//! - `__unorddf2`: exactly `1` if either operand is NaN, else `0`;
//! - `floor`, `ceil`, `trunc`, `round`, `rint`: bit-exact against the host's
//!   `floor`, `ceil`, `trunc`, `round`, `round_ties_even`, except that a NaN
//!   must come back unchanged, bit for bit;
//! - `fminimum_num`, `fmaximum_num`, `fminimum`, `fmaximum`, `fdim`: the
//!   IEEE 754-2019 / C23 references of `program_test::host::minmax`
//!   (`-0 < +0`), bit-exact, a quiet NaN where the reference gives a NaN;
//! - `fmod`, `fmodf` (operands in the low halves): the host's `%`, bit-exact,
//!   a quiet NaN where the host gives a NaN;
//! - the f32 comparisons `__gesf2` … `__unordsf2`: as their f64 twins, the
//!   operands travelling in the low halves of `a`'s and `b`'s bits;
//! - `__extendsfdf2` (f32 in the low half of `a`'s bits) and `__truncdfsf2`:
//!   bit-exact against the host's `as`, any NaN where the host gives a NaN.
//!   `float_model_full` runs `__extendsfdf2` on every f32, the f32
//!   comparisons on every pair of f32 exponents;
//! - `__fixunssfdi`, `__fixsfdi` (f32 in the low half of `a`'s bits): Rust's
//!   saturating `as u64`, `as i64`; `__floatunsisf`, `__floatsisf` (the
//!   integer in the low half), `__floatundisf`, `__floatdisf` (in all of
//!   `a`'s bits): bit-exact against the host's `as f32`. `float_model_full`
//!   runs the four with a 32-bit input on every input.
//! - `__fixunsdfti`, `__fixdfti`, `__fixunssfti`, `__fixsfti` (f32 in the low
//!   half of `a`'s bits): Rust's saturating `as u128`, `as i128`, exactly.
//!   `float_model_full` runs the f32 two on every f32.
//! - `__floatuntidf`, `__floattidf`, `__floatuntisf`, `__floattisf` (the
//!   low half of the 128-bit input in `a`'s bits, the high half in `b`'s):
//!   bit-exact against the host's `as f64`, `as f32`. `float_model_full`
//!   runs every bit length with dropped bits near the midpoints of both.
//! - `fminimum_numf`, `fmaximum_numf`, `fminimumf`, `fmaximumf` (f32s in
//!   the low halves): the references of `program_test::host::minmaxf`,
//!   bit-exact, the result zero-extended, a quiet NaN where the reference
//!   gives a NaN.
//! - `floorf`, `ceilf`, `truncf`, `roundf`, `rintf` (f32 in the low half of
//!   `a`'s bits): as their f64 twins, bit-exact, a NaN unchanged.
//!   `float_model_full` runs them on every f32.
//! - `sqrt`, `sqrtf` (f32 in the low half of `a`'s bits, result zero-extended):
//!   bit-exact against `program_test::builtins::{sqrt, sqrtf}::reference`
//!   (the host's square root, a NaN quieted, any other negative input the
//!   canonical quiet NaN). `float_model_full` runs `sqrtf` on every f32.
//! - `__divsf3` (f32s in the low halves): bit-exact against the host's f32
//!   `/`, zero-extended, every NaN exactly `f32::NAN`.
//! - `__mulsf3` (f32s in the low halves of `a`'s and `b`'s bits, result
//!   zero-extended): bit-exact against the host's f32 `*`, a quiet NaN with
//!   a zero high half where the host gives a NaN. `float_model_full` runs it
//!   on every pair of f32 exponents.
//! - `__powisf2` (the f32 in the low half of `a`'s bits, the `i32` exponent
//!   in the low half of `b`'s): bit-exact against compiler-rt's square and
//!   multiply with the host's f32 `*` and `/`
//!   (`program_test::builtins::powisf2::powi`), zero-extended, a quiet NaN
//!   with a zero high half where it gives a NaN; the sweep visits every
//!   biased exponent of the base.
//! - `__addsf3`, `__subsf3` (f32s in the low halves of `a`'s and `b`'s bits):
//!   the result register zero-extended, its low half bit-exact against the
//!   host's `f32` `+` and `-`, a quiet NaN where the host gives a NaN.
//! - `fdimf` (likewise): the host's `a - b` if `a > b`, `+0` if `a <= b`, a
//!   quiet NaN if either operand is NaN.
//! - `cbrtf` (f32 in the low half of `a`'s bits, result zero-extended):
//!   bit-exact against `program_test::builtins::cbrtf::reference`, the exact,
//!   correctly rounded cube root (the host's `cbrtf` need not be correctly
//!   rounded), `±0` and `±∞` unchanged, a NaN quieted. `float_model_full`
//!   runs it on every f32.
//! - `cbrt`: bit-exact against `program_test::builtins::cbrt::reference`,
//!   the exact, correctly rounded cube root (the host's `cbrt` need not be
//!   correctly rounded), `±0` and `±∞` unchanged, a NaN quieted.
//! - `fmaf` (`x`, `y` in the low halves of `a`'s and `b`'s bits, `z` in the
//!   high half of `b`'s, the result zero-extended): bit-exact against
//!   `program_test::builtins::fmaf::reference` (the host's `mul_add`, a NaN
//!   as `f32::NAN`), on draws aimed at cancellations and at the product's
//!   rounding midpoints. `float_model_full` runs `x · y + 0` on every pair of
//!   f32 exponents.
//! - `fma`: bit-exact against `program_test::builtins::fma::reference` (the
//!   host's `mul_add`), any NaN where it is a NaN; `z` travels next to the
//!   draw's `x`, `y` in `FMA_Z`. The families aim at cancellations, at the
//!   product's rounding midpoints and at nearby exponents; `float_model_full`
//!   runs `x · y + 0` on every pair of exponents.
//!
//! - `__powidf2` (the `i32` exponent in the low half of `b`'s bits):
//!   bit-exact against compiler-rt's square and multiply with the host's `*`
//!   and `/` (`program_test::builtins::powidf2::powi`), any NaN where it gives
//!   a NaN; the sweep visits every biased exponent of the base.
//!
//! Each builtin draws from several input families (see `BUILTINS`): the
//! `f64class` draw, uniformly random exponent pairs with edge significands,
//! and families aimed at rounding midpoints (exact ties included) of normal
//! and subnormal results, carries into `MIN_POSITIVE`, into the next binade
//! and to infinity. The `exp_pairs` sweep additionally visits every pair of
//! biased exponents (`0..=0x7ff` squared), with 8 sampled (edge-biased)
//! significand pairs each: every exponent pair, not every significand.
//! `mul_deep_sticky` and `div_sub_sticky` put the only nonzero bits of a
//! subnormal result's discarded part far below a half-ulp, where only the
//! sticky bit of the subnormal right shift can see them.
//!
//! `float_model_slice` runs a fixed `2^20` draws per builtin (no sweep) as
//! part of the default test run; `float_model_full` (`#[ignore]`, `make
//! float-model`) runs the sampled exponent sweeps and `FLOAT_MODEL_DRAWS`
//! (default `10^8`) draws per builtin (only it reads that variable). `FLOAT_MODEL_ONLY`
//! (`adddf3,muldf3`) restricts the run, `FLOAT_MODEL_SEED` changes the seed.

#![allow(clippy::type_complexity)]

#[allow(clippy::all, dead_code, unexpected_cfgs)]
#[path = "../../src/float/adddf3.rs"]
mod adddf3;
#[allow(clippy::all, dead_code, unexpected_cfgs)]
#[path = "../../src/float/addsf3.rs"]
mod addsf3;
#[allow(clippy::all, dead_code, unexpected_cfgs)]
#[path = "../../src/float/cbrt.rs"]
mod cbrt;
#[allow(clippy::all, dead_code, unexpected_cfgs)]
#[path = "../../src/float/cbrtf.rs"]
mod cbrtf;
#[allow(clippy::all, dead_code, unexpected_cfgs)]
#[path = "../../src/float/ceil.rs"]
mod ceil;
#[allow(clippy::all, dead_code, unexpected_cfgs)]
#[path = "../../src/float/ceilf.rs"]
mod ceilf;
#[allow(clippy::all, dead_code, unexpected_cfgs)]
#[path = "../../src/float/cmp.rs"]
mod cmp;
#[allow(clippy::all, dead_code, unexpected_cfgs)]
#[path = "../../src/float/common.rs"]
mod common;
#[allow(clippy::all, dead_code, unexpected_cfgs)]
#[path = "../../src/float/divdf3.rs"]
mod divdf3;
#[allow(clippy::all, dead_code, unexpected_cfgs)]
#[path = "../../src/float/divsf3.rs"]
mod divsf3;
#[allow(clippy::all, dead_code, unexpected_cfgs)]
#[path = "../../src/float/eqdf2.rs"]
mod eqdf2;
#[allow(clippy::all, dead_code, unexpected_cfgs)]
#[path = "../../src/float/fdim.rs"]
mod fdim;
#[allow(clippy::all, dead_code, unexpected_cfgs)]
#[path = "../../src/float/fdimf.rs"]
mod fdimf;
#[allow(clippy::all, dead_code, unexpected_cfgs)]
#[path = "../../src/float/fixdfdi.rs"]
mod fixdfdi;
#[allow(clippy::all, dead_code, unexpected_cfgs)]
#[path = "../../src/float/fixdfti.rs"]
mod fixdfti;
#[allow(clippy::all, dead_code, unexpected_cfgs)]
#[path = "../../src/float/fixunsdfdi.rs"]
mod fixunsdfdi;
#[allow(clippy::all, dead_code, unexpected_cfgs)]
#[path = "../../src/float/fixunsdfti.rs"]
mod fixunsdfti;
#[allow(clippy::all, dead_code, unexpected_cfgs)]
#[path = "../../src/float/floatdidf.rs"]
mod floatdidf;
#[allow(clippy::all, dead_code, unexpected_cfgs)]
#[path = "../../src/float/floatsidf.rs"]
mod floatsidf;
#[allow(clippy::all, dead_code, unexpected_cfgs)]
#[path = "../../src/float/floatundidf.rs"]
mod floatundidf;
#[allow(clippy::all, dead_code, unexpected_cfgs)]
#[path = "../../src/float/floatunsidf.rs"]
mod floatunsidf;
#[allow(clippy::all, dead_code, unexpected_cfgs)]
#[path = "../../src/float/floor.rs"]
mod floor;
#[allow(clippy::all, dead_code, unexpected_cfgs)]
#[path = "../../src/float/floorf.rs"]
mod floorf;
#[allow(clippy::all, dead_code, unexpected_cfgs)]
#[path = "../../src/float/fma.rs"]
mod fma;
#[allow(clippy::all, dead_code, unexpected_cfgs)]
#[path = "../../src/float/fmaximum.rs"]
mod fmaximum;
#[allow(clippy::all, dead_code, unexpected_cfgs)]
#[path = "../../src/float/fmaximum_num.rs"]
mod fmaximum_num;
#[allow(clippy::all, dead_code, unexpected_cfgs)]
#[path = "../../src/float/fminimum.rs"]
mod fminimum;
#[allow(clippy::all, dead_code, unexpected_cfgs)]
#[path = "../../src/float/fminimum_num.rs"]
mod fminimum_num;
#[allow(clippy::all, dead_code, unexpected_cfgs)]
#[path = "../../src/float/fmod.rs"]
mod fmod;
#[allow(clippy::all, dead_code, unexpected_cfgs)]
#[path = "../../src/float/fmodf.rs"]
mod fmodf;
#[allow(clippy::all, dead_code, unexpected_cfgs)]
#[path = "../../src/float/gedf2.rs"]
mod gedf2;
#[allow(clippy::all, dead_code, unexpected_cfgs)]
#[path = "../../src/float/gtdf2.rs"]
mod gtdf2;
#[allow(clippy::all, dead_code, unexpected_cfgs)]
#[path = "../../src/float/ledf2.rs"]
mod ledf2;
#[allow(clippy::all, dead_code, unexpected_cfgs)]
#[path = "../../src/float/ltdf2.rs"]
mod ltdf2;
#[allow(clippy::all, dead_code, unexpected_cfgs)]
#[path = "../../src/float/minmax.rs"]
mod minmax;
#[allow(clippy::all, dead_code, unexpected_cfgs)]
#[path = "../../src/float/muldf3.rs"]
mod muldf3;
#[allow(clippy::all, dead_code, unexpected_cfgs)]
#[path = "../../src/float/mulsf3.rs"]
mod mulsf3;
#[allow(clippy::all, dead_code, unexpected_cfgs)]
#[path = "../../src/float/nedf2.rs"]
mod nedf2;
#[allow(clippy::all, dead_code, unexpected_cfgs)]
#[path = "../../src/float/negdf2.rs"]
mod negdf2;
#[allow(clippy::all, dead_code, unexpected_cfgs)]
#[path = "../../src/float/powidf2.rs"]
mod powidf2;
#[allow(clippy::all, dead_code, unexpected_cfgs)]
#[path = "../../src/float/rint.rs"]
mod rint;
#[allow(clippy::all, dead_code, unexpected_cfgs)]
#[path = "../../src/float/rintf.rs"]
mod rintf;
#[allow(clippy::all, dead_code, unexpected_cfgs)]
#[path = "../../src/float/round.rs"]
mod round;
#[allow(clippy::all, dead_code, unexpected_cfgs)]
#[path = "../../src/float/roundf.rs"]
mod roundf;
#[allow(clippy::all, dead_code, unexpected_cfgs)]
#[path = "../../src/float/subdf3.rs"]
mod subdf3;
#[allow(clippy::all, dead_code, unexpected_cfgs)]
#[path = "../../src/float/subsf3.rs"]
mod subsf3;
#[allow(clippy::all, dead_code, unexpected_cfgs)]
#[path = "../../src/float/trunc.rs"]
mod trunc;
#[allow(clippy::all, dead_code, unexpected_cfgs)]
#[path = "../../src/float/unorddf2.rs"]
mod unorddf2;

#[allow(clippy::all, dead_code, unexpected_cfgs)]
#[path = "../../src/float/cmpsf.rs"]
mod cmpsf;
#[allow(clippy::all, dead_code, unexpected_cfgs)]
#[path = "../../src/float/eqsf2.rs"]
mod eqsf2;
#[allow(clippy::all, dead_code, unexpected_cfgs)]
#[path = "../../src/float/extendsfdf2.rs"]
mod extendsfdf2;
#[allow(clippy::all, dead_code, unexpected_cfgs)]
#[path = "../../src/float/f32conv.rs"]
mod f32conv;
#[allow(clippy::all, dead_code, unexpected_cfgs)]
#[path = "../../src/float/fixsfdi.rs"]
mod fixsfdi;
#[allow(clippy::all, dead_code, unexpected_cfgs)]
#[path = "../../src/float/fixsfti.rs"]
mod fixsfti;
#[allow(clippy::all, dead_code, unexpected_cfgs)]
#[path = "../../src/float/fixunssfdi.rs"]
mod fixunssfdi;
#[allow(clippy::all, dead_code, unexpected_cfgs)]
#[path = "../../src/float/fixunssfti.rs"]
mod fixunssfti;
#[allow(clippy::all, dead_code, unexpected_cfgs)]
#[path = "../../src/float/floatdisf.rs"]
mod floatdisf;
#[allow(clippy::all, dead_code, unexpected_cfgs)]
#[path = "../../src/float/floatsisf.rs"]
mod floatsisf;
#[allow(clippy::all, dead_code, unexpected_cfgs)]
#[path = "../../src/float/floatundisf.rs"]
mod floatundisf;
#[allow(clippy::all, dead_code, unexpected_cfgs)]
#[path = "../../src/float/floatunsisf.rs"]
mod floatunsisf;
#[allow(clippy::all, dead_code, unexpected_cfgs)]
#[path = "../../src/float/fmaf.rs"]
mod fmaf;
#[allow(clippy::all, dead_code, unexpected_cfgs)]
#[path = "../../src/float/fmaximum_numf.rs"]
mod fmaximum_numf;
#[allow(clippy::all, dead_code, unexpected_cfgs)]
#[path = "../../src/float/fmaximumf.rs"]
mod fmaximumf;
#[allow(clippy::all, dead_code, unexpected_cfgs)]
#[path = "../../src/float/fminimum_numf.rs"]
mod fminimum_numf;
#[allow(clippy::all, dead_code, unexpected_cfgs)]
#[path = "../../src/float/fminimumf.rs"]
mod fminimumf;
#[allow(clippy::all, dead_code, unexpected_cfgs)]
#[path = "../../src/float/gesf2.rs"]
mod gesf2;
#[allow(clippy::all, dead_code, unexpected_cfgs)]
#[path = "../../src/float/gtsf2.rs"]
mod gtsf2;
#[allow(clippy::all, dead_code, unexpected_cfgs)]
#[path = "../../src/float/lesf2.rs"]
mod lesf2;
#[allow(clippy::all, dead_code, unexpected_cfgs)]
#[path = "../../src/float/ltsf2.rs"]
mod ltsf2;
#[allow(clippy::all, dead_code, unexpected_cfgs)]
#[path = "../../src/float/minmaxf.rs"]
mod minmaxf;
#[allow(clippy::all, dead_code, unexpected_cfgs)]
#[path = "../../src/float/nesf2.rs"]
mod nesf2;
#[allow(clippy::all, dead_code, unexpected_cfgs)]
#[path = "../../src/float/powisf2.rs"]
mod powisf2;
#[allow(clippy::all, dead_code, unexpected_cfgs)]
#[path = "../../src/float/sqrt.rs"]
mod sqrt;
#[allow(clippy::all, dead_code, unexpected_cfgs)]
#[path = "../../src/float/sqrtf.rs"]
mod sqrtf;
#[allow(clippy::all, dead_code, unexpected_cfgs)]
#[path = "../../src/float/truncdfsf2.rs"]
mod truncdfsf2;
#[allow(clippy::all, dead_code, unexpected_cfgs)]
#[path = "../../src/float/truncf.rs"]
mod truncf;
#[allow(clippy::all, dead_code, unexpected_cfgs)]
#[path = "../../src/float/unordsf2.rs"]
mod unordsf2;

// The u128/i128 conversions.
#[allow(clippy::all, dead_code, unexpected_cfgs)]
#[path = "../../src/float/floattidf.rs"]
mod floattidf;
#[allow(clippy::all, dead_code, unexpected_cfgs)]
#[path = "../../src/float/floattisf.rs"]
mod floattisf;
#[allow(clippy::all, dead_code, unexpected_cfgs)]
#[path = "../../src/float/floatuntidf.rs"]
mod floatuntidf;
#[allow(clippy::all, dead_code, unexpected_cfgs)]
#[path = "../../src/float/floatuntisf.rs"]
mod floatuntisf;
#[allow(clippy::all, dead_code, unexpected_cfgs)]
#[path = "../../src/float/fromi128.rs"]
mod fromi128;

use std::{
    cell::Cell,
    collections::BTreeMap,
    sync::{
        atomic::{AtomicUsize, Ordering},
        Mutex, OnceLock,
    },
};

use program_test::host::{
    draw_u64,
    f64class::{draw, near_div, near_div_parts, near_div_subnormal, near_mul},
    minmax as minmax_ref, minmaxf as minmaxf_ref,
    rng::Rng,
};

const SIGN: u64 = 1 << 63;
const MANT: u64 = (1 << 52) - 1;
const EXP_MASK: u64 = 0x7FF << 52;

// ---------------------------------------------------------------- checks

/// A short class name of an `f64` (for mismatch classes).
fn class(x: f64) -> &'static str {
    let b = x.to_bits() & !SIGN;
    match b {
        0 => "zero",
        1..=MANT => "sub",
        0x0010_0000_0000_0000 => "min_pos",
        0x7FEF_FFFF_FFFF_FFFF => "max",
        EXP_MASK => "inf",
        _ if b > EXP_MASK => "nan",
        _ => "normal",
    }
}

/// `None` if `got` is `want` bit for bit (any NaN for a NaN), else the
/// mismatch class.
fn same_f64(got: f64, want: f64) -> Option<String> {
    if got.to_bits() == want.to_bits() || (got.is_nan() && want.is_nan()) {
        return None;
    }
    let kind = if got.is_nan() || want.is_nan() {
        "nan"
    } else if (got.to_bits() ^ want.to_bits()) == SIGN {
        "sign"
    } else if got.to_bits().abs_diff(want.to_bits()) == 1 {
        "1ulp"
    } else {
        "far"
    };
    Some(format!("want {} got {} ({kind})", class(want), class(got)))
}

fn binary(
    f: extern "C" fn(f64, f64) -> f64,
    host: fn(f64, f64) -> f64,
    a: f64,
    b: f64,
) -> Option<String> {
    same_f64(f(a, b), host(a, b)).map(|m| format!("{} {} -> {m}", class(a), class(b)))
}

fn check_add(a: f64, b: f64) -> Option<String> {
    binary(adddf3::__adddf3, |a, b| a + b, a, b)
}
fn check_sub(a: f64, b: f64) -> Option<String> {
    binary(subdf3::__subdf3, |a, b| a - b, a, b)
}
fn check_mul(a: f64, b: f64) -> Option<String> {
    binary(muldf3::__muldf3, |a, b| a * b, a, b)
}
fn check_div(a: f64, b: f64) -> Option<String> {
    binary(divdf3::__divdf3, |a, b| a / b, a, b)
}
fn check_neg(a: f64, _: f64) -> Option<String> {
    same_f64(negdf2::__negdf2(a), -a).map(|m| format!("{} -> {m}", class(a)))
}
fn check_ge(a: f64, b: f64) -> Option<String> {
    let r = gedf2::__gedf2(a, b);
    ((r >= 0) != (a >= b))
        .then(|| format!("{} {} -> ret {r}, a >= b is {}", class(a), class(b), a >= b))
}
fn check_gt(a: f64, b: f64) -> Option<String> {
    let r = gtdf2::__gtdf2(a, b);
    ((r > 0) != (a > b))
        .then(|| format!("{} {} -> ret {r}, a > b is {}", class(a), class(b), a > b))
}
/// compiler-builtins' `to_default_cmp_result`: `-1`, `0`, `1`, and `1` if unordered.
fn le_result(a: f64, b: f64) -> i64 {
    match a.partial_cmp(&b) {
        Some(std::cmp::Ordering::Less) => -1,
        Some(std::cmp::Ordering::Equal) => 0,
        Some(std::cmp::Ordering::Greater) | None => 1,
    }
}
/// The exact value of a `le_result` builtin and the caller's predicate on it.
fn le_family(r: i64, pred: bool, host: bool, a: f64, b: f64) -> Option<String> {
    let want = le_result(a, b);
    if r != want {
        Some(format!("{} {} -> ret {r}, want {want}", class(a), class(b)))
    } else {
        (pred != host).then(|| format!("{} {} -> ret {r}, predicate wrong", class(a), class(b)))
    }
}
fn check_le(a: f64, b: f64) -> Option<String> {
    let r = ledf2::__ledf2(a, b);
    le_family(r, r <= 0, a <= b, a, b)
}
fn check_lt(a: f64, b: f64) -> Option<String> {
    let r = ltdf2::__ltdf2(a, b);
    le_family(r, r < 0, a < b, a, b)
}
fn check_eq(a: f64, b: f64) -> Option<String> {
    let r = eqdf2::__eqdf2(a, b);
    le_family(r, r == 0, a == b, a, b)
}
fn check_ne(a: f64, b: f64) -> Option<String> {
    let r = nedf2::__nedf2(a, b);
    le_family(r, r != 0, a != b, a, b)
}
fn check_unord(a: f64, b: f64) -> Option<String> {
    let (r, want) = (
        unorddf2::__unorddf2(a, b),
        i64::from(a.is_nan() || b.is_nan()),
    );
    (r != want).then(|| format!("{} {} -> ret {r}, want {want}", class(a), class(b)))
}
/// `binary`, and a NaN result must be quiet (the min/max and `fdim` specs).
fn binary_quiet(
    f: extern "C" fn(f64, f64) -> f64,
    host: fn(f64, f64) -> f64,
    a: f64,
    b: f64,
) -> Option<String> {
    let r = f(a, b);
    if r.is_nan() && r.to_bits() & (1 << 51) == 0 {
        return Some(format!("{} {} -> signaling NaN", class(a), class(b)));
    }
    binary(f, host, a, b)
}
fn check_fmin_num(a: f64, b: f64) -> Option<String> {
    binary_quiet(fminimum_num::fminimum_num, minmax_ref::minimum_num, a, b)
}
fn check_fmax_num(a: f64, b: f64) -> Option<String> {
    binary_quiet(fmaximum_num::fmaximum_num, minmax_ref::maximum_num, a, b)
}
fn check_fmin(a: f64, b: f64) -> Option<String> {
    binary_quiet(fminimum::fminimum, minmax_ref::minimum, a, b)
}
fn check_fmax(a: f64, b: f64) -> Option<String> {
    binary_quiet(fmaximum::fmaximum, minmax_ref::maximum, a, b)
}
fn check_fdim(a: f64, b: f64) -> Option<String> {
    binary_quiet(fdim::fdim, minmax_ref::fdim, a, b)
}
fn check_fmod(a: f64, b: f64) -> Option<String> {
    binary_quiet(fmod::fmod, |a, b| a % b, a, b)
}
/// `fmodf` on the low halves: bit-exact against the host's `%`, a quiet NaN
/// where the host gives a NaN.
fn check_fmodf(a: f64, b: f64) -> Option<String> {
    let (a, b) = (lo32(a), lo32(b));
    let (r, want) = (reg32(fmodf::fmodf(a, b)), a % b);
    let r = match r {
        Ok(r) => r,
        Err(m) => return Some(format!("{} {} -> {m}", class32(a), class32(b))),
    };
    let bad = if want.is_nan() {
        !r.is_nan() || r.to_bits() & (1 << 22) == 0
    } else {
        r.to_bits() != want.to_bits()
    };
    bad.then(|| {
        format!(
            "{} {} -> {:#x}, want {:#x}",
            class32(a),
            class32(b),
            r.to_bits(),
            want.to_bits()
        )
    })
}
/// The `i32` exponent is the low half of `b`'s bits.
fn check_powi(a: f64, b: f64) -> Option<String> {
    let n = b.to_bits() as u32 as i32;
    same_f64(
        powidf2::__powidf2(a, n),
        program_test::builtins::powidf2::powi(a, n),
    )
    .map(|m| format!("{} ^ {n} -> {m}", class(a)))
}
fn check_fix(a: f64, _: f64) -> Option<String> {
    let (got, want) = (fixunsdfdi::__fixunsdfdi(a), a as u64);
    (got != want).then(|| {
        let kind = if got.abs_diff(want) == 1 {
            "off by one"
        } else {
            "far"
        };
        format!("{} -> {kind}", class(a))
    })
}
fn check_fixdi(a: f64, _: f64) -> Option<String> {
    let (got, want) = (fixdfdi::__fixdfdi(a), a as i64);
    (got != want).then(|| {
        let kind = if got.abs_diff(want) == 1 {
            "off by one"
        } else {
            "far"
        };
        format!("{} -> {kind}", class(a))
    })
}
/// The `i64` input travels in the bits of `a`; `b`'s sign bit negates it.
fn check_floatdi(a: f64, b: f64) -> Option<String> {
    let i = a.to_bits() as i64;
    let i = if b.is_sign_negative() {
        i.wrapping_neg()
    } else {
        i
    };
    same_f64(floatdidf::__floatdidf(i), i as f64)
        .map(|m| format!("bits {} -> {m}", 64 - i.unsigned_abs().leading_zeros()))
}
/// The `i32` input is the low half of `a`'s bits, negated if `b` is negative.
fn check_floatsi(a: f64, b: f64) -> Option<String> {
    let i = a.to_bits() as i32;
    let i = if b.is_sign_negative() {
        i.wrapping_neg()
    } else {
        i
    };
    same_f64(floatsidf::__floatsidf(i), i as f64)
        .map(|m| format!("bits {} -> {m}", 32 - i.unsigned_abs().leading_zeros()))
}
/// The `u32` input is the low half of `a`'s bits.
fn check_floatunsi(a: f64, _: f64) -> Option<String> {
    let i = a.to_bits() as u32;
    same_f64(floatunsidf::__floatunsidf(i), i as f64)
        .map(|m| format!("bits {} -> {m}", 32 - i.leading_zeros()))
}
/// The `u64` input travels in the bits of `a`.
fn check_float(a: f64, _: f64) -> Option<String> {
    let i = a.to_bits();
    same_f64(floatundidf::__floatundidf(i), i as f64)
        .map(|m| format!("bits {} -> {m}", 64 - i.leading_zeros()))
}

// ------------------------------------------------------------------ f32

/// The f32 of an f32 builtin's result register, which must be zero-extended.
fn reg32(r: u64) -> Result<f32, String> {
    if r >> 32 == 0 {
        Ok(f32::from_bits(r as u32))
    } else {
        Err(format!("high half set: {r:#x}"))
    }
}

/// The f32 in the low half of `x`'s bits (the f32 builtins' inputs).
fn lo32(x: f64) -> f32 {
    f32::from_bits(x.to_bits() as u32)
}
fn class32(x: f32) -> &'static str {
    let b = x.to_bits() & 0x7FFF_FFFF;
    match b {
        0 => "zero",
        1..=0x7F_FFFF => "sub",
        0x0080_0000 => "min_pos",
        0x7F7F_FFFF => "max",
        0x7F80_0000 => "inf",
        _ if b > 0x7F80_0000 => "nan",
        _ => "normal",
    }
}
fn check_ge32(a: f64, b: f64) -> Option<String> {
    let (a, b) = (lo32(a), lo32(b));
    let r = gesf2::__gesf2(a, b);
    ((r >= 0) != (a >= b)).then(|| {
        format!(
            "{} {} -> ret {r}, a >= b is {}",
            class32(a),
            class32(b),
            a >= b
        )
    })
}
fn check_gt32(a: f64, b: f64) -> Option<String> {
    let (a, b) = (lo32(a), lo32(b));
    let r = gtsf2::__gtsf2(a, b);
    ((r > 0) != (a > b)).then(|| {
        format!(
            "{} {} -> ret {r}, a > b is {}",
            class32(a),
            class32(b),
            a > b
        )
    })
}
fn le_family32(r: i64, pred: bool, host: bool, a: f32, b: f32) -> Option<String> {
    let want = match a.partial_cmp(&b) {
        Some(std::cmp::Ordering::Less) => -1,
        Some(std::cmp::Ordering::Equal) => 0,
        Some(std::cmp::Ordering::Greater) | None => 1,
    };
    if r != want {
        Some(format!(
            "{} {} -> ret {r}, want {want}",
            class32(a),
            class32(b)
        ))
    } else {
        (pred != host).then(|| format!("{} {} -> ret {r}, predicate wrong", class32(a), class32(b)))
    }
}
fn check_le32(a: f64, b: f64) -> Option<String> {
    let (a, b) = (lo32(a), lo32(b));
    let r = lesf2::__lesf2(a, b);
    le_family32(r, r <= 0, a <= b, a, b)
}
fn check_lt32(a: f64, b: f64) -> Option<String> {
    let (a, b) = (lo32(a), lo32(b));
    let r = ltsf2::__ltsf2(a, b);
    le_family32(r, r < 0, a < b, a, b)
}
fn check_eq32(a: f64, b: f64) -> Option<String> {
    let (a, b) = (lo32(a), lo32(b));
    let r = eqsf2::__eqsf2(a, b);
    le_family32(r, r == 0, a == b, a, b)
}
fn check_ne32(a: f64, b: f64) -> Option<String> {
    let (a, b) = (lo32(a), lo32(b));
    let r = nesf2::__nesf2(a, b);
    le_family32(r, r != 0, a != b, a, b)
}
fn check_unord32(a: f64, b: f64) -> Option<String> {
    let (a, b) = (lo32(a), lo32(b));
    let (r, want) = (
        unordsf2::__unordsf2(a, b),
        i64::from(a.is_nan() || b.is_nan()),
    );
    (r != want).then(|| format!("{} {} -> ret {r}, want {want}", class32(a), class32(b)))
}
fn check_extend(a: f64, _: f64) -> Option<String> {
    let a = lo32(a);
    same_f64(extendsfdf2::__extendsfdf2(a), a as f64).map(|m| format!("{} -> {m}", class32(a)))
}
fn check_sqrt(a: f64, _: f64) -> Option<String> {
    let (got, want) = (sqrt::sqrt(a), program_test::builtins::sqrt::reference(a));
    (got.to_bits() != want.to_bits()).then(|| {
        format!(
            "{} -> want {:#x} got {:#x}",
            class(a),
            want.to_bits(),
            got.to_bits()
        )
    })
}
fn check_sqrtf(a: f64, _: f64) -> Option<String> {
    let a = lo32(a);
    let (got, want) = (
        sqrtf::sqrtf(a),
        program_test::builtins::sqrtf::reference(a).to_bits() as u64,
    );
    (got != want).then(|| format!("{} -> want {want:#x} got {got:#x}", class32(a)))
}

/// A positive double whose square root is near a rounding midpoint: the top
/// 53 bits of `m²` or of `(m + ½)² = m² + m + ¼` for a random 53-bit `m`,
/// moved by up to two ulps, in a random binade (subnormals included).
fn sqrt_mid(rng: &mut Rng) -> (f64, f64) {
    let m = (1u128 << 52) | (rng.next_u64() & MANT) as u128;
    let sq = if rng.bool() { m * m } else { m * m + m };
    let top = (sq >> (sq.ilog2() - 52)) as u64;
    let frac = (top as i64 + rng.below(5) as i64 - 2) as u64 & MANT;
    (f64::from_bits(rng.below(0x7ff) << 52 | frac), 0.0)
}

fn check_cbrtf(a: f64, _: f64) -> Option<String> {
    let a = lo32(a);
    let (got, want) = (
        cbrtf::cbrtf(a),
        program_test::builtins::cbrtf::reference(a).to_bits() as u64,
    );
    (got != want).then(|| format!("{} -> want {want:#x} got {got:#x}", class32(a)))
}
fn check_cbrt(a: f64, _: f64) -> Option<String> {
    let (got, want) = (cbrt::cbrt(a), program_test::builtins::cbrt::reference(a));
    (got.to_bits() != want.to_bits())
        .then(|| format!("{a:e} ({:#x}) -> want {want:e} got {got:e}", a.to_bits()))
}
/// `fmaf`'s operands: `x`, `y` in the low halves of `a`, `b`, `z` in the high
/// half of `b`.
fn fma3(a: f64, b: f64) -> (f32, f32, f32) {
    (lo32(a), lo32(b), f32::from_bits((b.to_bits() >> 32) as u32))
}
fn fma3_bits(x: f32, y: f32, z: f32) -> (f64, f64) {
    (
        f32_bits(x),
        f64::from_bits(u64::from(z.to_bits()) << 32 | u64::from(y.to_bits())),
    )
}
fn check_fmaf(a: f64, b: f64) -> Option<String> {
    let (x, y, z) = fma3(a, b);
    let (got, want) = (
        fmaf::fmaf(x, y, z),
        program_test::builtins::fmaf::reference(x, y, z).to_bits() as u64,
    );
    (got != want).then(|| {
        format!(
            "{} * {} + {} -> want {want:#x} got {got:#x}",
            class32(x),
            class32(y),
            class32(z)
        )
    })
}
fn fma_class(rng: &mut Rng) -> (f64, f64) {
    use program_test::host::f32class::draw;
    fma3_bits(draw(rng), draw(rng), draw(rng))
}
/// `z` near `-(x·y)` (rounded, then moved by a few ulps): the exact sum is the
/// product's low part, down to a subnormal or zero.
fn fma_cancel(rng: &mut Rng) -> (f64, f64) {
    let (ex, ey) = (rng.below(0x100), rng.below(0x100));
    let (x, y) = (lo32(with_exp32(rng, ex)), lo32(with_exp32(rng, ey)));
    let p = -(x * y);
    let z = f32::from_bits((p.to_bits() as i32).wrapping_add(rng.below(9) as i32 - 4) as u32);
    fma3_bits(x, y, z)
}
/// `z` near half an ulp of the rounded product (moved by up to an ulp of `z`):
/// the result hangs on the sticky bits far below the product's last one.
fn fma_mid(rng: &mut Rng) -> (f64, f64) {
    let (ex, ey) = (64 + rng.below(128), 64 + rng.below(128));
    let (x, y) = (lo32(with_exp32(rng, ex)), lo32(with_exp32(rng, ey)));
    let e = ((x * y).abs().to_bits() >> 23).saturating_sub(24);
    let m = (e << 23).wrapping_add(rng.below(3) as u32).wrapping_sub(1) & 0x7FFF_FFFF;
    let z = f32::from_bits(if rng.bool() { m | 1 << 31 } else { m });
    fma3_bits(x, y, z)
}
/// Random exponents for all three, `z`'s near the product's.
fn fma_exp(rng: &mut Rng) -> (f64, f64) {
    let (ex, ey) = (rng.below(0x100), rng.below(0x100));
    let ez = (ex + ey + rng.below(80)).saturating_sub(167).min(0xFF);
    let (x, y, z) = (
        lo32(with_exp32(rng, ex)),
        lo32(with_exp32(rng, ey)),
        lo32(with_exp32(rng, ez)),
    );
    fma3_bits(x, y, z)
}

thread_local! {
    /// `fma`'s addend `z`: its families set it next to the `x`, `y` they
    /// return, `check_fma` takes it (0 in the exponent sweep, `x · y + 0`).
    static FMA_Z: Cell<f64> = const { Cell::new(0.0) };
}
fn fma64_args(x: f64, y: f64, z: f64) -> (f64, f64) {
    FMA_Z.with(|c| c.set(z));
    (x, y)
}
fn check_fma(x: f64, y: f64) -> Option<String> {
    let z = FMA_Z.with(|c| c.replace(0.0));
    let (got, want) = (
        fma::fma(x, y, z),
        program_test::builtins::fma::reference(x, y, z),
    );
    if got.to_bits() == want.to_bits() || (got.is_nan() && want.is_nan()) {
        return None;
    }
    Some(format!(
        "{} * {} + {} (z={:#018x}) -> want {:#x} got {:#x}",
        class(x),
        class(y),
        class(z),
        z.to_bits(),
        want.to_bits(),
        got.to_bits()
    ))
}
fn fma64_class(rng: &mut Rng) -> (f64, f64) {
    fma64_args(draw(rng), draw(rng), draw(rng))
}
/// `z` near `-(x·y)` (rounded, then moved by a few ulps): the exact sum is the
/// product's low part, down to a subnormal or zero.
fn fma64_cancel(rng: &mut Rng) -> (f64, f64) {
    let (ex, ey) = (rng.below(0x800), rng.below(0x800));
    let (x, y) = (with_exp(rng, ex), with_exp(rng, ey));
    let p = -(x * y);
    let z = f64::from_bits((p.to_bits() as i64).wrapping_add(rng.below(9) as i64 - 4) as u64);
    fma64_args(x, y, z)
}
/// `z` near half an ulp of the rounded product (moved by up to an ulp of `z`):
/// the result hangs on the sticky bits far below the product's last one.
fn fma64_mid(rng: &mut Rng) -> (f64, f64) {
    let (ex, ey) = (512 + rng.below(1024), 512 + rng.below(1024));
    let (x, y) = (with_exp(rng, ex), with_exp(rng, ey));
    let e = ((x * y).abs().to_bits() >> 52).saturating_sub(53);
    let m = (e << 52).wrapping_add(rng.below(3)).wrapping_sub(1) & !SIGN;
    fma64_args(x, y, f64::from_bits(if rng.bool() { m | SIGN } else { m }))
}
/// Random exponents for all three, `z`'s near the product's.
fn fma64_exp(rng: &mut Rng) -> (f64, f64) {
    let (ex, ey) = (rng.below(0x800), rng.below(0x800));
    let ez = (ex + ey + rng.below(240)).saturating_sub(1143).min(0x7FF);
    let (x, y, z) = (with_exp(rng, ex), with_exp(rng, ey), with_exp(rng, ez));
    fma64_args(x, y, z)
}

fn check_truncdfsf2(a: f64, _: f64) -> Option<String> {
    let (got, want) = (reg32(truncdfsf2::__truncdfsf2(a)), a as f32);
    let got = match got {
        Ok(got) => got,
        Err(m) => return Some(format!("{} -> {m}", class(a))),
    };
    if got.to_bits() == want.to_bits() || (got.is_nan() && want.is_nan()) {
        return None;
    }
    let kind = if got.is_nan() || want.is_nan() {
        "nan"
    } else if got.to_bits() ^ want.to_bits() == 1 << 31 {
        "sign"
    } else if got.to_bits().abs_diff(want.to_bits()) == 1 {
        "1ulp"
    } else {
        "far"
    };
    Some(format!(
        "{} -> want {} got {} ({kind})",
        class(a),
        class32(want),
        class32(got)
    ))
}

/// The f32 min/max builtins (low halves of `a`'s and `b`'s bits): the
/// result register is zero-extended, bit-exact against the reference, and a
/// quiet NaN where the reference gives a NaN.
fn minmax32(
    f: extern "C" fn(f32, f32) -> u64,
    host: fn(f32, f32) -> f32,
    a: f64,
    b: f64,
) -> Option<String> {
    let (a, b) = (lo32(a), lo32(b));
    let (r, want) = (f(a, b), host(a, b));
    let ok = if r >> 32 != 0 {
        false
    } else if want.is_nan() {
        r as u32 & 0x7FFF_FFFF >= 0x7FC0_0000
    } else {
        r as u32 == want.to_bits()
    };
    (!ok).then(|| {
        format!(
            "{} {} -> {r:#x}, want {:#x}",
            class32(a),
            class32(b),
            want.to_bits()
        )
    })
}
fn check_fmin_num32(a: f64, b: f64) -> Option<String> {
    minmax32(fminimum_numf::fminimum_numf, minmaxf_ref::minimum_num, a, b)
}
fn check_fmax_num32(a: f64, b: f64) -> Option<String> {
    minmax32(fmaximum_numf::fmaximum_numf, minmaxf_ref::maximum_num, a, b)
}
fn check_fmin32(a: f64, b: f64) -> Option<String> {
    minmax32(fminimumf::fminimumf, minmaxf_ref::minimum, a, b)
}
fn check_fmax32(a: f64, b: f64) -> Option<String> {
    minmax32(fmaximumf::fmaximumf, minmaxf_ref::maximum, a, b)
}

/// The zero-extended f32 result register `got` against the host's `want`:
/// bit for bit, or a quiet NaN where `want` is a NaN.
fn same_reg32(got: u64, want: f32) -> Option<String> {
    if got >> 32 != 0 {
        return Some(format!("{} -> high half set", class32(want)));
    }
    let g = f32::from_bits(got as u32);
    if want.is_nan() {
        return (!g.is_nan() || got & 0x40_0000 == 0).then(|| "nan -> not a quiet NaN".into());
    }
    same_f32(got, want)
}
fn check_add32(a: f64, b: f64) -> Option<String> {
    let (a, b) = (lo32(a), lo32(b));
    same_reg32(addsf3::__addsf3(a, b), a + b)
}
fn check_sub32(a: f64, b: f64) -> Option<String> {
    let (a, b) = (lo32(a), lo32(b));
    same_reg32(subsf3::__subsf3(a, b), a - b)
}
fn check_fdimf(a: f64, b: f64) -> Option<String> {
    let (a, b) = (lo32(a), lo32(b));
    let want = if a.is_nan() || b.is_nan() {
        f32::NAN
    } else if a > b {
        a - b
    } else {
        0.0
    };
    same_reg32(fdimf::fdimf(a, b), want)
}
/// f32 pairs whose sum or difference rounds: `b`'s exponent `0..=27` below
/// `a`'s, its significand random or with the bits below `a`'s ulp on a
/// midpoint, one off it or zero; and pairs that cancel (`b` near `-a`).
fn add_mid32(rng: &mut Rng) -> (f64, f64) {
    let ea = rng.below(0x100);
    let a = lo32(with_exp32(rng, ea)).to_bits();
    let d = rng.below(28) as u32;
    let eb = (ea as u32).saturating_sub(d);
    let low = if d == 0 { 0 } else { (1u32 << d.min(24)) - 1 };
    let half = if d == 0 { 0 } else { 1u32 << (d.min(24) - 1) };
    let r = rng.next_u64() as u32;
    let m = match rng.below(5) {
        0 => r & 0x7F_FFFF & !low | half,
        1 => (r & 0x7F_FFFF & !low | half).wrapping_add(1) & 0x7F_FFFF,
        2 => (r & 0x7F_FFFF & !low | half).wrapping_sub(1) & 0x7F_FFFF,
        3 => r & 0x7F_FFFF & !low,
        _ => r & 0x7F_FFFF,
    };
    let b = eb << 23 | m | if rng.bool() { 1 << 31 } else { 0 };
    let b = if rng.below(4) == 0 {
        // `-a` with its low significand bits redrawn: a cancellation.
        let mask = (1u32 << rng.below(24)) - 1;
        (a ^ 1 << 31) & !mask | r & mask
    } else {
        b
    };
    if rng.bool() {
        (f32_bits(f32::from_bits(a)), f32_bits(f32::from_bits(b)))
    } else {
        (f32_bits(f32::from_bits(b)), f32_bits(f32::from_bits(a)))
    }
}

/// `__mulsf3` against the host's f32 product: bit for bit, or a quiet NaN
/// (zero high half) where the host gives a NaN.
fn check_mul32(a: f64, b: f64) -> Option<String> {
    let (a, b) = (lo32(a), lo32(b));
    let (got, want) = (mulsf3::__mulsf3(a, b), a * b);
    let ok = if want.is_nan() {
        got >> 32 == 0 && got & 0x7FFF_FFFF >= 0x7FC0_0000
    } else {
        got == want.to_bits() as u64
    };
    (!ok).then(|| {
        format!(
            "{} {} -> want {:#x} got {got:#x}",
            class32(a),
            class32(b),
            want.to_bits()
        )
    })
}
/// f32 products on or next to a rounding midpoint
/// (`program_test::builtins::mulsf3::near_mul32`), with random high halves
/// one time in two.
fn mul_mid32(rng: &mut Rng) -> (f64, f64) {
    let (a, b) = program_test::builtins::mulsf3::near_mul32(rng);
    let hi = |rng: &mut Rng| if rng.bool() { rng.next_u64() << 32 } else { 0 };
    (
        f64::from_bits(hi(rng) | u64::from(a.to_bits())),
        f64::from_bits(hi(rng) | u64::from(b.to_bits())),
    )
}

/// `__powisf2` against compiler-rt's square and multiply on the host's f32:
/// bit for bit, zero-extended, or a quiet NaN (zero high half) where it gives
/// a NaN. The `i32` exponent is the low half of `b`'s bits.
fn check_powi32(a: f64, b: f64) -> Option<String> {
    let (x, n) = (lo32(a), b.to_bits() as u32 as i32);
    let (got, want) = (
        powisf2::__powisf2(x, n),
        program_test::builtins::powisf2::powi(x, n),
    );
    let ok = if want.is_nan() {
        got >> 32 == 0 && got & 0x7FFF_FFFF >= 0x7FC0_0000
    } else {
        got == u64::from(want.to_bits())
    };
    (!ok).then(|| {
        format!(
            "{} ^ {n} -> want {:#x} got {got:#x}",
            class32(x),
            want.to_bits()
        )
    })
}
/// A `__powisf2` exponent as the low half of an f64's bits: small, any `i32`,
/// or all ones below a random bit (the most products), either sign, random
/// high bits.
fn powi32_exp(rng: &mut Rng) -> f64 {
    let n = match rng.below(3) {
        0 => rng.below(64) as u32,
        1 => rng.next_u64() as u32,
        _ => u32::MAX >> (1 + rng.below(31)),
    };
    let n = if rng.bool() { n.wrapping_neg() } else { n };
    f64::from_bits(rng.next_u64() << 32 | u64::from(n))
}
fn powi32_class(rng: &mut Rng) -> (f64, f64) {
    (
        f32_bits(program_test::host::f32class::draw(rng)),
        powi32_exp(rng),
    )
}
fn powi32_raw(rng: &mut Rng) -> (f64, f64) {
    (f64::from_bits(rng.next_u64()), powi32_exp(rng))
}
/// A base near 1, where long chains stay finite.
fn powi32_near_one(rng: &mut Rng) -> (f64, f64) {
    let d = (rng.next_u64() as u32) >> (9 + rng.below(23));
    let one = 1f32.to_bits();
    let a = f32::from_bits(if rng.bool() { one + d } else { one - d });
    (f32_bits(if rng.bool() { a } else { -a }), powi32_exp(rng))
}

/// `__divsf3` of the low halves: bit-exact against the host's f32 `/`, the
/// result zero-extended, and every NaN exactly `f32::NAN`.
fn check_divsf3(a: f64, b: f64) -> Option<String> {
    let (a, b) = (lo32(a), lo32(b));
    let got = divsf3::__divsf3(a, b);
    let q = a / b;
    let want = if q.is_nan() {
        0x7FC0_0000
    } else {
        u64::from(q.to_bits())
    };
    (got != want).then(|| {
        format!(
            "{} {} -> want {want:#x} got {got:#x} ({})",
            class32(a),
            class32(b),
            if got >> 32 != 0 {
                "high half"
            } else {
                class32(f32::from_bits(got as u32))
            }
        )
    })
}
fn near_div32(rng: &mut Rng) -> (f64, f64) {
    let (a, b) = program_test::builtins::divsf3::near_div(rng);
    (f32_bits(a), f32_bits(b))
}
fn near_div_subnormal32(rng: &mut Rng) -> (f64, f64) {
    let (a, b) = program_test::builtins::divsf3::near_div_subnormal(rng);
    (f32_bits(a), f32_bits(b))
}

/// `got` (the result register) is `want`, bit for bit and zero-extended (the
/// integer-to-f32 results are never NaN).
fn same_f32(got: u64, want: f32) -> Option<String> {
    let got = match reg32(got) {
        Ok(got) => got,
        Err(m) => return Some(format!("{} -> {m}", class32(want))),
    };
    (got.to_bits() != want.to_bits()).then(|| {
        let kind = if (got.to_bits() ^ want.to_bits()) == 1 << 31 {
            "sign"
        } else if got.to_bits().abs_diff(want.to_bits()) == 1 {
            "1ulp"
        } else {
            "far"
        };
        format!("{} -> {kind}", class32(want))
    })
}
fn check_fixu32(a: f64, _: f64) -> Option<String> {
    let a = lo32(a);
    let (got, want) = (fixunssfdi::__fixunssfdi(a), a as u64);
    (got != want).then(|| format!("{} -> got {got}, want {want}", class32(a)))
}
fn check_fixs32(a: f64, _: f64) -> Option<String> {
    let a = lo32(a);
    let (got, want) = (fixsfdi::__fixsfdi(a), a as i64);
    (got != want).then(|| format!("{} -> got {got}, want {want}", class32(a)))
}
/// The conversions to the 128-bit integers: Rust's saturating `as u128`,
/// `as i128`, exactly.
fn check_fixti(a: f64, _: f64) -> Option<String> {
    let (got, want) = (fixunsdfti::__fixunsdfti(a), a as u128);
    (got != want).then(|| format!("{} -> got {got:#x}, want {want:#x}", class(a)))
}
fn check_fixsti(a: f64, _: f64) -> Option<String> {
    let (got, want) = (fixdfti::__fixdfti(a), a as i128);
    (got != want).then(|| format!("{} -> got {got:#x}, want {want:#x}", class(a)))
}
fn check_fixu32ti(a: f64, _: f64) -> Option<String> {
    let a = lo32(a);
    let (got, want) = (fixunssfti::__fixunssfti(a), a as u128);
    (got != want).then(|| format!("{} -> got {got:#x}, want {want:#x}", class32(a)))
}
fn check_fixs32ti(a: f64, _: f64) -> Option<String> {
    let a = lo32(a);
    let (got, want) = (fixsfti::__fixsfti(a), a as i128);
    (got != want).then(|| format!("{} -> got {got:#x}, want {want:#x}", class32(a)))
}
/// The `u32` (`i32`) input in the low half of `a`'s bits, the `u64` (`i64`)
/// input in all of them.
fn check_floatu32(a: f64, _: f64) -> Option<String> {
    let i = a.to_bits() as u32;
    same_f32(floatunsisf::__floatunsisf(i), i as f32)
}
fn check_floats32(a: f64, _: f64) -> Option<String> {
    let i = a.to_bits() as u32 as i32;
    same_f32(floatsisf::__floatsisf(i), i as f32)
}
fn check_floatu64_32(a: f64, _: f64) -> Option<String> {
    let i = a.to_bits();
    same_f32(floatundisf::__floatundisf(i), i as f32)
        .map(|m| format!("bits {} -> {m}", 64 - i.leading_zeros()))
}
fn check_floats64_32(a: f64, _: f64) -> Option<String> {
    let i = a.to_bits() as i64;
    same_f32(floatdisf::__floatdisf(i), i as f32)
        .map(|m| format!("bits {} -> {m}", 64 - i.unsigned_abs().leading_zeros()))
}
/// Integers near f32's rounding points (`f32class::draw_round_u64`), in the
/// bits of an `f64`, either sign one time in two (as an `i64`).
fn int_mid32(rng: &mut Rng) -> (f64, f64) {
    let v = program_test::host::f32class::draw_round_u64(rng, 64);
    let v = if rng.bool() { v } else { v.wrapping_neg() };
    (f64::from_bits(v), 0.0)
}
/// The same below `2^32`, with random high bits one time in two.
fn int_mid32_low(rng: &mut Rng) -> (f64, f64) {
    let v = program_test::host::f32class::draw_round_u64(rng, 32);
    let v = if rng.bool() {
        v
    } else {
        (v as u32).wrapping_neg() as u64
    };
    let hi = if rng.bool() { rng.next_u64() << 32 } else { 0 };
    (f64::from_bits(hi | v), 0.0)
}

/// An f32 of biased exponent `e` with an edge or random fraction, randomly
/// signed, in the bits of an `f64`.
fn with_exp32(rng: &mut Rng, e: u64) -> f64 {
    let m = match rng.below(8) {
        0 => 0,
        1 => 1,
        2 => 0x7F_FFFF,
        3 => 1 << 22,
        4 => 1 << 22 | 1,
        5 => (1 << 22) - 1,
        _ => rng.next_u64() & 0x7F_FFFF,
    };
    let bits = (e as u32) << 23 | m as u32;
    f64::from_bits(u64::from(if rng.bool() { bits | 1 << 31 } else { bits }))
}
fn f32_bits(x: f32) -> f64 {
    f64::from_bits(u64::from(x.to_bits()))
}
fn class_pair32(rng: &mut Rng) -> (f64, f64) {
    let a = program_test::host::f32class::draw(rng);
    let b = if rng.below(8) == 0 {
        a
    } else {
        program_test::host::f32class::draw(rng)
    };
    (f32_bits(a), f32_bits(b))
}
/// Raw registers: random high halves too.
fn raw_pair32(rng: &mut Rng) -> (f64, f64) {
    raw_pair(rng)
}
fn exp_pair32(rng: &mut Rng) -> (f64, f64) {
    let (ea, eb) = (rng.below(0x100), rng.below(0x100));
    (with_exp32(rng, ea), with_exp32(rng, eb))
}
/// f32s a few ulps apart, often of opposite sign.
fn neighbours32(rng: &mut Rng) -> (f64, f64) {
    let a = if rng.bool() {
        {
            let e = rng.below(4);
            lo32(with_exp32(rng, e))
        }
    } else {
        program_test::host::f32class::draw(rng)
    };
    let delta = rng.below(5) as i32 - 2;
    let bits = (a.to_bits() as i32).wrapping_add(delta) as u32;
    let b = f32::from_bits(if rng.bool() { bits ^ 1 << 31 } else { bits });
    if rng.bool() {
        (f32_bits(a), f32_bits(b))
    } else {
        (f32_bits(b), f32_bits(a))
    }
}
fn unary_class32(rng: &mut Rng) -> (f64, f64) {
    (f32_bits(program_test::host::f32class::draw(rng)), 0.0)
}
fn unary_exp32(rng: &mut Rng) -> (f64, f64) {
    let e = rng.below(0x100);
    (with_exp32(rng, e), 0.0)
}
/// A positive f32 whose cube root is near a rounding midpoint: the top 24
/// bits of `m³` or of `(m + ½)³ = (2m + 1)³ / 8` for a random 24-bit `m`,
/// moved by up to two ulps, in a random binade (subnormals included), of
/// either sign.
/// A positive or negative f64 whose cube root is near a rounding midpoint or
/// an exact cube (`program_test::builtins::cbrt::near_midpoint`).
fn cbrt_mid(rng: &mut Rng) -> (f64, f64) {
    (program_test::builtins::cbrt::near_midpoint(rng), 0.0)
}
fn cbrt_mid32(rng: &mut Rng) -> (f64, f64) {
    let m = (1u128 << 23) | (rng.next_u64() & 0x7f_ffff) as u128;
    let c = if rng.bool() {
        m * m * m
    } else {
        (2 * m + 1) * (2 * m + 1) * (2 * m + 1)
    };
    let top = (c >> (c.ilog2() - 23)) as u32;
    let frac = (top as i32 + rng.below(5) as i32 - 2) as u32 & 0x7f_ffff;
    let bits = (rng.bool() as u32) << 31 | (rng.below(0xff) as u32) << 23 | frac;
    (f64::from_bits(bits as u64), 0.0)
}
/// `f64`s near f32's rounding points: an exponent in or near f32's range
/// (subnormal results and overflow included), the 29 bits that the normal
/// rounding drops (more for a subnormal result) on a midpoint, one off it,
/// zero or random, and sometimes the kept bits all ones (a carry).
fn trunc_mid(rng: &mut Rng) -> (f64, f64) {
    let e = 1023 - 160 + rng.below(300);
    let hi = if rng.below(4) == 0 {
        (1 << 23) - 1
    } else {
        rng.next_u64() & ((1 << 23) - 1)
    };
    let lo = match rng.below(6) {
        0 => 1 << 28,
        1 => (1 << 28) + 1,
        2 => (1 << 28) - 1,
        3 => 0,
        4 => rng.next_u64() & ((1 << 29) - 1),
        _ => 1 << rng.below(29),
    };
    let sign = if rng.bool() { SIGN } else { 0 };
    (f64::from_bits(sign | e << 52 | hi << 29 | lo), 0.0)
}
/// Subnormal f32 results with the dropped bits exactly on, or one unit off,
/// a midpoint: `e` in `873..=896`, so `926 - e` bits are dropped.
fn trunc_sub_mid(rng: &mut Rng) -> (f64, f64) {
    let e = 873 + rng.below(24);
    let s = 926 - e;
    let frac = rng.next_u64() & MANT;
    let half = 1u64 << (s - 1);
    let low = match rng.below(3) {
        0 => half,
        1 => half + 1,
        _ => half - 1,
    };
    let frac = (frac & !((half << 1) - 1)) | (low & MANT);
    let sign = if rng.bool() { SIGN } else { 0 };
    (f64::from_bits(sign | e << 52 | frac), 0.0)
}

// ------------------------------------------------------ u128 and i128

/// The 128-bit input: the low half in `a`'s bits, the high half in `b`'s.
fn u128_of(a: f64, b: f64) -> u128 {
    (b.to_bits() as u128) << 64 | a.to_bits() as u128
}
fn check_floatunti(a: f64, b: f64) -> Option<String> {
    let i = u128_of(a, b);
    same_f64(floatuntidf::__floatuntidf(i), i as f64)
        .map(|m| format!("bits {} -> {m}", 128 - i.leading_zeros()))
}
fn check_floatti(a: f64, b: f64) -> Option<String> {
    let i = u128_of(a, b) as i128;
    same_f64(floattidf::__floattidf(i), i as f64)
        .map(|m| format!("bits {} -> {m}", 128 - i.unsigned_abs().leading_zeros()))
}
fn check_floatunti32(a: f64, b: f64) -> Option<String> {
    let i = u128_of(a, b);
    same_f32(floatuntisf::__floatuntisf(i), i as f32)
        .map(|m| format!("bits {} -> {m}", 128 - i.leading_zeros()))
}
fn check_floatti32(a: f64, b: f64) -> Option<String> {
    let i = u128_of(a, b) as i128;
    same_f32(floattisf::__floattisf(i), i as f32)
        .map(|m| format!("bits {} -> {m}", 128 - i.unsigned_abs().leading_zeros()))
}
/// `(lo, hi)` as the `(a, b)` of a check.
fn u128_pair(v: u128) -> (f64, f64) {
    (f64::from_bits(v as u64), f64::from_bits((v >> 64) as u64))
}
/// A `u128` of bit length `n` (`1..=128`) for a float of `p` significant bits:
/// below `p + 1` bits random, else `p` kept bits (all ones one time in two,
/// a carry) and the dropped bits on a midpoint, one off it, zero, all ones,
/// or a midpoint broken by one far bit (the sticky bit of the low half).
fn u128_len(rng: &mut Rng, n: u32, p: u32) -> u128 {
    let r = (rng.next_u64() as u128) << 64 | rng.next_u64() as u128;
    let top = 1u128 << (n - 1);
    if n <= p {
        return top | r & (top - 1);
    }
    let d = n - p;
    let kept = if rng.bool() {
        (1u128 << p) - 1
    } else {
        1 << (p - 1) | r & ((1 << (p - 1)) - 1)
    };
    let half = 1u128 << (d - 1);
    let far = 1u128 << rng.below(u64::from(d.min(64)));
    let low = [half, half + 1, half - 1, 0, (half << 1) - 1, half | far][rng.below(6) as usize];
    kept << d | low
}
/// Random bit lengths, near f64's (`mid53`) or f32's (`mid24`) rounding
/// points, either sign one time in two (as an `i128`).
fn u128_mid53(rng: &mut Rng) -> (f64, f64) {
    let n = 1 + rng.below(128) as u32;
    let v = u128_len(rng, n, 53);
    u128_pair(if rng.bool() { v } else { v.wrapping_neg() })
}
fn u128_mid24(rng: &mut Rng) -> (f64, f64) {
    let n = 1 + rng.below(128) as u32;
    let v = u128_len(rng, n, 24);
    u128_pair(if rng.bool() { v } else { v.wrapping_neg() })
}
/// Two `draw_u64` halves (edges, powers of two ±1, either half 0).
fn u128_draw(rng: &mut Rng) -> (f64, f64) {
    (f64::from_bits(draw_u64(rng)), f64::from_bits(draw_u64(rng)))
}
const U128_FAMILIES: &[(&str, Gen)] = &[
    ("raw", raw_pair),
    ("draw_u64", u128_draw),
    ("mid53", u128_mid53),
    ("mid24", u128_mid24),
];

// ------------------------------------------------------------ generators

/// The `f64` `s · 2^e` if it is exactly representable (normal or subnormal),
/// else `None`; randomly signed.
fn exact(rng: &mut Rng, s: u64, e: i32) -> Option<f64> {
    if s == 0 {
        return Some(0.0);
    }
    let n = 64 - s.leading_zeros() as i32;
    let top = e + n - 1; // unbiased exponent of the leading bit
    if top > 1023 || n > 53 {
        return None;
    }
    let bits = if top >= -1022 {
        ((top + 1023) as u64) << 52 | (s << (53 - n)) & MANT
    } else {
        // s · 2^e = s · 2^(e + 1074) units of 2^-1074
        let sh = e + 1074;
        if sh >= 0 {
            s << sh
        } else if (-sh) < 64 && s & ((1u64 << -sh) - 1) == 0 {
            s >> -sh
        } else {
            return None;
        }
    };
    Some(f64::from_bits(if rng.bool() { bits | SIGN } else { bits }))
}

/// Edge significand fields, or random ones.
fn edge_mant(rng: &mut Rng) -> u64 {
    match rng.below(8) {
        0 => 0,
        1 => 1,
        2 => MANT,
        3 => 1 << 51,
        4 => 1 << 51 | 1,
        5 => (1 << 51) - 1,
        _ => rng.next_u64() & MANT,
    }
}

fn with_exp(rng: &mut Rng, e: u64) -> f64 {
    let bits = e << 52 | edge_mant(rng);
    f64::from_bits(if rng.bool() { bits | SIGN } else { bits })
}

/// Any biased exponents, edge significands.
fn exp_pair(rng: &mut Rng) -> (f64, f64) {
    let (ea, eb) = (rng.below(0x800), rng.below(0x800));
    (with_exp(rng, ea), with_exp(rng, eb))
}

fn class_pair(rng: &mut Rng) -> (f64, f64) {
    let a = draw(rng);
    (a, if rng.below(8) == 0 { a } else { draw(rng) })
}

fn raw_pair(rng: &mut Rng) -> (f64, f64) {
    (
        f64::from_bits(rng.next_u64()),
        f64::from_bits(rng.next_u64()),
    )
}

/// A signed offset `±[1, 2^k)` with `k` uniform in `1..=max_bits`.
fn offset(rng: &mut Rng, max_bits: u32) -> i64 {
    let k = 1 + rng.below(max_bits.max(1) as u64) as u32;
    let t = 1 + rng.next_u64() % ((1u64 << k) - 1).max(1);
    if rng.bool() {
        -(t as i64)
    } else {
        t as i64
    }
}

fn inverse_mod_2_64(x: u64) -> u64 {
    let mut y = x;
    for _ in 0..5 {
        y = y.wrapping_mul(2u64.wrapping_sub(x.wrapping_mul(y)));
    }
    y
}

/// A random significand of exactly `n` bits (top bit set), odd if `odd`.
fn sig(rng: &mut Rng, n: u32, odd: bool) -> u64 {
    debug_assert!((1..=64).contains(&n));
    let top = 1u64 << (n - 1);
    let v = top | rng.next_u64() & (top - 1);
    if odd {
        v | 1
    } else {
        v
    }
}

/// A result exponent (of the leading bit) for a normal result: uniform,
/// or the lowest (`MIN_POSITIVE`) or highest (`MAX`, carries to infinity)
/// binade.
fn result_exp(rng: &mut Rng) -> i32 {
    match rng.below(4) {
        0 => -1022,
        1 => 1023,
        _ => -1022 + rng.below(2046) as i32,
    }
}

/// Splits `p = A · B` scaled by `2^e` into exactly representable operands
/// `A · 2^ea`, `B · 2^(e - ea)`, trying a few `ea`.
fn split(rng: &mut Rng, a: u64, b: u64, e: i32) -> Option<(f64, f64)> {
    let na = 64 - a.leading_zeros() as i32;
    let nb = 64 - b.leading_zeros() as i32;
    // a's leading bit exponent ea + na - 1 in [-1074, 1023]; same for b.
    let lo = (-1074 - na + 1).max(e - (1023 - nb + 1));
    let hi = (1023 - na + 1).min(e - (-1074 - nb + 1));
    if lo > hi {
        return None;
    }
    for _ in 0..8 {
        let ea = lo + rng.below((hi - lo + 1) as u64) as i32;
        if let (Some(x), Some(y)) = (exact(rng, a, ea), exact(rng, b, e - ea)) {
            return Some((x, y));
        }
    }
    None
}

/// `muldf3` operands whose exact product is on or near the midpoint between
/// two adjacent results at its own rounding position: integer factors with
/// `A · B ≡ 2^(k-1) + t · 2^y (mod 2^k)` (`t = 0` an exact tie), scaled so
/// that rounding drops exactly the low `k` bits. With 53 kept bits the result
/// is normal anywhere in the range (top binade included, where an all-ones
/// result carries to infinity); with fewer it is subnormal and `k` ranges up
/// to 105 bits (results down to a single unit, or rounding to zero).
fn mul_mid(rng: &mut Rng) -> (f64, f64) {
    loop {
        let k = if rng.bool() {
            1 + rng.below(53) as u32
        } else {
            54 + rng.below(52) as u32
        };
        let y = k.saturating_sub(53);
        let m = k - y; // modulus bits, 1..=53
        let a1 = sig(rng, 53 - y, true);
        let t = if m < 2 || rng.below(4) == 0 {
            0
        } else {
            offset(rng, (m - 2).min(40))
        };
        let mask = if m == 64 { u64::MAX } else { (1u64 << m) - 1 };
        let target = ((1u64 << (m - 1)) as i64).wrapping_add(t) as u64 & mask;
        let low = target.wrapping_mul(inverse_mod_2_64(a1)) & mask;
        let free = 53 - m; // bits of B above the modulus
        let high = if free == 0 {
            0
        } else {
            let nb = rng.below(free as u64 + 1) as u32;
            if nb == 0 {
                0
            } else {
                sig(rng, nb, false)
            }
        };
        let b = low | high << m;
        if b == 0 || b >= 1 << 53 {
            continue;
        }
        let a = a1 << y;
        let p = a as u128 * b as u128;
        let bits = 128 - p.leading_zeros() as i32;
        let kept = bits - k as i32;
        let e = if kept == 53 {
            // leading bit of the result at 2^(e + k + 52)
            result_exp(rng) - k as i32 - 52
        } else if (0..53).contains(&kept) {
            -1074 - k as i32
        } else {
            continue;
        };
        if let Some(r) = split(rng, a, b, e) {
            return r;
        }
    }
}

/// Divisors (below 2^53) of `2^n - 1` for `n` in `2..=54`, from trial
/// division (an unfactored cofactor is used as if prime).
fn mersenne_divisors() -> &'static Vec<Vec<u64>> {
    static D: OnceLock<Vec<Vec<u64>>> = OnceLock::new();
    D.get_or_init(|| {
        (0..=54u32)
            .map(|n| {
                if n < 2 {
                    return vec![];
                }
                let mut x = (1u64 << n) - 1;
                let mut primes = vec![];
                let mut p = 3u64;
                while p * p <= x && p < 1 << 20 {
                    while x.is_multiple_of(p) {
                        primes.push(p);
                        x /= p;
                    }
                    p += 2;
                }
                if x > 1 {
                    primes.push(x);
                }
                let mut divs = vec![1u64];
                for q in primes {
                    let more: Vec<u64> = divs.iter().map(|d| d * q).collect();
                    divs.extend(more);
                }
                divs.sort();
                divs.dedup();
                divs.retain(|&d| d < 1 << 53 && ((1u64 << n) - 1) / d < 1 << 53);
                divs
            })
            .collect()
    })
}

/// `muldf3` operands whose exact product is `(2^n - 1) · 2^j`, an all-ones
/// significand one bit longer than the result keeps: an exact tie that rounds
/// up into the next power of two (normal results: into the next binade or to
/// infinity; subnormal ones: into `MIN_POSITIVE` for `n = 53`). One draw in
/// two moves a factor by one or two units, just off the tie.
fn mul_carry(rng: &mut Rng) -> (f64, f64) {
    loop {
        let n = 2 + rng.below(53) as u32; // kept = n - 1 bits
        let divs = &mersenne_divisors()[n as usize];
        if divs.is_empty() {
            continue;
        }
        let c = divs[rng.below(divs.len() as u64) as usize];
        let d = ((1u64 << n) - 1) / c;
        let (mut a, mut b) = (c, d);
        if rng.bool() {
            let delta = 1 + rng.below(2);
            if rng.bool() {
                b = b.wrapping_add(delta)
            } else {
                b = b.wrapping_sub(delta)
            }
            if b == 0 || b >= 1 << 53 {
                continue;
            }
        }
        // spread the factors' sizes
        let sa = rng.below((53 - (64 - a.leading_zeros())) as u64 + 1) as u32;
        let sb = rng.below((53 - (64 - b.leading_zeros())) as u64 + 1) as u32;
        a <<= sa;
        b <<= sb;
        let p = a as u128 * b as u128;
        let bits = 128 - p.leading_zeros() as i32;
        let kept = n as i32 - 1;
        let k = bits - kept;
        let e = if kept == 53 {
            result_exp(rng) - k - 52
        } else {
            -1074 - k
        };
        if let Some(r) = split(rng, a, b, e) {
            return r;
        }
    }
}

/// `near_mul` products, anywhere in the exponent range.
fn mul_mid_wide(rng: &mut Rng) -> (f64, f64) {
    let (a, b) = near_mul(rng);
    let (ma, mb) = (a.to_bits() & (MANT | SIGN), b.to_bits() & (MANT | SIGN));
    // keep the significands, move the exponents
    // the product's leading bit is at 2^(ea + eb - 2046) or one above
    let e = result_exp(rng) + 2046;
    let ea = 1 + rng.below(0x7FE) as i64;
    let eb = e as i64 - ea;
    if !(1..=0x7FE).contains(&eb) {
        return (a, b);
    }
    (
        f64::from_bits(ma | (ea as u64) << 52),
        f64::from_bits(mb | (eb as u64) << 52),
    )
}

/// `near_div_parts` quotients (within a tiny fraction of an ulp of a normal
/// midpoint) scaled anywhere in the range: normal results in any binade,
/// top binade included, and one time in eight a subnormal result.
fn div_mid_wide(rng: &mut Rng) -> (f64, f64) {
    loop {
        let (a, b, _, _) = near_div_parts(rng);
        // a / b ≈ m · 2^-54 with m 54 bits: leading bit at 2^(ea - eb - 1)
        let x = if rng.below(8) == 0 {
            -1075 + rng.below(53) as i32
        } else {
            result_exp(rng)
        };
        // a = A · 2^ea, b = B · 2^eb, ea - eb = x + 1
        let na = 64 - a.leading_zeros() as i32;
        let lo = -1074 - na + 1;
        let hi = 1023 - na + 1;
        let ea = lo + rng.below((hi - lo + 1) as u64) as i32;
        if let (Some(p), Some(q)) = (exact(rng, a, ea), exact(rng, b, ea - x - 1)) {
            return (p, q);
        }
    }
}

/// `muldf3` operands whose exact product `p = A · B` drops `D` bits (65 to
/// 105) to a subnormal result, with `p mod 2^D = 2^(D-1) + T` and
/// `0 < T < 2^(D-64)`: just above a tie, and the only nonzero bits below the
/// half are in the low `D - 64` bits of `p`. In `__muldf3` those are exactly
/// the bits that the subnormal right shift moves out of `product_low` (the
/// product sits 11 or 12 bits up in the 128-bit `product_high:product_low`,
/// and the normal path already drops 64 of its bits), so only that shift's
/// sticky bit makes the result round up.
///
/// `A = a1 · 2^y` and `a1 · B ≡ 2^(M-1) + t (mod 2^M)` with `M = D - y`,
/// so `T = t · 2^y` for any `t` in `1..2^(M-64)`. For one odd `a1` (a `u128`
/// inverse), `B(t) = B(0) + t · a1⁻¹ mod 2^M` is scanned over all `t` for a
/// `B < 2^53`: one `a1` in about 2^11 has one. `M` is kept between 65 and 72
/// (the scan has `2^(M-64)` steps) and `a1` at 20 bits or more (`y <= 33`).
/// That search is too slow per draw, so the `(A, B, D)` triples come from a
/// pool built once; each draw picks one and splits the scale and signs
/// afresh.
fn mul_deep_sticky(rng: &mut Rng) -> (f64, f64) {
    let pool = deep_sticky_pool();
    loop {
        let (a, b, d) = pool[rng.below(pool.len() as u64) as usize];
        let (a, b) = if rng.bool() { (a, b) } else { (b, a) };
        if let Some(r) = split(rng, a, b, -1074 - d as i32) {
            return r;
        }
    }
}

/// The inverse of odd `x` modulo 2^128.
fn inverse_mod_2_128(x: u128) -> u128 {
    let mut y = x;
    for _ in 0..6 {
        y = y.wrapping_mul(2u128.wrapping_sub(x.wrapping_mul(y)));
    }
    y
}

/// One `mul_deep_sticky` triple `(A, B, D)`.
fn deep_sticky_triple(rng: &mut Rng) -> (u64, u64, u32) {
    let d = 65 + rng.below(41) as u32; // 65..=105
    let y_max = (d - 65).min(33);
    let y_min = d.saturating_sub(70).min(y_max);
    let y = y_min + rng.below((y_max - y_min + 1) as u64) as u32;
    let m = d - y; // modulus bits, 65..=72
    let mask = (1u128 << m) - 1;
    loop {
        let a1 = sig(rng, 53 - y, true);
        let inv = inverse_mod_2_128(a1 as u128) & mask;
        let mut b = (inv << (m - 1)) & mask; // t = 0
        for t in 1..1u128 << (m - 64) {
            b = (b + inv) & mask;
            if b != 0 && b < 1 << 53 {
                let a = a1 << y;
                let p = a as u128 * b;
                debug_assert_eq!(p & ((1u128 << d) - 1), (1u128 << (d - 1)) + (t << y));
                return (a, b as u64, d);
            }
        }
    }
}

/// The pool is built from a fixed number of shards, whatever the core count.
const POOL_SHARDS: usize = 16;
const POOL_PER_SHARD: usize = 1024 / POOL_SHARDS;

/// The default `FLOAT_MODEL_SEED`.
const DEFAULT_SEED: u64 = 0x5EED_F10A_7000_0001;

fn model_seed() -> u64 {
    env_u64("FLOAT_MODEL_SEED").unwrap_or(DEFAULT_SEED)
}

/// The pool: `POOL_SHARDS` shards of `POOL_PER_SHARD` triples, shard `i`
/// drawn from its own seed derived from `seed` and `i`. The shards are spread
/// over `threads` threads (each triple takes thousands of tries), and joined
/// in shard order, so the result does not depend on `threads`.
fn build_deep_sticky_pool(seed: u64, threads: usize) -> Vec<(u64, u64, u32)> {
    let threads = threads.clamp(1, POOL_SHARDS);
    let shard = |i: usize| {
        let mut rng = Rng::new(
            seed ^ 0xDEE9_571C_4000_0000 ^ (i as u64 + 1).wrapping_mul(0x9E37_79B9_7F4A_7C15),
        );
        (0..POOL_PER_SHARD)
            .map(|_| deep_sticky_triple(&mut rng))
            .collect::<Vec<_>>()
    };
    let mut shards: Vec<Vec<(u64, u64, u32)>> = vec![Vec::new(); POOL_SHARDS];
    std::thread::scope(|s| {
        let handles: Vec<_> = (0..threads)
            .map(|t| {
                let shard = &shard;
                s.spawn(move || {
                    (t..POOL_SHARDS)
                        .step_by(threads)
                        .map(|i| (i, shard(i)))
                        .collect::<Vec<_>>()
                })
            })
            .collect();
        for h in handles {
            for (i, v) in h.join().unwrap() {
                shards[i] = v;
            }
        }
    });
    shards.into_iter().flatten().collect()
}

fn deep_sticky_pool() -> &'static Vec<(u64, u64, u32)> {
    static POOL: OnceLock<Vec<(u64, u64, u32)>> = OnceLock::new();
    POOL.get_or_init(|| {
        let threads = std::thread::available_parallelism().map_or(4, |n| n.get());
        build_deep_sticky_pool(model_seed(), threads)
    })
}

/// `divdf3` operands with an exact subnormal quotient `m · 2^-(1074 + s)`
/// whose `s` dropped bits are `2^(s-1) + T`, `T > 0` small (one time in eight
/// negative, just below the tie): the remainder is zero, so only the
/// discarded bits of the subnormal right shift tell the result from a tie.
/// `b` is `±c · 2^j` with `c` odd (1 half the time, else up to 12 bits) and
/// `a = m · c` scaled to match, so the long division runs on a
/// non-power-of-two divisor too. One time in four the kept bits are all ones
/// (the result rounds up into the next binade or `MIN_POSITIVE`).
fn div_sub_sticky(rng: &mut Rng) -> (f64, f64) {
    loop {
        let c = if rng.bool() {
            1
        } else {
            let n = 2 + rng.below(11) as u32;
            sig(rng, n, true)
        };
        let nc = 64 - c.leading_zeros();
        let nm = 53 - nc + 1; // a = m · c fits 53 bits
        let s = 2 + rng.below(nm as u64 - 1) as u32; // dropped bits, 2..=nm
        let half = 1u64 << (s - 1);
        let t = offset(rng, (s - 1).min(30)).unsigned_abs();
        let t = if t >= half { 1 } else { t };
        let low = if rng.below(8) == 0 {
            half - t
        } else {
            half + t
        };
        let kept = nm - s;
        let high = if kept == 0 {
            0
        } else if rng.below(4) == 0 {
            (1u64 << kept) - 1
        } else {
            sig(rng, kept, false)
        };
        let m = high << s | low;
        let a = m * c;
        if a >= 1 << 53 {
            continue;
        }
        // a / b = m · 2^(ea - eb) with ea - eb = -1074 - s
        let e = -1074 - s as i32;
        let na = 64 - a.leading_zeros() as i32;
        let lo = -1074 - na + 1;
        let hi = 1023 - na + 1;
        let ea = lo + rng.below((hi - lo + 1) as u64) as i32;
        if let (Some(x), Some(y)) = (exact(rng, a, ea), exact(rng, c, ea - e)) {
            return (x, y);
        }
    }
}

/// `divdf3` quotients next to `MAX` and the overflow threshold: `a` within a
/// few ulps of `MAX` or of `2^1023`, `b` within a few ulps of 1 (either side),
/// one time in two both scaled down by the same power of two.
fn div_near_max(rng: &mut Rng) -> (f64, f64) {
    let a = if rng.bool() {
        0x7FEF_FFFF_FFFF_FFFF - rng.below(4)
    } else {
        0x7FE0_0000_0000_0000 + rng.below(4)
    };
    let b = if rng.bool() {
        0x3FF0_0000_0000_0000 + rng.below(4)
    } else {
        0x3FEF_FFFF_FFFF_FFFF - rng.below(4)
    };
    let k = if rng.bool() { 0 } else { rng.below(1023) } << 52;
    let sign = |rng: &mut Rng| if rng.bool() { SIGN } else { 0 };
    (
        f64::from_bits((a - k) | sign(rng)),
        f64::from_bits((b - k) | sign(rng)),
    )
}

/// Sums on or near a rounding midpoint: `b` is `2^d` units of `a`'s ulp
/// smaller in exponent and its low `d` bits are `100…0` plus a small offset,
/// so after alignment the dropped bits are on or near half an ulp. Random
/// signs make half of them subtractions; one time in four `a` is all ones
/// (a carry into the next binade, or to infinity in the top binade).
fn add_mid(rng: &mut Rng) -> (f64, f64) {
    loop {
        let d = 1 + rng.below(60) as u32;
        let a = if rng.below(4) == 0 {
            (1 << 53) - 1
        } else {
            sig(rng, 53, false)
        };
        let half = if d >= 54 { 0 } else { 1u64 << (d - 1) };
        let t = match rng.below(4) {
            0 => 0,
            _ => offset(rng, d.min(20)),
        };
        let low_mask = if d >= 53 {
            MANT | 1 << 52
        } else {
            (1u64 << d) - 1
        };
        let b =
            (sig(rng, 53, false) & !low_mask) | ((half as i64).wrapping_add(t) as u64 & low_mask);
        let b = b | 1 << 52;
        let x = match rng.below(4) {
            0 => 1023,
            1 => -1022 + rng.below(4) as i32,
            _ => -1022 + rng.below(2046) as i32,
        };
        let ea = x - 52;
        let eb = ea - d as i32;
        if let (Some(p), Some(q)) = (exact(rng, a, ea), exact(rng, b, eb)) {
            return (p, q);
        }
    }
}

/// Operands a few ulps apart, often of opposite sign (massive cancellation,
/// equality and order of neighbours, crossing exponent and sign boundaries).
fn neighbours(rng: &mut Rng) -> (f64, f64) {
    let a = match rng.below(4) {
        0 => {
            let e = rng.below(4);
            with_exp(rng, e)
        }
        1 => {
            let e = rng.below(0x800);
            with_exp(rng, e)
        }
        _ => draw(rng),
    };
    let delta = rng.below(5) as i64 - 2;
    let bits = (a.to_bits() as i64).wrapping_add(delta) as u64;
    let b = f64::from_bits(if rng.bool() { bits ^ SIGN } else { bits });
    if rng.bool() {
        (a, b)
    } else {
        (b, a)
    }
}

/// Both operands with a biased exponent of at most 2: sums and differences
/// across the subnormal / `MIN_POSITIVE` boundary.
fn tiny_pair(rng: &mut Rng) -> (f64, f64) {
    let g = |rng: &mut Rng| {
        let bits = rng.below(3) << 52 | rng.next_u64() & MANT;
        f64::from_bits(if rng.bool() { bits | SIGN } else { bits })
    };
    (g(rng), g(rng))
}

/// `u64` inputs (in the bits of an `f64`) whose dropped bits are on or near
/// half an ulp, with odd or even kept bits, or all ones (carry to the next
/// power of two, `u64::MAX` to 2^64).
fn u64_mid(rng: &mut Rng) -> (f64, f64) {
    let n = 54 + rng.below(11) as u32; // bit length, 54..=64
    let d = n - 53; // dropped bits
    let kept = if rng.below(4) == 0 {
        (1u64 << 53) - 1
    } else {
        sig(rng, 53, false)
    };
    let half = 1u64 << (d - 1);
    let low = match rng.below(4) {
        0 => half,
        1 => half + 1,
        2 => half - 1,
        _ => rng.next_u64() & ((1u64 << d) - 1),
    };
    (f64::from_bits(kept << d | low), 0.0)
}

fn u64_draw(rng: &mut Rng) -> (f64, f64) {
    (f64::from_bits(draw_u64(rng)), 0.0)
}

fn u64_short(rng: &mut Rng) -> (f64, f64) {
    let n = 1 + rng.below(64) as u32;
    (f64::from_bits(sig(rng, n, false)), 0.0)
}

/// `f64`s near the integer and saturation edges of `as u64`: within a few ulps
/// of `2^k` for `k` in `-2..=65` (`1.0`, `2^63`, `2^64` among them), either
/// sign, and halves.
fn fix_edges(rng: &mut Rng) -> (f64, f64) {
    let k = rng.below(68) as i64 - 2;
    let base = ((1023 + k) as u64) << 52;
    let bits = (base as i64 + rng.below(9) as i64 - 4) as u64;
    let x = f64::from_bits(if rng.below(4) == 0 { bits | SIGN } else { bits });
    let x = if rng.below(4) == 0 { x + 0.5 } else { x };
    (x, 0.0)
}

/// Values within a few ulps of `±2^k`, `k` in `-2..=130` (the one- and
/// two-word ranges of the 128-bit conversions and their saturation edges),
/// sometimes plus `0.5`.
fn fix128_edges(rng: &mut Rng) -> (f64, f64) {
    let k = rng.below(133) as i64 - 2;
    let base = ((1023 + k) as u64) << 52;
    let bits = (base as i64 + rng.below(9) as i64 - 4) as u64;
    let x = f64::from_bits(if rng.bool() { bits | SIGN } else { bits });
    let x = if rng.below(4) == 0 { x + 0.5 } else { x };
    (x, 0.0)
}

fn unary_exp(rng: &mut Rng) -> (f64, f64) {
    let e = rng.below(0x800);
    (with_exp(rng, e), 0.0)
}

fn unary_class(rng: &mut Rng) -> (f64, f64) {
    (draw(rng), 0.0)
}

fn unary_raw(rng: &mut Rng) -> (f64, f64) {
    (f64::from_bits(rng.next_u64()), 0.0)
}

// -------------------------------------------------------------- coverage

/// Coverage flags of one input (by the host's own result): an exact tie, a
/// `MIN_POSITIVE` result, a nonzero subnormal result, infinity from finite
/// operands, zero from nonzero finite operands.
const COVER: [&str; 5] = ["tie", "min_pos", "subnormal", "overflow", "underflow"];

/// `|x| = m · 2^e` with `m` the integer significand (`x` finite).
fn parts(x: f64) -> (u128, i32) {
    let bits = x.to_bits() & !SIGN;
    let e = (bits >> 52) as i32;
    if e == 0 {
        (bits as u128, -1074)
    } else {
        ((bits & MANT | 1 << 52) as u128, e - 1075)
    }
}

/// Whether the exact value `p · 2^e` (`p` < 2^120) lies exactly halfway
/// between `r` (its correct rounding) and a neighbour of `r`. Below a power
/// of two (in the normal range) the neighbour is half an ulp of `r` away, so
/// both spacings are
/// tried; infinity counts as 2^1024.
fn is_tie(p: u128, e: i32, r: f64) -> bool {
    let (mr, er) = if r.is_infinite() {
        (1 << 52, 972)
    } else {
        parts(r)
    };
    let half_at = |s: i32| (1..=120).contains(&s) && p & ((1u128 << s) - 1) == 1u128 << (s - 1);
    let s = er - e;
    half_at(s) || (mr.is_power_of_two() && er > -1074 && half_at(s - 1))
}

fn result_flags(ops: &[f64], r: f64) -> u8 {
    let finite = ops.iter().all(|x| x.is_finite());
    let nonzero = ops.iter().all(|&x| x != 0.0);
    let mut f = 0;
    if r.abs() == f64::MIN_POSITIVE {
        f |= 1 << 1;
    }
    if r.is_subnormal() {
        f |= 1 << 2;
    }
    if finite && r.is_infinite() {
        f |= 1 << 3;
    }
    if finite && nonzero && r == 0.0 {
        f |= 1 << 4;
    }
    f
}

fn cover_sum(a: f64, b: f64, r: f64) -> u8 {
    let mut f = result_flags(&[a, b], r);
    if a.is_finite() && b.is_finite() && a != 0.0 && b != 0.0 {
        let ((ma, ea), (mb, eb)) = (parts(a), parts(b));
        let e = ea.min(eb);
        if (ea - e).max(eb - e) <= 64 {
            let (x, y) = ((ma << (ea - e)) as i128, (mb << (eb - e)) as i128);
            let y = if (a < 0.0) != (b < 0.0) { -y } else { y };
            if is_tie((x + y).unsigned_abs(), e, r) {
                f |= 1;
            }
        }
    }
    f
}

fn cover_add(a: f64, b: f64) -> u8 {
    cover_sum(a, b, a + b)
}
fn cover_sub(a: f64, b: f64) -> u8 {
    cover_sum(a, -b, a - b)
}

fn cover_mul(a: f64, b: f64) -> u8 {
    let r = a * b;
    let mut f = result_flags(&[a, b], r);
    if a.is_finite() && b.is_finite() && a != 0.0 && b != 0.0 {
        let ((ma, ea), (mb, eb)) = (parts(a), parts(b));
        if is_tie(ma * mb, ea + eb, r.abs()) {
            f |= 1;
        }
    }
    f
}

fn cover_div(a: f64, b: f64) -> u8 {
    let r = a / b;
    let mut f = result_flags(&[a, b], r);
    if a.is_finite() && b.is_finite() && a != 0.0 && b != 0.0 {
        // a / b = A / B · 2^(ea - eb) is a tie with ulp 2^u when
        // A · 2^(ea - eb - u + 1) = (odd) · B.
        let ((ma, ea), (mb, eb)) = (parts(a), parts(b));
        let (mr, er) = if r.is_infinite() {
            (1 << 52, 972)
        } else {
            parts(r.abs())
        };
        let tie_at = |u: i32| {
            let k = ea - eb - u + 1;
            let (n, d) = if k >= 0 {
                if k > 70 {
                    return false;
                }
                (ma << k, mb)
            } else {
                if -k > 70 {
                    return false;
                }
                (ma, mb << -k)
            };
            n.is_multiple_of(d) && (n / d) & 1 == 1
        };
        if tie_at(er) || (mr.is_power_of_two() && er > -1074 && tie_at(er - 1)) {
            f |= 1;
        }
    }
    f
}

fn cover_float(a: f64, _: f64) -> u8 {
    let i = a.to_bits();
    let r = i as f64;
    let mut f = 0;
    if is_tie(i as u128, 0, r) {
        f |= 1;
    }
    if r == 18446744073709551616.0 {
        f |= 1 << 3; // rounds out of the u64 range
    }
    f
}

/// `cover_float` for the signed input of `check_floatdi`.
fn cover_floatdi(a: f64, b: f64) -> u8 {
    let i = a.to_bits() as i64;
    let i = if b.is_sign_negative() {
        i.wrapping_neg()
    } else {
        i
    };
    if is_tie(i.unsigned_abs() as u128, 0, (i as f64).abs()) {
        1
    } else {
        0
    }
}

/// `u64` families with a random sign for `b`, which `check_floatdi` and
/// `check_floatsi` read as "negate".
macro_rules! signed {
    ($($name:ident = $g:ident),* $(,)?) => {$(
        fn $name(rng: &mut Rng) -> (f64, f64) {
            let (a, _) = $g(rng);
            (a, if rng.bool() { -0.0 } else { 0.0 })
        }
    )*};
}
signed!(
    raw_signed = unary_raw,
    u64_draw_signed = u64_draw,
    u64_short_signed = u64_short,
    u64_mid_signed = u64_mid,
);

fn cover_none(_: f64, _: f64) -> u8 {
    0
}

/// A round-to-integer builtin against the host's operation, bit for bit;
/// a NaN must come back unchanged (the builtins do not quiet it).
fn round_int(f: extern "C" fn(f64) -> f64, host: fn(f64) -> f64, a: f64) -> Option<String> {
    let (got, want) = (f(a), if a.is_nan() { a } else { host(a) });
    (got.to_bits() != want.to_bits()).then(|| {
        format!(
            "{} -> want {:#x} got {:#x}",
            class(a),
            want.to_bits(),
            got.to_bits()
        )
    })
}
fn check_floor(a: f64, _: f64) -> Option<String> {
    round_int(floor::floor, f64::floor, a)
}
fn check_ceil(a: f64, _: f64) -> Option<String> {
    round_int(ceil::ceil, f64::ceil, a)
}
fn check_trunc(a: f64, _: f64) -> Option<String> {
    round_int(trunc::trunc, f64::trunc, a)
}
fn check_round(a: f64, _: f64) -> Option<String> {
    round_int(round::round, f64::round, a)
}
fn check_rint(a: f64, _: f64) -> Option<String> {
    round_int(rint::rint, f64::round_ties_even, a)
}

/// The f32 round-to-integer builtins, the f32 in the low half of `a`'s bits:
/// bit-exact against the host's operation, a NaN unchanged, bit for bit.
fn round_int32(f: extern "C" fn(f32) -> u64, host: fn(f32) -> f32, a: f64) -> Option<String> {
    let a = lo32(a);
    let (got, want) = (reg32(f(a)), if a.is_nan() { a } else { host(a) });
    let got = match got {
        Ok(got) => got,
        Err(m) => return Some(format!("{} -> {m}", class32(a))),
    };
    (got.to_bits() != want.to_bits()).then(|| {
        format!(
            "{} -> want {:#x} got {:#x}",
            class32(a),
            want.to_bits(),
            got.to_bits()
        )
    })
}
fn check_floorf(a: f64, _: f64) -> Option<String> {
    round_int32(floorf::floorf, f32::floor, a)
}
fn check_ceilf(a: f64, _: f64) -> Option<String> {
    round_int32(ceilf::ceilf, f32::ceil, a)
}
fn check_truncf(a: f64, _: f64) -> Option<String> {
    round_int32(truncf::truncf, f32::trunc, a)
}
fn check_roundf(a: f64, _: f64) -> Option<String> {
    round_int32(roundf::roundf, f32::round, a)
}
fn check_rintf(a: f64, _: f64) -> Option<String> {
    round_int32(rintf::rintf, f32::round_ties_even, a)
}

/// Values on and next to the rounding decisions of the round-to-integer
/// builtins: an integer or half-integer of a random binade from `0.25` to
/// `2^53` (ties, carries into the next binade), moved by up to two ulps,
/// either sign.
fn round_edges(rng: &mut Rng) -> (f64, f64) {
    let e = 1021 + rng.below(55); // 2^-2 ..= 2^53
    let k = 1075u64.saturating_sub(e).min(52); // fraction bits below the units bit
    let units = if k == 0 { 52 } else { 52 - k };
    let top = if rng.below(4) == 0 {
        (1u64 << units) - 1
    } else {
        rng.next_u64() & ((1u64 << units) - 1)
    };
    let half = if k == 0 {
        0
    } else {
        [0, 1u64 << (k - 1)][rng.below(2) as usize]
    };
    let frac = (top << k | half) & MANT;
    let bits = (e << 52 | frac) as i64 + rng.below(5) as i64 - 2;
    let x = f64::from_bits(bits as u64);
    (if rng.bool() { -x } else { x }, 0.0)
}

const ROUND_FAMILIES: &[(&str, Gen)] = &[
    ("class", unary_class),
    ("raw", unary_raw),
    ("exp", unary_exp),
    ("round_edges", round_edges),
];

/// `round_edges` for f32: `round_intf::draw_operand` (the harness's fuzz
/// operand: integers and half-integers of the binades around 1 and `2^23`,
/// nudged by an ulp), in the low half.
fn round_edges32(rng: &mut Rng) -> (f64, f64) {
    (
        f32_bits(program_test::builtins::round_intf::draw_operand(rng)),
        0.0,
    )
}

const ROUND32_FAMILIES: &[(&str, Gen)] = &[
    ("class", unary_class32),
    ("raw", unary_raw),
    ("exp", unary_exp32),
    ("round_edges", round_edges32),
];

/// A `__powidf2` exponent as the low half of an f64's bits: small, any `i32`,
/// or all ones below a random bit (the most products), either sign.
fn powi_exp(rng: &mut Rng) -> f64 {
    let n = match rng.below(3) {
        0 => rng.below(64) as u32,
        1 => rng.next_u64() as u32,
        _ => u32::MAX >> (1 + rng.below(31)),
    };
    let n = if rng.bool() { n.wrapping_neg() } else { n };
    f64::from_bits(rng.next_u64() << 32 | n as u64)
}
fn powi_class(rng: &mut Rng) -> (f64, f64) {
    (draw(rng), powi_exp(rng))
}
fn powi_raw(rng: &mut Rng) -> (f64, f64) {
    (f64::from_bits(rng.next_u64()), powi_exp(rng))
}
/// A base near 1, where long chains stay finite.
fn powi_near_one(rng: &mut Rng) -> (f64, f64) {
    let d = rng.next_u64() >> (12 + rng.below(52));
    let one = 1f64.to_bits();
    let a = f64::from_bits(if rng.bool() { one + d } else { one - d });
    (if rng.bool() { a } else { -a }, powi_exp(rng))
}

// ----------------------------------------------------------------- model

type Gen = fn(&mut Rng) -> (f64, f64);
type Check = fn(f64, f64) -> Option<String>;

struct Builtin {
    name: &'static str,
    check: Check,
    /// Coverage flags of an input (see `COVER`).
    cover: fn(f64, f64) -> u8,
    families: &'static [(&'static str, Gen)],
    /// The sweep: every biased exponent pair (binary) or every
    /// sign/exponent (unary), or none.
    sweep: Sweep,
}

#[derive(Clone, Copy, PartialEq)]
enum Sweep {
    Pairs,
    Unary,
    U64,
    /// Every f32 exponent pair, sampled significands.
    Pairs32,
    /// Every f32 bit pattern.
    All32,
    /// Every 128-bit length, near the f64 and f32 rounding points.
    U128,
    /// Every biased exponent of a `__powisf2` base, sampled significands and
    /// exponents.
    PowiBase32,
    /// Every biased exponent of a `__powidf2` base, sampled significands and
    /// exponents.
    PowiBase,
}

const ADD_FAMILIES: &[(&str, Gen)] = &[
    ("class", class_pair),
    ("raw", raw_pair),
    ("exp_pair", exp_pair),
    ("add_mid", add_mid),
    ("neighbours", neighbours),
    ("tiny_pair", tiny_pair),
];

const ADD32_FAMILIES: &[(&str, Gen)] = &[
    ("class", class_pair32),
    ("raw", raw_pair32),
    ("exp_pair", exp_pair32),
    ("add_mid", add_mid32),
    ("neighbours", neighbours32),
];

const BUILTINS: &[Builtin] = &[
    Builtin {
        name: "adddf3",
        check: check_add,
        cover: cover_add,
        families: ADD_FAMILIES,
        sweep: Sweep::Pairs,
    },
    Builtin {
        name: "subdf3",
        check: check_sub,
        cover: cover_sub,
        families: ADD_FAMILIES,
        sweep: Sweep::Pairs,
    },
    Builtin {
        name: "muldf3",
        check: check_mul,
        cover: cover_mul,
        families: &[
            ("class", class_pair),
            ("raw", raw_pair),
            ("exp_pair", exp_pair),
            ("near_mul", near_mul),
            ("mul_mid_wide", mul_mid_wide),
            ("mul_mid", mul_mid),
            ("mul_carry", mul_carry),
            ("mul_deep_sticky", mul_deep_sticky),
        ],
        sweep: Sweep::Pairs,
    },
    Builtin {
        name: "divdf3",
        check: check_div,
        cover: cover_div,
        families: &[
            ("class", class_pair),
            ("raw", raw_pair),
            ("exp_pair", exp_pair),
            ("near_div", near_div),
            ("near_div_subnormal", near_div_subnormal),
            ("div_mid_wide", div_mid_wide),
            ("div_near_max", div_near_max),
            ("div_sub_sticky", div_sub_sticky),
        ],
        sweep: Sweep::Pairs,
    },
    Builtin {
        name: "negdf2",
        check: check_neg,
        cover: cover_none,
        families: &[
            ("class", unary_class),
            ("raw", unary_raw),
            ("exp", unary_exp),
        ],
        sweep: Sweep::Unary,
    },
    Builtin {
        name: "floatundidf",
        check: check_float,
        cover: cover_float,
        families: &[
            ("raw", unary_raw),
            ("draw_u64", u64_draw),
            ("u64_short", u64_short),
            ("u64_mid", u64_mid),
        ],
        sweep: Sweep::U64,
    },
    Builtin {
        name: "floatdidf",
        check: check_floatdi,
        cover: cover_floatdi,
        families: &[
            ("raw", raw_signed),
            ("draw_u64", u64_draw_signed),
            ("u64_short", u64_short_signed),
            ("u64_mid", u64_mid_signed),
        ],
        sweep: Sweep::U64,
    },
    Builtin {
        name: "floatsidf",
        check: check_floatsi,
        cover: cover_none,
        families: &[
            ("raw", raw_signed),
            ("draw_u64", u64_draw_signed),
            ("u64_short", u64_short_signed),
        ],
        sweep: Sweep::U64,
    },
    Builtin {
        name: "floatunsidf",
        check: check_floatunsi,
        cover: cover_none,
        families: &[
            ("raw", unary_raw),
            ("draw_u64", u64_draw),
            ("u64_short", u64_short),
        ],
        sweep: Sweep::U64,
    },
    Builtin {
        name: "fixdfdi",
        check: check_fixdi,
        cover: cover_none,
        families: &[
            ("class", unary_class),
            ("raw", unary_raw),
            ("exp", unary_exp),
            ("fix_edges", fix_edges),
        ],
        sweep: Sweep::Unary,
    },
    Builtin {
        name: "fixdfti",
        check: check_fixsti,
        cover: cover_none,
        families: &[
            ("class", unary_class),
            ("raw", unary_raw),
            ("exp", unary_exp),
            ("fix128_edges", fix128_edges),
        ],
        sweep: Sweep::Unary,
    },
    Builtin {
        name: "fixunsdfti",
        check: check_fixti,
        cover: cover_none,
        families: &[
            ("class", unary_class),
            ("raw", unary_raw),
            ("exp", unary_exp),
            ("fix128_edges", fix128_edges),
        ],
        sweep: Sweep::Unary,
    },
    Builtin {
        name: "fixunsdfdi",
        check: check_fix,
        cover: cover_none,
        families: &[
            ("class", unary_class),
            ("raw", unary_raw),
            ("exp", unary_exp),
            ("fix_edges", fix_edges),
        ],
        sweep: Sweep::Unary,
    },
    Builtin {
        name: "gedf2",
        check: check_ge,
        cover: cover_none,
        families: &[
            ("class", class_pair),
            ("raw", raw_pair),
            ("exp_pair", exp_pair),
            ("neighbours", neighbours),
        ],
        sweep: Sweep::Pairs,
    },
    Builtin {
        name: "gtdf2",
        check: check_gt,
        cover: cover_none,
        families: &[
            ("class", class_pair),
            ("raw", raw_pair),
            ("exp_pair", exp_pair),
            ("neighbours", neighbours),
        ],
        sweep: Sweep::Pairs,
    },
    Builtin {
        name: "ledf2",
        check: check_le,
        cover: cover_none,
        families: &[
            ("class", class_pair),
            ("raw", raw_pair),
            ("exp_pair", exp_pair),
            ("neighbours", neighbours),
        ],
        sweep: Sweep::Pairs,
    },
    Builtin {
        name: "ltdf2",
        check: check_lt,
        cover: cover_none,
        families: &[
            ("class", class_pair),
            ("raw", raw_pair),
            ("exp_pair", exp_pair),
            ("neighbours", neighbours),
        ],
        sweep: Sweep::Pairs,
    },
    Builtin {
        name: "eqdf2",
        check: check_eq,
        cover: cover_none,
        families: &[
            ("class", class_pair),
            ("raw", raw_pair),
            ("exp_pair", exp_pair),
            ("neighbours", neighbours),
        ],
        sweep: Sweep::Pairs,
    },
    Builtin {
        name: "nedf2",
        check: check_ne,
        cover: cover_none,
        families: &[
            ("class", class_pair),
            ("raw", raw_pair),
            ("exp_pair", exp_pair),
            ("neighbours", neighbours),
        ],
        sweep: Sweep::Pairs,
    },
    Builtin {
        name: "unorddf2",
        check: check_unord,
        cover: cover_none,
        families: &[
            ("class", class_pair),
            ("raw", raw_pair),
            ("exp_pair", exp_pair),
            ("neighbours", neighbours),
        ],
        sweep: Sweep::Pairs,
    },
    Builtin {
        name: "floor",
        check: check_floor,
        cover: cover_none,
        families: ROUND_FAMILIES,
        sweep: Sweep::Unary,
    },
    Builtin {
        name: "ceil",
        check: check_ceil,
        cover: cover_none,
        families: ROUND_FAMILIES,
        sweep: Sweep::Unary,
    },
    Builtin {
        name: "trunc",
        check: check_trunc,
        cover: cover_none,
        families: ROUND_FAMILIES,
        sweep: Sweep::Unary,
    },
    Builtin {
        name: "round",
        check: check_round,
        cover: cover_none,
        families: ROUND_FAMILIES,
        sweep: Sweep::Unary,
    },
    Builtin {
        name: "rint",
        check: check_rint,
        cover: cover_none,
        families: ROUND_FAMILIES,
        sweep: Sweep::Unary,
    },
    Builtin {
        name: "floorf",
        check: check_floorf,
        cover: cover_none,
        families: ROUND32_FAMILIES,
        sweep: Sweep::All32,
    },
    Builtin {
        name: "ceilf",
        check: check_ceilf,
        cover: cover_none,
        families: ROUND32_FAMILIES,
        sweep: Sweep::All32,
    },
    Builtin {
        name: "truncf",
        check: check_truncf,
        cover: cover_none,
        families: ROUND32_FAMILIES,
        sweep: Sweep::All32,
    },
    Builtin {
        name: "roundf",
        check: check_roundf,
        cover: cover_none,
        families: ROUND32_FAMILIES,
        sweep: Sweep::All32,
    },
    Builtin {
        name: "rintf",
        check: check_rintf,
        cover: cover_none,
        families: ROUND32_FAMILIES,
        sweep: Sweep::All32,
    },
    Builtin {
        name: "fminimum_num",
        check: check_fmin_num,
        cover: cover_none,
        families: &[
            ("class", class_pair),
            ("raw", raw_pair),
            ("exp_pair", exp_pair),
            ("neighbours", neighbours),
        ],
        sweep: Sweep::Pairs,
    },
    Builtin {
        name: "fmaximum_num",
        check: check_fmax_num,
        cover: cover_none,
        families: &[
            ("class", class_pair),
            ("raw", raw_pair),
            ("exp_pair", exp_pair),
            ("neighbours", neighbours),
        ],
        sweep: Sweep::Pairs,
    },
    Builtin {
        name: "fminimum",
        check: check_fmin,
        cover: cover_none,
        families: &[
            ("class", class_pair),
            ("raw", raw_pair),
            ("exp_pair", exp_pair),
            ("neighbours", neighbours),
        ],
        sweep: Sweep::Pairs,
    },
    Builtin {
        name: "fmaximum",
        check: check_fmax,
        cover: cover_none,
        families: &[
            ("class", class_pair),
            ("raw", raw_pair),
            ("exp_pair", exp_pair),
            ("neighbours", neighbours),
        ],
        sweep: Sweep::Pairs,
    },
    Builtin {
        name: "fdim",
        check: check_fdim,
        cover: cover_sub,
        families: ADD_FAMILIES,
        sweep: Sweep::Pairs,
    },
    Builtin {
        name: "fmod",
        check: check_fmod,
        cover: cover_none,
        families: &[
            ("class", class_pair),
            ("raw", raw_pair),
            ("exp_pair", exp_pair),
            ("neighbours", neighbours),
        ],
        sweep: Sweep::Pairs,
    },
    Builtin {
        name: "fmodf",
        check: check_fmodf,
        cover: cover_none,
        families: &[
            ("class", class_pair32),
            ("raw", raw_pair32),
            ("exp_pair", exp_pair32),
            ("neighbours", neighbours32),
        ],
        sweep: Sweep::Pairs32,
    },
    Builtin {
        name: "powidf2",
        check: check_powi,
        cover: cover_none,
        families: &[
            ("class", powi_class),
            ("raw", powi_raw),
            ("near_one", powi_near_one),
        ],
        sweep: Sweep::PowiBase,
    },
    Builtin {
        name: "gesf2",
        check: check_ge32,
        cover: cover_none,
        families: &[
            ("class", class_pair32),
            ("raw", raw_pair32),
            ("exp_pair", exp_pair32),
            ("neighbours", neighbours32),
        ],
        sweep: Sweep::Pairs32,
    },
    Builtin {
        name: "gtsf2",
        check: check_gt32,
        cover: cover_none,
        families: &[
            ("class", class_pair32),
            ("raw", raw_pair32),
            ("exp_pair", exp_pair32),
            ("neighbours", neighbours32),
        ],
        sweep: Sweep::Pairs32,
    },
    Builtin {
        name: "lesf2",
        check: check_le32,
        cover: cover_none,
        families: &[
            ("class", class_pair32),
            ("raw", raw_pair32),
            ("exp_pair", exp_pair32),
            ("neighbours", neighbours32),
        ],
        sweep: Sweep::Pairs32,
    },
    Builtin {
        name: "ltsf2",
        check: check_lt32,
        cover: cover_none,
        families: &[
            ("class", class_pair32),
            ("raw", raw_pair32),
            ("exp_pair", exp_pair32),
            ("neighbours", neighbours32),
        ],
        sweep: Sweep::Pairs32,
    },
    Builtin {
        name: "eqsf2",
        check: check_eq32,
        cover: cover_none,
        families: &[
            ("class", class_pair32),
            ("raw", raw_pair32),
            ("exp_pair", exp_pair32),
            ("neighbours", neighbours32),
        ],
        sweep: Sweep::Pairs32,
    },
    Builtin {
        name: "nesf2",
        check: check_ne32,
        cover: cover_none,
        families: &[
            ("class", class_pair32),
            ("raw", raw_pair32),
            ("exp_pair", exp_pair32),
            ("neighbours", neighbours32),
        ],
        sweep: Sweep::Pairs32,
    },
    Builtin {
        name: "unordsf2",
        check: check_unord32,
        cover: cover_none,
        families: &[
            ("class", class_pair32),
            ("raw", raw_pair32),
            ("exp_pair", exp_pair32),
            ("neighbours", neighbours32),
        ],
        sweep: Sweep::Pairs32,
    },
    Builtin {
        name: "sqrt",
        check: check_sqrt,
        cover: cover_none,
        families: &[
            ("class", unary_class),
            ("raw", unary_raw),
            ("exp", unary_exp),
            ("sqrt_mid", sqrt_mid),
        ],
        sweep: Sweep::Unary,
    },
    Builtin {
        name: "sqrtf",
        check: check_sqrtf,
        cover: cover_none,
        families: &[
            ("class", unary_class32),
            ("raw", unary_raw),
            ("exp", unary_exp32),
        ],
        sweep: Sweep::All32,
    },
    Builtin {
        name: "fmaf",
        check: check_fmaf,
        cover: cover_none,
        families: &[
            ("class", fma_class),
            ("cancel", fma_cancel),
            ("mid", fma_mid),
            ("exp", fma_exp),
        ],
        sweep: Sweep::Pairs32,
    },
    Builtin {
        name: "fma",
        check: check_fma,
        cover: cover_none,
        families: &[
            ("class", fma64_class),
            ("cancel", fma64_cancel),
            ("mid", fma64_mid),
            ("exp", fma64_exp),
        ],
        sweep: Sweep::Pairs,
    },
    Builtin {
        name: "extendsfdf2",
        check: check_extend,
        cover: cover_none,
        families: &[
            ("class", unary_class32),
            ("raw", unary_raw),
            ("exp", unary_exp32),
        ],
        sweep: Sweep::All32,
    },
    Builtin {
        name: "cbrt",
        check: check_cbrt,
        cover: cover_none,
        families: &[
            ("class", unary_class),
            ("raw", unary_raw),
            ("exp", unary_exp),
            ("cbrt_mid", cbrt_mid),
        ],
        sweep: Sweep::Unary,
    },
    Builtin {
        name: "divsf3",
        check: check_divsf3,
        cover: cover_none,
        families: &[
            ("class", class_pair32),
            ("raw", raw_pair32),
            ("exp_pair", exp_pair32),
            ("neighbours", neighbours32),
            ("near_div", near_div32),
            ("near_div_subnormal", near_div_subnormal32),
        ],
        sweep: Sweep::Pairs32,
    },
    Builtin {
        name: "truncdfsf2",
        check: check_truncdfsf2,
        cover: cover_none,
        families: &[
            ("class", unary_class),
            ("raw", unary_raw),
            ("exp", unary_exp),
            ("trunc_mid", trunc_mid),
            ("trunc_sub_mid", trunc_sub_mid),
        ],
        sweep: Sweep::Unary,
    },
    Builtin {
        name: "fixsfdi",
        check: check_fixs32,
        cover: cover_none,
        families: &[
            ("class", unary_class32),
            ("raw", unary_raw),
            ("exp", unary_exp32),
        ],
        sweep: Sweep::All32,
    },
    Builtin {
        name: "fixsfti",
        check: check_fixs32ti,
        cover: cover_none,
        families: &[
            ("class", unary_class32),
            ("raw", unary_raw),
            ("exp", unary_exp32),
        ],
        sweep: Sweep::All32,
    },
    Builtin {
        name: "fixunssfti",
        check: check_fixu32ti,
        cover: cover_none,
        families: &[
            ("class", unary_class32),
            ("raw", unary_raw),
            ("exp", unary_exp32),
        ],
        sweep: Sweep::All32,
    },
    Builtin {
        name: "fixunssfdi",
        check: check_fixu32,
        cover: cover_none,
        families: &[
            ("class", unary_class32),
            ("raw", unary_raw),
            ("exp", unary_exp32),
        ],
        sweep: Sweep::All32,
    },
    Builtin {
        name: "floatdisf",
        check: check_floats64_32,
        cover: cover_none,
        families: &[
            ("raw", unary_raw),
            ("draw_u64", u64_draw),
            ("short", u64_short),
            ("mid", int_mid32),
        ],
        sweep: Sweep::U64,
    },
    Builtin {
        name: "floatsisf",
        check: check_floats32,
        cover: cover_none,
        families: &[
            ("raw", unary_raw),
            ("short", u64_short),
            ("mid", int_mid32_low),
        ],
        sweep: Sweep::All32,
    },
    Builtin {
        name: "floatundisf",
        check: check_floatu64_32,
        cover: cover_none,
        families: &[
            ("raw", unary_raw),
            ("draw_u64", u64_draw),
            ("short", u64_short),
            ("mid", int_mid32),
        ],
        sweep: Sweep::U64,
    },
    Builtin {
        name: "floatunsisf",
        check: check_floatu32,
        cover: cover_none,
        families: &[
            ("raw", unary_raw),
            ("short", u64_short),
            ("mid", int_mid32_low),
        ],
        sweep: Sweep::All32,
    },
    Builtin {
        name: "floatuntidf",
        check: check_floatunti,
        cover: cover_none,
        families: U128_FAMILIES,
        sweep: Sweep::U128,
    },
    Builtin {
        name: "floattidf",
        check: check_floatti,
        cover: cover_none,
        families: U128_FAMILIES,
        sweep: Sweep::U128,
    },
    Builtin {
        name: "floatuntisf",
        check: check_floatunti32,
        cover: cover_none,
        families: U128_FAMILIES,
        sweep: Sweep::U128,
    },
    Builtin {
        name: "floattisf",
        check: check_floatti32,
        cover: cover_none,
        families: U128_FAMILIES,
        sweep: Sweep::U128,
    },
    Builtin {
        name: "fminimum_numf",
        check: check_fmin_num32,
        cover: cover_none,
        families: &[
            ("class", class_pair32),
            ("raw", raw_pair32),
            ("exp_pair", exp_pair32),
            ("neighbours", neighbours32),
        ],
        sweep: Sweep::Pairs32,
    },
    Builtin {
        name: "fmaximum_numf",
        check: check_fmax_num32,
        cover: cover_none,
        families: &[
            ("class", class_pair32),
            ("raw", raw_pair32),
            ("exp_pair", exp_pair32),
            ("neighbours", neighbours32),
        ],
        sweep: Sweep::Pairs32,
    },
    Builtin {
        name: "fminimumf",
        check: check_fmin32,
        cover: cover_none,
        families: &[
            ("class", class_pair32),
            ("raw", raw_pair32),
            ("exp_pair", exp_pair32),
            ("neighbours", neighbours32),
        ],
        sweep: Sweep::Pairs32,
    },
    Builtin {
        name: "fmaximumf",
        check: check_fmax32,
        cover: cover_none,
        families: &[
            ("class", class_pair32),
            ("raw", raw_pair32),
            ("exp_pair", exp_pair32),
            ("neighbours", neighbours32),
        ],
        sweep: Sweep::Pairs32,
    },
    Builtin {
        name: "mulsf3",
        check: check_mul32,
        cover: cover_none,
        families: &[
            ("class", class_pair32),
            ("raw", raw_pair32),
            ("exp_pair", exp_pair32),
            ("mul_mid", mul_mid32),
        ],
        sweep: Sweep::Pairs32,
    },
    Builtin {
        name: "powisf2",
        check: check_powi32,
        cover: cover_none,
        families: &[
            ("class", powi32_class),
            ("raw", powi32_raw),
            ("near_one", powi32_near_one),
        ],
        sweep: Sweep::PowiBase32,
    },
    Builtin {
        name: "addsf3",
        check: check_add32,
        cover: cover_none,
        families: ADD32_FAMILIES,
        sweep: Sweep::Pairs32,
    },
    Builtin {
        name: "subsf3",
        check: check_sub32,
        cover: cover_none,
        families: ADD32_FAMILIES,
        sweep: Sweep::Pairs32,
    },
    Builtin {
        name: "fdimf",
        check: check_fdimf,
        cover: cover_none,
        families: ADD32_FAMILIES,
        sweep: Sweep::Pairs32,
    },
    Builtin {
        name: "cbrtf",
        check: check_cbrtf,
        cover: cover_none,
        families: &[
            ("class", unary_class32),
            ("raw", unary_raw),
            ("exp", unary_exp32),
            ("cbrt_mid", cbrt_mid32),
        ],
        sweep: Sweep::All32,
    },
];

/// Per family: inputs checked and mismatches; per mismatch class: count and
/// the first input.
#[derive(Default)]
struct Tally {
    families: BTreeMap<&'static str, (u64, u64, [u64; 5])>,
    classes: BTreeMap<String, (u64, u64, u64)>,
}

impl Tally {
    fn record(&mut self, family: &'static str, a: f64, b: f64, r: Option<String>, cover: u8) {
        let e = self.families.entry(family).or_default();
        e.0 += 1;
        for (i, c) in e.2.iter_mut().enumerate() {
            *c += u64::from(cover >> i & 1);
        }
        if let Some(class) = r {
            e.1 += 1;
            let c = self.classes.entry(format!("{family}: {class}")).or_insert((
                0,
                a.to_bits(),
                b.to_bits(),
            ));
            c.0 += 1;
        }
    }

    fn merge(&mut self, other: Tally) {
        for (k, (n, m, c)) in other.families {
            let e = self.families.entry(k).or_default();
            e.0 += n;
            e.1 += m;
            for (x, y) in e.2.iter_mut().zip(c) {
                *x += y;
            }
        }
        for (k, (n, a, b)) in other.classes {
            self.classes.entry(k).or_insert((0, a, b)).0 += n;
        }
    }

    fn mismatches(&self) -> u64 {
        self.families.values().map(|v| v.1).sum()
    }
}

/// The sampled sweep over every exponent (pair), rows `lo..hi` of it (one
/// row per first exponent).
fn sweep(b: &Builtin, rng: &mut Rng, lo: u64, hi: u64, t: &mut Tally) {
    match b.sweep {
        Sweep::Pairs => {
            for ea in lo..hi {
                for eb in 0..0x800 {
                    for _ in 0..8 {
                        let (x, y) = (with_exp(rng, ea), with_exp(rng, eb));
                        t.record(
                            "exp_pairs (all, sampled)",
                            x,
                            y,
                            (b.check)(x, y),
                            (b.cover)(x, y),
                        );
                    }
                }
            }
        }
        Sweep::Unary => {
            // every sign and exponent, 2048 significands each
            for e in lo..hi {
                for s in [0, SIGN] {
                    for i in 0..2048u64 {
                        let m = if i < 8 {
                            edge_mant(rng)
                        } else {
                            rng.next_u64() & MANT
                        };
                        let x = f64::from_bits(s | e << 52 | m);
                        t.record(
                            "exp (all, sampled)",
                            x,
                            0.0,
                            (b.check)(x, 0.0),
                            (b.cover)(x, 0.0),
                        );
                    }
                }
            }
        }
        Sweep::Pairs32 => {
            for ea in lo..hi {
                for eb in 0..0x100 {
                    for _ in 0..64 {
                        let (x, y) = (with_exp32(rng, ea), with_exp32(rng, eb));
                        t.record(
                            "exp_pairs32 (all, sampled)",
                            x,
                            y,
                            (b.check)(x, y),
                            (b.cover)(x, y),
                        );
                    }
                }
            }
        }
        Sweep::PowiBase32 => {
            for e in lo..hi {
                for _ in 0..4096 {
                    let (x, y) = (with_exp32(rng, e), powi32_exp(rng));
                    t.record(
                        "base_exps32 (all, sampled)",
                        x,
                        y,
                        (b.check)(x, y),
                        (b.cover)(x, y),
                    );
                }
            }
        }
        Sweep::PowiBase => {
            for e in lo..hi {
                for _ in 0..256 {
                    let (x, y) = (with_exp(rng, e), powi_exp(rng));
                    t.record(
                        "base_exps (all, sampled)",
                        x,
                        y,
                        (b.check)(x, y),
                        (b.cover)(x, y),
                    );
                }
            }
        }
        Sweep::All32 => {
            // rows of 2^16 patterns
            for row in lo..hi {
                for i in 0..1u64 << 16 {
                    let x = f64::from_bits(row << 16 | i);
                    t.record("all32", x, 0.0, (b.check)(x, 0.0), (b.cover)(x, 0.0));
                }
            }
        }
        Sweep::U64 => {
            // every bit length, every dropped-bits pattern near the midpoint
            for n in lo.max(1)..hi.min(65) {
                for _ in 0..4096 {
                    let n = n as u32;
                    let v = if n <= 53 {
                        sig(rng, n, false)
                    } else {
                        let d = n - 53;
                        let kept = if rng.bool() {
                            (1u64 << 53) - 1
                        } else {
                            sig(rng, 53, false)
                        };
                        let half = 1u64 << (d - 1);
                        let low =
                            [half, half + 1, half - 1, 0, (1u64 << d) - 1][rng.below(5) as usize];
                        kept << d | low
                    };
                    let x = f64::from_bits(v);
                    t.record(
                        "bit_lengths (all, sampled)",
                        x,
                        0.0,
                        (b.check)(x, 0.0),
                        (b.cover)(x, 0.0),
                    );
                }
            }
        }
        Sweep::U128 => {
            // every bit length, near both formats' midpoints, either sign
            for n in lo.max(1)..hi.min(129) {
                for i in 0..4096 {
                    let v = u128_len(rng, n as u32, if i % 2 == 0 { 53 } else { 24 });
                    let (x, y) = u128_pair(if rng.bool() { v } else { v.wrapping_neg() });
                    t.record(
                        "bit_lengths (all, sampled)",
                        x,
                        y,
                        (b.check)(x, y),
                        (b.cover)(x, y),
                    );
                }
            }
        }
    }
}

fn env_u64(name: &str) -> Option<u64> {
    let v = std::env::var(name).ok()?;
    let v = v.trim().replace('_', "");
    Some(match v.strip_prefix("0x") {
        Some(h) => u64::from_str_radix(h, 16).expect(name),
        None => v.parse().expect(name),
    })
}

fn name_hash(s: &str) -> u64 {
    s.bytes().fold(0xcbf2_9ce4_8422_2325u64, |h, c| {
        (h ^ c as u64).wrapping_mul(0x100_0000_01b3)
    })
}

/// Runs `draws` draws per builtin (spread evenly over its families) and, with
/// `exhaustive`, the sampled sweep over every exponent (pair); prints a table
/// and fails on any mismatch.
fn run(draws: u64, exhaustive: bool) {
    let seed = model_seed();
    let only: Option<Vec<String>> = std::env::var("FLOAT_MODEL_ONLY").ok().map(|v| {
        v.split(',')
            .map(|s| s.trim().to_string())
            .filter(|n| !n.is_empty())
            .collect()
    });
    let builtins: Vec<&Builtin> = BUILTINS
        .iter()
        .filter(|b| only.as_ref().is_none_or(|o| o.iter().any(|n| n == b.name)))
        .collect();
    if let Some(o) = &only {
        assert!(!o.is_empty(), "FLOAT_MODEL_ONLY lists no builtin");
        for n in o {
            assert!(
                builtins.iter().any(|b| b.name == n),
                "unknown builtin {n:?}"
            );
        }
    }

    // Jobs: (builtin, chunk) with CHUNK draws each, plus sweep rows.
    const CHUNK: u64 = 1 << 20;
    enum Job {
        Draws(usize, u64, u64), // builtin, chunk index, draws
        Sweep(usize, u64, u64), // builtin, rows lo..hi
    }
    let mut jobs = vec![];
    for (i, b) in builtins.iter().enumerate() {
        let mut left = draws;
        let mut c = 0;
        while left > 0 {
            let n = left.min(CHUNK);
            jobs.push(Job::Draws(i, c, n));
            left -= n;
            c += 1;
        }
        if exhaustive {
            let (rows, step) = match b.sweep {
                Sweep::U64 => (65, 65),
                Sweep::U128 => (129, 129),
                Sweep::Pairs32 | Sweep::PowiBase32 => (0x100, 4),
                Sweep::All32 => (1 << 16, 256),
                Sweep::Pairs | Sweep::Unary | Sweep::PowiBase => (0x800, 32),
            };
            let mut lo = 0;
            while lo < rows {
                jobs.push(Job::Sweep(i, lo, (lo + step).min(rows)));
                lo += step;
            }
        }
    }
    let next = AtomicUsize::new(0);
    let tallies: Vec<Mutex<Tally>> = builtins.iter().map(|_| Mutex::default()).collect();
    let threads = std::thread::available_parallelism().map_or(4, |n| n.get());
    std::thread::scope(|s| {
        for _ in 0..threads {
            s.spawn(|| loop {
                let j = next.fetch_add(1, Ordering::Relaxed);
                let Some(job) = jobs.get(j) else { break };
                let mut t = Tally::default();
                match *job {
                    Job::Draws(i, c, n) => {
                        let b = builtins[i];
                        let mut rng = Rng::new(
                            seed ^ name_hash(b.name) ^ c.wrapping_mul(0x9E37_79B9_7F4A_7C15),
                        );
                        let fams = b.families;
                        for k in 0..n {
                            let (fname, g) = fams[(k % fams.len() as u64) as usize];
                            let (x, y) = g(&mut rng);
                            t.record(fname, x, y, (b.check)(x, y), (b.cover)(x, y));
                        }
                        tallies[i].lock().unwrap().merge(t);
                    }
                    Job::Sweep(i, lo, hi) => {
                        let b = builtins[i];
                        let mut rng = Rng::new(seed ^ name_hash(b.name) ^ !lo);
                        sweep(b, &mut rng, lo, hi, &mut t);
                        tallies[i].lock().unwrap().merge(t);
                    }
                }
            });
        }
    });

    let mut failed = vec![];
    for (b, t) in builtins.iter().zip(tallies) {
        let t = t.into_inner().unwrap();
        let total: u64 = t.families.values().map(|v| v.0).sum();
        println!("{}: {total} inputs, {} mismatches", b.name, t.mismatches());
        println!(
            "  {:<26} {:>12} {:>10} {}",
            "family",
            "inputs",
            "mismatch",
            COVER.map(|c| format!("{c:>10}")).join("")
        );
        for (f, (n, m, c)) in &t.families {
            println!(
                "  {f:<26} {n:>12} {m:>10} {}",
                c.map(|c| format!("{c:>10}")).join("")
            );
        }
        for (c, (n, a, bb)) in &t.classes {
            println!("  MISMATCH {c}: {n}x, first a={a:#018x} b={bb:#018x}");
        }
        if t.mismatches() > 0 {
            failed.push(b.name);
        }
    }
    assert!(failed.is_empty(), "mismatches in {failed:?}");
}

/// The default slice: `2^20` draws per builtin, no sweep. A fixed size:
/// `FLOAT_MODEL_DRAWS` only affects `float_model_full`.
#[test]
fn float_model_slice() {
    run(1 << 20, false);
}

/// The full sweep: `FLOAT_MODEL_DRAWS` (default `10^8`) draws per builtin
/// and the sampled exponent sweeps (`make float-model`).
#[test]
#[ignore]
fn float_model_full() {
    run(env_u64("FLOAT_MODEL_DRAWS").unwrap_or(100_000_000), true);
}

/// The deep-sticky pool does not depend on the number of threads.
#[test]
fn deep_sticky_pool_is_thread_count_independent() {
    let seed = model_seed();
    let one = build_deep_sticky_pool(seed, 1);
    assert_eq!(one.len(), POOL_SHARDS * POOL_PER_SHARD);
    for threads in [3, 7, POOL_SHARDS, 64] {
        assert_eq!(
            one,
            build_deep_sticky_pool(seed, threads),
            "{threads} threads"
        );
    }
    assert_ne!(one, build_deep_sticky_pool(seed ^ 1, 4), "seed is ignored");
}

/// The generators produce what they promise (checked on the host's own
/// results, independently of the builtins).
#[test]
fn generators_hit_their_targets() {
    let mut rng = Rng::new(7);
    let (mut min_pos, mut inf, mut sub_ties) = (0, 0, 0);
    for _ in 0..20_000 {
        let (a, b) = mul_carry(&mut rng);
        let p = (a * b).abs();
        if p == f64::MIN_POSITIVE {
            min_pos += 1;
        }
        if p.is_infinite() {
            inf += 1;
        }
        let (a, b) = mul_mid(&mut rng);
        if (a * b).abs() < f64::MIN_POSITIVE {
            sub_ties += 1;
        }
    }
    println!("mul_carry: {min_pos} to MIN_POSITIVE, {inf} to inf; mul_mid subnormal {sub_ties}");
    assert!(min_pos > 50 && inf > 50 && sub_ties > 1000);

    let (mut add_inf, mut ties) = (0, 0);
    for _ in 0..20_000 {
        let (a, b) = add_mid(&mut rng);
        if (a + b).is_infinite() {
            add_inf += 1;
        }
        let (x, _) = u64_mid(&mut rng);
        if x.to_bits() as f64 == 18446744073709551616.0 {
            ties += 1;
        }
    }
    println!("add_mid: {add_inf} to inf; u64_mid: {ties} to 2^64");
    assert!(add_inf > 50 && ties > 10);

    // mul_deep_sticky: the product drops D in 65..=105 bits to a subnormal
    // (or MIN_POSITIVE) result, the dropped bits are 2^(D-1) + T with
    // 0 < T < 2^(D-64), and the host rounds up.
    let mut ds = [0u32; 121];
    for _ in 0..20_000 {
        let (a, b) = mul_deep_sticky(&mut rng);
        let ((ma, ea), (mb, eb)) = (parts(a), parts(b));
        let (p, d) = (ma * mb, -1074 - (ea + eb));
        // `parts` normalizes short significands, which scales p and D
        // together (D up to 105 for the generator's own A and B).
        assert!((65..=120).contains(&d), "{a:e} * {b:e}: D = {d}");
        let low = p & ((1u128 << d) - 1);
        let t = low.wrapping_sub(1 << (d - 1));
        assert!(low > 1 << (d - 1) && t < 1 << (d - 64), "{a:e} * {b:e}");
        let r = (a * b).abs();
        assert!(r <= f64::MIN_POSITIVE, "{a:e} * {b:e}");
        assert_eq!(r.to_bits() as u128, (p >> d) + 1, "rounds up");
        ds[d as usize] += 1;
    }
    let distinct = ds.iter().filter(|&&n| n > 0).count();
    println!("mul_deep_sticky: {distinct} distinct D");
    assert!(distinct > 30);

    // div_sub_sticky: the quotient is exact, subnormal or MIN_POSITIVE, and
    // its dropped bits are within (0, half) of half an ulp, not a tie.
    let (mut above, mut below, mut odd_c) = (0, 0, 0);
    for _ in 0..20_000 {
        let (a, b) = div_sub_sticky(&mut rng);
        let ((ma, ea), (mb, eb)) = (parts(a), parts(b));
        let c = mb >> mb.trailing_zeros();
        assert_eq!(ma % c, 0, "{a:e} / {b:e} is exact");
        if c > 1 {
            odd_c += 1;
        }
        // a / b = q · 2^(ea - eb - tz(mb)), q = ma / c
        let (q, e) = (ma / c, ea - eb - mb.trailing_zeros() as i32);
        let s = -1074 - e;
        assert!(s >= 2, "{a:e} / {b:e}");
        let low = q & ((1u128 << s) - 1);
        let half = 1u128 << (s - 1);
        assert_ne!(low, half, "not a tie");
        assert_ne!(low, 0);
        let r = (a / b).abs();
        assert!(r <= f64::MIN_POSITIVE);
        if low > half {
            above += 1;
            assert_eq!(r.to_bits() as u128, (q >> s) + 1, "rounds up");
        } else {
            below += 1;
        }
    }
    println!("div_sub_sticky: {above} above the tie, {below} below, {odd_c} odd divisors");
    assert!(above > 10_000 && below > 1000 && odd_c > 3000);
}
