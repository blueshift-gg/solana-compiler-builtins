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
//! - `__gedf2` / `__gtdf2`: the libgcc predicate contract,
//!   `(ret >= 0) == (a >= b)` and `(ret > 0) == (a > b)`;
//! - `__ledf2`, `__ltdf2`, `__eqdf2`, `__nedf2`: compiler-builtins' exact
//!   value (`-1`, `0`, `1` from `partial_cmp`, `1` if unordered), and the
//!   caller's predicate (`< 0`, `<= 0`, `== 0`, `!= 0`);
//! - `__unorddf2`: exactly `1` if either operand is NaN, else `0`.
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
#[path = "../../src/float/cmp.rs"]
mod cmp;
#[allow(clippy::all, dead_code, unexpected_cfgs)]
#[path = "../../src/float/common.rs"]
mod common;
#[allow(clippy::all, dead_code, unexpected_cfgs)]
#[path = "../../src/float/divdf3.rs"]
mod divdf3;
#[allow(clippy::all, dead_code, unexpected_cfgs)]
#[path = "../../src/float/eqdf2.rs"]
mod eqdf2;
#[allow(clippy::all, dead_code, unexpected_cfgs)]
#[path = "../../src/float/fixunsdfdi.rs"]
mod fixunsdfdi;
#[allow(clippy::all, dead_code, unexpected_cfgs)]
#[path = "../../src/float/floatundidf.rs"]
mod floatundidf;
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
#[path = "../../src/float/muldf3.rs"]
mod muldf3;
#[allow(clippy::all, dead_code, unexpected_cfgs)]
#[path = "../../src/float/nedf2.rs"]
mod nedf2;
#[allow(clippy::all, dead_code, unexpected_cfgs)]
#[path = "../../src/float/negdf2.rs"]
mod negdf2;
#[allow(clippy::all, dead_code, unexpected_cfgs)]
#[path = "../../src/float/subdf3.rs"]
mod subdf3;
#[allow(clippy::all, dead_code, unexpected_cfgs)]
#[path = "../../src/float/unorddf2.rs"]
mod unorddf2;

use std::{
    collections::BTreeMap,
    sync::{
        atomic::{AtomicUsize, Ordering},
        Mutex, OnceLock,
    },
};

use program_test::host::{
    draw_u64,
    f64class::{draw, near_div, near_div_parts, near_div_subnormal, near_mul},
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
/// The `u64` input travels in the bits of `a`.
fn check_float(a: f64, _: f64) -> Option<String> {
    let i = a.to_bits();
    same_f64(floatundidf::__floatundidf(i), i as f64)
        .map(|m| format!("bits {} -> {m}", 64 - i.leading_zeros()))
}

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

fn cover_none(_: f64, _: f64) -> u8 {
    0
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
}

const ADD_FAMILIES: &[(&str, Gen)] = &[
    ("class", class_pair),
    ("raw", raw_pair),
    ("exp_pair", exp_pair),
    ("add_mid", add_mid),
    ("neighbours", neighbours),
    ("tiny_pair", tiny_pair),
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
            let rows = if b.sweep == Sweep::U64 { 65 } else { 0x800 };
            let step = if b.sweep == Sweep::U64 { 65 } else { 32 };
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
