//! `__powidf2`: f64 to an i32 power (`f64::powi`).
//!
//! Payload: `[a: f64][b][expected: f64]`, one slot each; `b` is the argument
//! register, the i32 in its low half and whatever the caller left in the high
//! half (codegen's caller loads it zero-extended, `r2 = *(u32 *)…` in
//! `libcall-probe`; the builtin ignores it). The expected result is
//! [`powi`], compiler-rt's square-and-multiply with the host's correctly
//! rounded `*` and `/`; it matches bit-exactly (including the sign of zero)
//! unless it is a NaN, in which case any NaN matches (`MODE_NAN`). `run`
//! calls the symbol through a black-boxed function pointer over a `u64`
//! exponent register.

#[cfg(target_arch = "bpf")]
use {
    super::{measure, Bits},
    crate::wire::Reader,
};

#[cfg(target_arch = "bpf")]
extern "C" {
    fn __powidf2(a: f64, b: u64) -> f64;
}

#[cfg(target_arch = "bpf")]
#[inline(never)]
pub fn run(mode: u8, r: &mut Reader) -> bool {
    let (Some(a), Some(b), Some(expected)) = (r.f64(), r.u64(), r.f64()) else {
        return false;
    };
    let op: unsafe extern "C" fn(f64, u64) -> f64 = core::hint::black_box(__powidf2);
    measure(
        mode,
        r,
        (a, b),
        move |(a, b)| Bits(unsafe { op(a, b) }.to_bits()),
        Bits(expected.to_bits()),
    )
}

#[cfg(not(target_arch = "bpf"))]
use crate::host::{
    encode,
    f64class::{self, f, mode_for, MIN_SUB, QNAN, SNAN},
    rng::Rng,
    Scenario,
};

/// compiler-rt's `__powidf2` (and upstream `compiler_builtins`'): square and
/// multiply over the bits of `|b|`, then the reciprocal for `b < 0`, every
/// operation the host's correctly rounded binary64 `*` or `/`.
#[cfg(not(target_arch = "bpf"))]
pub fn powi(a: f64, b: i32) -> f64 {
    let mut a = a;
    let mut n = b.unsigned_abs();
    let mut r = 1.0f64;
    loop {
        if n & 1 != 0 {
            r = core::hint::black_box(r) * a;
        }
        n >>= 1;
        if n == 0 {
            break;
        }
        a = core::hint::black_box(a) * a;
    }
    if b < 0 {
        1.0 / core::hint::black_box(r)
    } else {
        r
    }
}

#[cfg(not(target_arch = "bpf"))]
fn data(a: f64, b: u64) -> Vec<u8> {
    let expected = powi(a, b as u32 as i32);
    let payload: Vec<u8> = [a.to_bits(), b, expected.to_bits()]
        .iter()
        .flat_map(|v| v.to_le_bytes())
        .collect();
    encode("powidf2", mode_for(expected), &payload)
}

/// `(scenario name, a, b register, known result bits)`; `None` takes the
/// reference's result as the answer.
#[cfg(not(target_arch = "bpf"))]
pub type Row = (&'static str, f64, u64, Option<u64>);

#[cfg(not(target_arch = "bpf"))]
#[rustfmt::skip]
fn rows() -> Vec<Row> {
    // A sign-extended register, a zero-extended one, and one with `h` above.
    let s = |x: i32| x as i64 as u64;
    let z = |x: i32| x as u32 as u64;
    let hi = |x: i32, h: u32| (h as u64) << 32 | x as u32 as u64;
    let (inf, ninf) = (f64::INFINITY, f64::NEG_INFINITY);
    vec![
        ("zero_exp", 1.5, 0, Some(0x3FF0_0000_0000_0000)),
        ("zero_exp_nan", QNAN, 0, Some(0x3FF0_0000_0000_0000)),
        ("zero_exp_zero", 0.0, 0, Some(0x3FF0_0000_0000_0000)),
        ("one", 1.5, 1, Some(0x3FF8_0000_0000_0000)),
        ("two", 1.5, 2, Some(0x4002_0000_0000_0000)),
        ("three", 1.5, 3, Some(0x400B_0000_0000_0000)),
        ("ten", 2.0, 10, Some(0x4090_0000_0000_0000)),
        ("neg_one", 2.0, s(-1), Some(0x3FE0_0000_0000_0000)),
        ("neg_two", 4.0, s(-2), Some(0x3FB0_0000_0000_0000)),
        ("neg_base_odd", -2.0, 3, Some(0xC020_0000_0000_0000)),
        ("neg_base_even", -2.0, 4, Some(0x4030_0000_0000_0000)),
        ("rounded", 1.1, 7, None),
        ("rounded_neg", 1.1, s(-7), None),
        ("third_recip", 3.0, s(-1), Some(0x3FD5_5555_5555_5555)),
        ("overflow", 10.0, 400, Some(0x7FF0_0000_0000_0000)),
        ("overflow_neg_base", -10.0, 401, Some(0xFFF0_0000_0000_0000)),
        ("underflow", 0.1, 400, Some(0)),
        ("subnormal_result", 0.5, 1074, Some(1)),
        ("recip_overflow", MIN_SUB, s(-1), Some(0x7FF0_0000_0000_0000)),
        ("recip_underflow", 10.0, s(-400), Some(0)),
        ("subnormal_base", MIN_SUB, 1, Some(1)),
        // Costs exactly the spec's bound (one squaring at __muldf3's worst: two
        // subnormal operands; `Powidf2/Worst.lean`).
        ("subnormal_square", MIN_SUB, 2, Some(0)),
        ("zero_neg_exp", 0.0, s(-1), Some(0x7FF0_0000_0000_0000)),
        ("neg_zero_neg_odd", -0.0, s(-3), Some(0xFFF0_0000_0000_0000)),
        ("neg_zero_even", -0.0, 2, Some(0)),
        ("inf", inf, 3, Some(0x7FF0_0000_0000_0000)),
        ("ninf_odd", ninf, 3, Some(0xFFF0_0000_0000_0000)),
        ("inf_neg_exp", inf, s(-2), Some(0)),
        ("ninf_neg_odd", ninf, s(-1), Some(0x8000_0000_0000_0000)),
        ("nan", QNAN, 5, Some(0x7FF8_0000_0000_0000)),
        ("snan", SNAN, 1, Some(0x7FF8_0000_0000_0000)),
        ("snan_neg", SNAN, s(-1), Some(0x7FF8_0000_0000_0000)),
        ("one_base_max", 1.0, i32::MAX as u64, Some(0x3FF0_0000_0000_0000)),
        ("neg_one_base_max", -1.0, i32::MAX as u64, Some(0xBFF0_0000_0000_0000)),
        ("min_exp", 1.0000001, s(i32::MIN), None),
        ("min_exp_neg_one", -1.0, s(i32::MIN), Some(0x3FF0_0000_0000_0000)),
        ("max_exp", 1.0000001, i32::MAX as u64, None),
        ("neg_max_exp", 1.0000001, s(-i32::MAX), None),
        ("near_one_max", f(0x3FEF_FFFF_FFFF_FFFF), i32::MAX as u64, None),
        ("near_one_neg_max", f(0x3FF0_0000_0000_0001), s(-i32::MAX), None),
        // The costliest input found (`proof-aid worst powidf2`): 61 calls, every
        // product a normal one at 87 CUs.
        ("worst_cu", f(0x3FF0_0000_0004_1936), s(-i32::MAX), None),
        // The exponent's high half is ignored: zero-extended (as codegen's
        // caller passes it), or garbage.
        ("zext_neg", 2.0, z(-1), Some(0x3FE0_0000_0000_0000)),
        ("dirty_hi", 2.0, hi(3, 0xDEAD_BEEF), Some(0x4020_0000_0000_0000)),
        ("dirty_hi_neg", 2.0, hi(-2, 0x1234_5678), Some(0x3FD0_0000_0000_0000)),
        ("dirty_hi_zero", 2.0, hi(0, 0xFFFF_FFFF), Some(0x3FF0_0000_0000_0000)),
    ]
}

#[cfg(not(target_arch = "bpf"))]
pub fn scenarios() -> Vec<Scenario> {
    rows()
        .into_iter()
        .map(|(name, a, b, _)| Scenario {
            name,
            data: data(a, b),
        })
        .collect()
}

/// An exponent: half the time small (`|b| < 64`, where results stay
/// finite and nonzero for most bases), else a random i32 or one with many
/// bits set; in a register sign-extended, zero-extended or with random high
/// bits.
#[cfg(not(target_arch = "bpf"))]
fn draw_exp(rng: &mut Rng) -> u64 {
    let mut x = match rng.below(4) {
        0 | 1 => rng.below(64) as i32,
        2 => rng.next_u64() as i32,
        _ => (u32::MAX >> rng.below(32)) as i32,
    };
    if rng.bool() {
        x = x.wrapping_neg();
    }
    match rng.below(3) {
        0 => x as i64 as u64,
        1 => x as u32 as u64,
        _ => rng.next_u64() << 32 | x as u32 as u64,
    }
}

/// A base from the class draw, or near 1 (where long chains stay finite);
/// an exponent from [`draw_exp`]; the expected result is [`powi`].
#[cfg(not(target_arch = "bpf"))]
pub fn fuzz(rng: &mut Rng) -> Vec<u8> {
    let a = if rng.bool() {
        f64class::draw(rng)
    } else {
        let one = 0x3FF0_0000_0000_0000u64;
        let d = rng.next_u64() >> (12 + rng.below(52));
        f(if rng.bool() { one + d } else { one - d }) * if rng.bool() { 1.0 } else { -1.0 }
    };
    data(a, draw_exp(rng))
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn known_answers() {
        let rows = rows();
        for &(name, a, b, known) in &rows {
            let got = powi(a, b as u32 as i32);
            if let Some(k) = known {
                if f(k).is_nan() {
                    assert!(got.is_nan(), "{name}");
                } else {
                    assert_eq!(got.to_bits(), k, "{name}");
                }
            }
            // The reference is the host's own `powi` (compiler-rt or
            // compiler_builtins), up to NaN payloads.
            let host = core::hint::black_box(a).powi(b as u32 as i32);
            assert!(
                got.to_bits() == host.to_bits() || got.is_nan() && host.is_nan(),
                "{name}"
            );
        }
        let mut names: Vec<_> = rows.iter().map(|r| r.0).collect();
        names.sort();
        names.dedup();
        assert_eq!(names.len(), rows.len(), "duplicate scenario names");
    }

    #[test]
    fn matches_host_powi() {
        let mut rng = Rng::new(crate::host::FUZZ_SEED);
        for _ in 0..100_000 {
            let a = f64class::draw(&mut rng);
            let b = draw_exp(&mut rng) as u32 as i32;
            let (got, host) = (powi(a, b), core::hint::black_box(a).powi(b));
            assert!(
                got.to_bits() == host.to_bits() || got.is_nan() && host.is_nan(),
                "{a:e} {b}"
            );
        }
    }
}
