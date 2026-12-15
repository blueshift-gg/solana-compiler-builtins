//! `__powisf2`: f32 to an i32 power (`f32::powi`).
//!
//! Payload: `[a][b][expected]`, one slot each; `a` is the argument register
//! (the f32 bits in the low half, whatever the caller left in the high half),
//! `b` the exponent register (the i32 in its low half; codegen's caller loads
//! it zero-extended, the builtin ignores the high half). The expected result
//! is [`powi`], compiler-rt's square-and-multiply with the host's correctly
//! rounded f32 `*` and `/`, zero-extended; where it is a NaN, any quiet NaN
//! with a zero high half matches (`MODE_NAN`). `run` calls the symbol
//! through a black-boxed function pointer over `u64` registers.

#[cfg(target_arch = "bpf")]
use crate::wire::Reader;

#[cfg(target_arch = "bpf")]
extern "C" {
    fn __powisf2(a: u64, b: u64) -> u64;
}

#[cfg(target_arch = "bpf")]
#[inline(never)]
pub fn run(mode: u8, r: &mut Reader) -> bool {
    super::addsf::run(mode, r, __powisf2)
}

#[cfg(not(target_arch = "bpf"))]
use crate::{
    host::{
        encode,
        f32class::{draw, f, reg, MAX_SUB, MIN_SUB, QNAN, SNAN},
        rng::Rng,
        Scenario,
    },
    wire::{MODE_EXACT, MODE_NAN},
};

/// compiler-rt's `__powisf2` (and upstream `compiler_builtins`'): square and
/// multiply over the bits of `|b|`, then the reciprocal for `b < 0`, every
/// operation the host's correctly rounded binary32 `*` or `/`.
#[cfg(not(target_arch = "bpf"))]
pub fn powi(a: f32, b: i32) -> f32 {
    let mut a = a;
    let mut n = b.unsigned_abs();
    let mut r = 1.0f32;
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
fn data(a: u64, b: u64) -> Vec<u8> {
    let expected = powi(f32::from_bits(a as u32), b as u32 as i32);
    let mode = if expected.is_nan() {
        MODE_NAN
    } else {
        MODE_EXACT
    };
    let payload: Vec<u8> = [a, b, expected.to_bits() as u64]
        .iter()
        .flat_map(|v| v.to_le_bytes())
        .collect();
    encode("powisf2", mode, &payload)
}

/// `(scenario name, a register, b register, known result bits)`; `None` takes
/// the reference's result as the answer.
#[cfg(not(target_arch = "bpf"))]
pub type Row = (&'static str, u64, u64, Option<u32>);

#[cfg(not(target_arch = "bpf"))]
#[rustfmt::skip]
fn rows() -> Vec<Row> {
    // A clean base register, one with garbage in the high half.
    let c = |x: f32| reg(x, 0);
    let d = |x: f32| reg(x, 0xDEAD_BEEF);
    // A sign-extended exponent register, a zero-extended one, one with `h` above.
    let s = |x: i32| x as i64 as u64;
    let z = |x: i32| x as u32 as u64;
    let hi = |x: i32, h: u32| (h as u64) << 32 | x as u32 as u64;
    let (inf, ninf) = (f32::INFINITY, f32::NEG_INFINITY);
    vec![
        ("zero_exp", c(1.5), 0, Some(0x3F80_0000)),
        ("zero_exp_nan", c(QNAN), 0, Some(0x3F80_0000)),
        ("zero_exp_zero", c(0.0), 0, Some(0x3F80_0000)),
        ("one", c(1.5), 1, Some(0x3FC0_0000)),
        ("two", c(1.5), 2, Some(0x4010_0000)),
        ("three", c(1.5), 3, Some(0x4058_0000)),
        ("ten", c(2.0), 10, Some(0x4480_0000)),
        ("neg_one", c(2.0), s(-1), Some(0x3F00_0000)),
        ("neg_two", c(4.0), s(-2), Some(0x3D80_0000)),
        ("neg_base_odd", c(-2.0), 3, Some(0xC100_0000)),
        ("neg_base_even", c(-2.0), 4, Some(0x4180_0000)),
        ("rounded", c(1.1), 7, None),
        ("rounded_neg", c(1.1), s(-7), None),
        ("third_recip", c(3.0), s(-1), Some(0x3EAA_AAAB)),
        ("overflow", c(10.0), 40, Some(0x7F80_0000)),
        ("overflow_neg_base", c(-10.0), 41, Some(0xFF80_0000)),
        ("underflow", c(0.1), 60, Some(0)),
        ("subnormal_result", c(0.5), 149, Some(1)),
        ("recip_overflow", c(MIN_SUB), s(-1), Some(0x7F80_0000)),
        ("recip_underflow", c(10.0), s(-60), Some(0)),
        ("subnormal_base", c(MIN_SUB), 1, Some(1)),
        ("subnormal_square", c(MIN_SUB), 2, Some(0)),
        ("max_sub_square", c(MAX_SUB), 2, Some(0)),
        ("zero_neg_exp", c(0.0), s(-1), Some(0x7F80_0000)),
        ("neg_zero_neg_odd", c(-0.0), s(-3), Some(0xFF80_0000)),
        ("neg_zero_even", c(-0.0), 2, Some(0)),
        ("inf", c(inf), 3, Some(0x7F80_0000)),
        ("ninf_odd", c(ninf), 3, Some(0xFF80_0000)),
        ("inf_neg_exp", c(inf), s(-2), Some(0)),
        ("ninf_neg_odd", c(ninf), s(-1), Some(0x8000_0000)),
        ("nan", c(QNAN), 5, Some(0x7FC0_0000)),
        ("nan_one", c(QNAN), 1, Some(0x7FC0_0000)),
        ("snan", c(SNAN), 1, Some(0x7FC0_0000)),
        ("snan_two", c(SNAN), 2, Some(0x7FC0_0000)),
        ("snan_neg", c(SNAN), s(-1), Some(0x7FC0_0000)),
        ("one_base_max", c(1.0), i32::MAX as u64, Some(0x3F80_0000)),
        ("neg_one_base_max", c(-1.0), i32::MAX as u64, Some(0xBF80_0000)),
        ("min_exp", c(1.000_000_1), s(i32::MIN), None),
        ("min_exp_neg_one", c(-1.0), s(i32::MIN), Some(0x3F80_0000)),
        ("max_exp", c(1.000_000_1), i32::MAX as u64, None),
        ("neg_max_exp", c(1.000_000_1), s(-i32::MAX), None),
        ("near_one_max", c(f(0x3F7F_FFFF)), i32::MAX as u64, None),
        ("near_one_neg_max", c(f(0x3F80_0001)), s(-i32::MAX), None),
        // The costliest input found (`proof-aid worst powisf2`): 61 calls, every
        // product a normal one, and the reciprocal.
        ("worst_cu", c(f(0x3F7F_FFFD)), s(-i32::MAX), None),
        // The exponent's high half is ignored: zero-extended (as codegen's
        // caller passes it), or garbage.
        ("zext_neg", c(2.0), z(-1), Some(0x3F00_0000)),
        ("dirty_hi", c(2.0), hi(3, 0xDEAD_BEEF), Some(0x4100_0000)),
        ("dirty_hi_neg", c(2.0), hi(-2, 0x1234_5678), Some(0x3E80_0000)),
        ("dirty_hi_zero", c(2.0), hi(0, 0xFFFF_FFFF), Some(0x3F80_0000)),
        // The base's high half is ignored, also where the base is returned
        // unmultiplied (`b = 1`) and must come back zero-extended.
        ("dirty_base_one", d(1.5), 1, Some(0x3FC0_0000)),
        ("dirty_base_nan_one", d(QNAN), 1, Some(0x7FC0_0000)),
        ("dirty_base_snan_one", d(SNAN), 1, Some(0x7FC0_0000)),
        ("dirty_base_neg_one", d(2.0), s(-1), Some(0x3F00_0000)),
        ("dirty_base_two", d(1.5), 2, Some(0x4010_0000)),
        ("dirty_base_three", d(1.5), 3, Some(0x4058_0000)),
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

/// An exponent: half the time small (`|b| < 64`), else a random i32 or one
/// with many bits set; in a register sign-extended, zero-extended or with
/// random high bits.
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

/// A base from the class draw, or near 1 (where long chains stay finite),
/// with random high bits one time in two; an exponent from [`draw_exp`].
#[cfg(not(target_arch = "bpf"))]
pub fn fuzz(rng: &mut Rng) -> Vec<u8> {
    let a = if rng.bool() {
        draw(rng)
    } else {
        let one = 0x3F80_0000u32;
        let d = (rng.next_u64() as u32) >> (9 + rng.below(23));
        let x = f(if rng.bool() { one + d } else { one - d });
        if rng.bool() {
            x
        } else {
            -x
        }
    };
    let hi = if rng.bool() { rng.next_u64() as u32 } else { 0 };
    data(reg(a, hi), draw_exp(rng))
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn known_answers() {
        let rows = rows();
        for &(name, a, b, known) in &rows {
            let a = f32::from_bits(a as u32);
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
            let a = draw(&mut rng);
            let b = draw_exp(&mut rng) as u32 as i32;
            let (got, host) = (powi(a, b), core::hint::black_box(a).powi(b));
            assert!(
                got.to_bits() == host.to_bits() || got.is_nan() && host.is_nan(),
                "{a:e} {b}"
            );
        }
    }
}
