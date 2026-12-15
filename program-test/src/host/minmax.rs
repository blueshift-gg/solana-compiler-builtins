//! Host references and the fuzz draw of the f64 minimum/maximum libcalls
//! (`fminimum_num`, `fmaximum_num`, `fminimum`, `fmaximum`) and `fdim`.
//!
//! The references follow IEEE 754-2019 §9.6 and C23 7.12.12, written from
//! `f64::total_cmp` (which orders `-0 < +0`) and `is_nan`, not from the
//! builtins' algorithm. A NaN result is expected only as "some NaN"
//! (`MODE_NAN`); every other result must match bit for bit, so the sign of a
//! zero result is checked.

use super::{
    f64class::{data, draw, mode_for},
    rng::Rng,
};

/// `a < b` in the IEEE order with `-0 < +0`, for non-NaN operands.
fn lt(a: f64, b: f64) -> bool {
    a.total_cmp(&b).is_lt()
}

/// `minimumNumber`: a NaN operand is ignored unless both are NaN.
pub fn minimum_num(a: f64, b: f64) -> f64 {
    match (a.is_nan(), b.is_nan()) {
        (true, true) => f64::NAN,
        (true, false) => b,
        (false, true) => a,
        _ => {
            if lt(b, a) {
                b
            } else {
                a
            }
        }
    }
}

/// `maximumNumber`: a NaN operand is ignored unless both are NaN.
pub fn maximum_num(a: f64, b: f64) -> f64 {
    match (a.is_nan(), b.is_nan()) {
        (true, true) => f64::NAN,
        (true, false) => b,
        (false, true) => a,
        _ => {
            if lt(a, b) {
                b
            } else {
                a
            }
        }
    }
}

/// `minimum`: NaN if either operand is NaN.
pub fn minimum(a: f64, b: f64) -> f64 {
    if a.is_nan() || b.is_nan() {
        f64::NAN
    } else {
        minimum_num(a, b)
    }
}

/// `maximum`: NaN if either operand is NaN.
pub fn maximum(a: f64, b: f64) -> f64 {
    if a.is_nan() || b.is_nan() {
        f64::NAN
    } else {
        maximum_num(a, b)
    }
}

/// `fdim`: `a - b` if `a > b`, `+0` otherwise, NaN if either operand is NaN.
pub fn fdim(a: f64, b: f64) -> f64 {
    if a.is_nan() || b.is_nan() {
        f64::NAN
    } else if a > b {
        a - b
    } else {
        0.0
    }
}

/// `a, b` from the `f64class` draw; one time in eight `b = a`, one in eight
/// `b = -a` (so equal values and `±0` pairs are common). The expected result
/// is `op(a, b)`.
pub fn fuzz(name: &str, op: fn(f64, f64) -> f64, rng: &mut Rng) -> Vec<u8> {
    let a = draw(rng);
    let b = match rng.below(8) {
        0 => a,
        1 => -a,
        _ => draw(rng),
    };
    let expected = op(a, b);
    data(name, mode_for(expected), &[a, b], expected)
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::host::f64class::{f, QNAN, SNAN};

    const VALUES: [f64; 14] = [
        0.0,
        -0.0,
        1.0,
        -1.0,
        2.5,
        -2.5,
        f(1),
        f(0x8000_0000_0000_0001),
        f64::MAX,
        f64::MIN,
        f64::INFINITY,
        f64::NEG_INFINITY,
        QNAN,
        SNAN,
    ];

    /// The references against the host's own operations where those are
    /// specified: `f64::min`/`max` (the NaN rule; equal on everything but a
    /// `±0` pair, whose result Rust leaves open), and the C library's `fdim`
    /// (`abs_sub`).
    #[test]
    #[allow(deprecated)]
    fn against_host() {
        for a in VALUES {
            for b in VALUES {
                let zeros = a == 0.0 && b == 0.0;
                for (got, host) in [(minimum_num(a, b), a.min(b)), (maximum_num(a, b), a.max(b))] {
                    assert!(
                        got.to_bits() == host.to_bits()
                            || (got.is_nan() && host.is_nan())
                            || (zeros && got == host),
                        "{a} {b}"
                    );
                }
                let (got, host) = (fdim(a, b), a.abs_sub(b));
                assert!(
                    got.to_bits() == host.to_bits() || (got.is_nan() && host.is_nan()),
                    "fdim {a} {b}"
                );
                if !(a.is_nan() || b.is_nan()) {
                    assert_eq!(minimum(a, b).to_bits(), minimum_num(a, b).to_bits());
                    assert_eq!(maximum(a, b).to_bits(), maximum_num(a, b).to_bits());
                } else {
                    assert!(minimum(a, b).is_nan() && maximum(a, b).is_nan());
                }
            }
        }
        assert_eq!(minimum_num(0.0, -0.0).to_bits(), (-0.0f64).to_bits());
        assert_eq!(minimum_num(-0.0, 0.0).to_bits(), (-0.0f64).to_bits());
        assert_eq!(maximum_num(0.0, -0.0).to_bits(), 0);
        assert_eq!(maximum_num(-0.0, 0.0).to_bits(), 0);
        assert_eq!(fdim(0.0, -0.0).to_bits(), 0);
        assert_eq!(fdim(-0.0, 0.0).to_bits(), 0);
    }
}
