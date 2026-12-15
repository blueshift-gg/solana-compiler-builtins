//! The libcall probe: every primitive integer, float and memory operation of
//! stable Rust (plus `core::{f32,f64}::math` and `minimum`/`maximum`), each in its own
//! function, built for sBPF v3 with the canonical toolchain so that
//! `cargo xtask libcall-probe` can collect every libcall the toolchain emits and
//! compare the set with `docs/libcalls.md`.
//!
//! Every probe is a `fn()` that feeds `black_box`ed inputs to one operation and
//! `black_box`es the result, so nothing is constant-folded away. Each module
//! lists its probes in a table, and `entrypoint` takes the address of the table
//! of tables, which keeps every probe live through fat LTO. The modules are
//! private and `dead_code` is denied, so a probe or table left out of a table
//! fails the build instead of silently dropping out of the probe.
//!
//! Left out on purpose:
//! - signed `/` and `%` (and everything built on them: `checked_div`,
//!   `div_euclid`, `ilog` with a runtime base, ...) on 8 to 64 bits: the BPF
//!   backend rejects them at compile time ("unsupported signed division"); a
//!   program using them does not build, so they emit no libcall. `i128` division
//!   lowers to libcalls and is probed (`int::i128_div`);
//! - unstable integer and float APIs (`carrying_mul`, `algebraic_add`, `f16`,
//!   `f128`, ...), which change from nightly to nightly. The exceptions are
//!   `core::{f32,f64}::math`, how a `no_std` program gets `floor`, `sqrt`, ...,
//!   and `minimum`/`maximum`, which lower to their own libcalls.

#![no_std]
#![feature(core_float_math, float_minimum_maximum)]
#![deny(dead_code)]
// The probes are deliberately pointless (`x() == x()`), and `abs_sub` is deprecated.
#![allow(clippy::all, deprecated)]

use core::hint::black_box as bb;

#[panic_handler]
fn panic(_: &core::panic::PanicInfo) -> ! {
    unsafe { core::hint::unreachable_unchecked() }
}

/// `probes! { TABLE; name => expr, ... }`: one `fn name() { bb(expr); }` per
/// entry, and `TABLE`, the list of them.
macro_rules! probes {
    ($table:ident; $($name:ident => $e:expr),* $(,)?) => {
        $(
            #[inline(never)]
            fn $name() {
                #[allow(unused_unsafe)]
                let _ = bb(unsafe { $e });
            }
        )*
        pub(crate) static $table: &[fn()] = &[$($name),*];
    };
}

/// Integers: every width, signed and unsigned.
mod int {
    use super::bb;

    /// The operations of every integer type, signed or not.
    macro_rules! common {
        ($t:ty) => {
            type T = $t;
            #[inline(always)]
            fn x() -> T {
                bb(5 as T)
            }
            #[inline(always)]
            fn n() -> u32 {
                bb(3)
            }
            probes! { COMMON;
                // arithmetic (overflow checks are on, so these check too)
                add => x() + x(),
                sub => x() - x(),
                mul => x() * x(),
                shl => x() << n(),
                shr => x() >> n(),
                eq => x() == x(),
                ne => x() != x(),
                lt => x() < x(),
                le => x() <= x(),
                cmp => x().cmp(&x()),
                min => x().min(x()),
                max => x().max(x()),
                clamp => x().clamp(x(), x()),
                abs_diff => x().abs_diff(x()),
                midpoint => x().midpoint(x()),
                // checked, overflowing, wrapping, saturating
                checked_add => x().checked_add(x()),
                checked_sub => x().checked_sub(x()),
                checked_mul => x().checked_mul(x()),
                checked_shl => x().checked_shl(n()),
                checked_shr => x().checked_shr(n()),
                checked_pow => x().checked_pow(n()),
                overflowing_add => x().overflowing_add(x()),
                overflowing_sub => x().overflowing_sub(x()),
                overflowing_mul => x().overflowing_mul(x()),
                overflowing_pow => x().overflowing_pow(n()),
                overflowing_shl => x().overflowing_shl(n()),
                wrapping_add => x().wrapping_add(x()),
                wrapping_sub => x().wrapping_sub(x()),
                wrapping_mul => x().wrapping_mul(x()),
                wrapping_neg => x().wrapping_neg(),
                wrapping_shl => x().wrapping_shl(n()),
                wrapping_shr => x().wrapping_shr(n()),
                wrapping_pow => x().wrapping_pow(n()),
                saturating_add => x().saturating_add(x()),
                saturating_sub => x().saturating_sub(x()),
                saturating_mul => x().saturating_mul(x()),
                saturating_pow => x().saturating_pow(n()),
                pow => x().pow(n()),
                // bits
                leading_zeros => x().leading_zeros(),
                trailing_zeros => x().trailing_zeros(),
                leading_ones => x().leading_ones(),
                trailing_ones => x().trailing_ones(),
                count_ones => x().count_ones(),
                count_zeros => x().count_zeros(),
                swap_bytes => x().swap_bytes(),
                reverse_bits => x().reverse_bits(),
                rotate_left => x().rotate_left(n()),
                rotate_right => x().rotate_right(n()),
                to_be => x().to_be(),
                from_le_bytes => T::from_le_bytes(bb(x().to_be_bytes())),
                // logarithms and roots
                ilog2 => x().ilog2(),
                ilog10 => x().ilog10(),
                checked_ilog2 => x().checked_ilog2(),
                checked_ilog10 => x().checked_ilog10(),
                isqrt => x().isqrt(),
                // casts to every width
                as_u8 => x() as u8,
                as_u16 => x() as u16,
                as_u32 => x() as u32,
                as_u64 => x() as u64,
                as_u128 => x() as u128,
                as_i8 => x() as i8,
                as_i16 => x() as i16,
                as_i32 => x() as i32,
                as_i64 => x() as i64,
                as_i128 => x() as i128,
                try_into_u8 => u8::try_from(x()),
                try_into_i64 => i64::try_from(x()),
            }
        };
    }

    /// Unsigned division and what is built on it.
    macro_rules! unsigned_div {
        () => {
            probes! { DIV;
                div => x() / x(),
                rem => x() % x(),
                checked_div => x().checked_div(x()),
                checked_rem => x().checked_rem(x()),
                wrapping_div => x().wrapping_div(x()),
                wrapping_rem => x().wrapping_rem(x()),
                overflowing_div => x().overflowing_div(x()),
                overflowing_rem => x().overflowing_rem(x()),
                saturating_div => x().saturating_div(x()),
                div_euclid => x().div_euclid(x()),
                rem_euclid => x().rem_euclid(x()),
                checked_div_euclid => x().checked_div_euclid(x()),
                checked_rem_euclid => x().checked_rem_euclid(x()),
                div_ceil => x().div_ceil(x()),
                next_multiple_of => x().next_multiple_of(x()),
                checked_next_multiple_of => x().checked_next_multiple_of(x()),
                is_multiple_of => x().is_multiple_of(x()),
                ilog => x().ilog(x()),
                checked_ilog => x().checked_ilog(x()),
                div_nonzero => x() / core::num::NonZero::new(x()).unwrap(),
                rem_nonzero => x() % core::num::NonZero::new(x()).unwrap(),
                div_const => x() / 10,
                rem_const => x() % 10,
            }
        };
    }

    /// Unsigned-only operations.
    macro_rules! unsigned {
        ($m:ident, $t:ty) => {
            mod $m {
                use super::bb;
                common!($t);
                unsigned_div!();
                probes! { UNSIGNED;
                    is_power_of_two => x().is_power_of_two(),
                    next_power_of_two => x().next_power_of_two(),
                    checked_next_power_of_two => x().checked_next_power_of_two(),
                    checked_add_signed => x().checked_add_signed(bb(-1)),
                    wrapping_add_signed => x().wrapping_add_signed(bb(-1)),
                    saturating_add_signed => x().saturating_add_signed(bb(-1)),
                    overflowing_add_signed => x().overflowing_add_signed(bb(-1)),
                    cast_signed => x().cast_signed(),
                    checked_neg => x().checked_neg(),
                }
                pub(crate) static ALL: &[&[fn()]] = &[COMMON, DIV, UNSIGNED];
            }
        };
    }

    /// Signed-only operations, without division.
    macro_rules! signed {
        ($m:ident, $t:ty) => {
            mod $m {
                use super::bb;
                common!($t);
                probes! { SIGNED;
                    neg => -x(),
                    abs => x().abs(),
                    checked_abs => x().checked_abs(),
                    wrapping_abs => x().wrapping_abs(),
                    saturating_abs => x().saturating_abs(),
                    overflowing_abs => x().overflowing_abs(),
                    unsigned_abs => x().unsigned_abs(),
                    checked_neg => x().checked_neg(),
                    saturating_neg => x().saturating_neg(),
                    overflowing_neg => x().overflowing_neg(),
                    signum => x().signum(),
                    is_negative => x().is_negative(),
                    checked_add_unsigned => x().checked_add_unsigned(bb(1)),
                    saturating_sub_unsigned => x().saturating_sub_unsigned(bb(1)),
                    cast_unsigned => x().cast_unsigned(),
                }
                pub(crate) static ALL: &[&[fn()]] = &[COMMON, SIGNED];
            }
        };
    }

    unsigned!(u8_, u8);
    unsigned!(u16_, u16);
    unsigned!(u32_, u32);
    unsigned!(u64_, u64);
    unsigned!(u128_, u128);
    unsigned!(usize_, usize);
    signed!(i8_, i8);
    signed!(i16_, i16);
    signed!(i32_, i32);
    signed!(i64_, i64);
    signed!(i128_, i128);
    signed!(isize_, isize);

    /// Signed division: only `i128` (on 8 to 64 bits it does not compile).
    mod i128_div {
        use super::bb;
        type T = i128;
        #[inline(always)]
        fn x() -> T {
            bb(5)
        }
        probes! { DIV;
            div => x() / x(),
            rem => x() % x(),
            checked_div => x().checked_div(x()),
            checked_rem => x().checked_rem(x()),
            wrapping_div => x().wrapping_div(x()),
            wrapping_rem => x().wrapping_rem(x()),
            overflowing_div => x().overflowing_div(x()),
            overflowing_rem => x().overflowing_rem(x()),
            saturating_div => x().saturating_div(x()),
            div_euclid => x().div_euclid(x()),
            rem_euclid => x().rem_euclid(x()),
            checked_div_euclid => x().checked_div_euclid(x()),
            checked_rem_euclid => x().checked_rem_euclid(x()),
            wrapping_div_euclid => x().wrapping_div_euclid(x()),
            wrapping_rem_euclid => x().wrapping_rem_euclid(x()),
            ilog => x().ilog(x()),
            checked_ilog => x().checked_ilog(x()),
            div_const => x() / 10,
            rem_const => x() % 10,
        }
    }

    /// Widening multiplication through `u128`/`i128`.
    mod widening {
        use super::bb;
        probes! { WIDENING;
            u64_to_u128 => bb(5u64) as u128 * bb(7u64) as u128,
            i64_to_i128 => bb(5i64) as i128 * bb(-7i64) as i128,
            u32_to_u64 => bb(5u32) as u64 * bb(7u32) as u64,
        }
    }

    pub(crate) static ALL: &[&[&[fn()]]] = &[
        u8_::ALL,
        u16_::ALL,
        u32_::ALL,
        u64_::ALL,
        u128_::ALL,
        usize_::ALL,
        i8_::ALL,
        i16_::ALL,
        i32_::ALL,
        i64_::ALL,
        i128_::ALL,
        isize_::ALL,
        &[i128_div::DIV, widening::WIDENING],
    ];
}

/// Floats: `f32` and `f64`.
mod float {
    use super::bb;

    macro_rules! float {
        ($m:ident, $t:ident, $other:ty) => {
            mod $m {
                use super::bb;
                use core::$t::math;
                type T = $t;
                #[inline(always)]
                fn x() -> T {
                    bb(1.5)
                }
                #[inline(always)]
                fn i() -> i32 {
                    bb(3)
                }
                probes! { ARITH;
                    add => x() + x(),
                    sub => x() - x(),
                    mul => x() * x(),
                    div => x() / x(),
                    rem => x() % x(),
                    neg => -x(),
                    add_assign => { let mut a = x(); a += x(); a },
                    div_euclid => math::div_euclid(x(), x()),
                    rem_euclid => math::rem_euclid(x(), x()),
                    powi => math::powi(x(), i()),
                    mul_add => math::mul_add(x(), x(), x()),
                    sqrt => math::sqrt(x()),
                    cbrt => math::cbrt(x()),
                    abs_sub => math::abs_sub(x(), x()),
                    floor => math::floor(x()),
                    ceil => math::ceil(x()),
                    trunc => math::trunc(x()),
                    round => math::round(x()),
                    round_ties_even => math::round_ties_even(x()),
                    fract => math::fract(x()),
                    abs => x().abs(),
                    copysign => x().copysign(x()),
                    signum => x().signum(),
                    min => x().min(x()),
                    max => x().max(x()),
                    minimum => x().minimum(x()),
                    maximum => x().maximum(x()),
                    midpoint => x().midpoint(x()),
                    recip => x().recip(),
                    to_degrees => x().to_degrees(),
                    to_radians => x().to_radians(),
                    next_up => x().next_up(),
                    next_down => x().next_down(),
                }
                probes! { CMP;
                    eq => x() == x(),
                    ne => x() != x(),
                    lt => x() < x(),
                    le => x() <= x(),
                    gt => x() > x(),
                    ge => x() >= x(),
                    partial_cmp => x().partial_cmp(&x()),
                    total_cmp => x().total_cmp(&x()),
                    clamp => x().clamp(x(), x()),
                    is_nan => x().is_nan(),
                    is_finite => x().is_finite(),
                    is_infinite => x().is_infinite(),
                    is_normal => x().is_normal(),
                    is_subnormal => x().is_subnormal(),
                    classify => x().classify(),
                    is_sign_negative => x().is_sign_negative(),
                }
                probes! { CONV;
                    to_u8 => x() as u8,
                    to_u16 => x() as u16,
                    to_u32 => x() as u32,
                    to_u64 => x() as u64,
                    to_u128 => x() as u128,
                    to_usize => x() as usize,
                    to_i8 => x() as i8,
                    to_i16 => x() as i16,
                    to_i32 => x() as i32,
                    to_i64 => x() as i64,
                    to_i128 => x() as i128,
                    to_isize => x() as isize,
                    unchecked_u8 => x().to_int_unchecked::<u8>(),
                    unchecked_u16 => x().to_int_unchecked::<u16>(),
                    unchecked_u32 => x().to_int_unchecked::<u32>(),
                    unchecked_u64 => x().to_int_unchecked::<u64>(),
                    unchecked_u128 => x().to_int_unchecked::<u128>(),
                    unchecked_i8 => x().to_int_unchecked::<i8>(),
                    unchecked_i16 => x().to_int_unchecked::<i16>(),
                    unchecked_i32 => x().to_int_unchecked::<i32>(),
                    unchecked_i64 => x().to_int_unchecked::<i64>(),
                    unchecked_i128 => x().to_int_unchecked::<i128>(),
                    from_u8 => bb(5u8) as T,
                    from_u16 => bb(5u16) as T,
                    from_u32 => bb(5u32) as T,
                    from_u64 => bb(5u64) as T,
                    from_u128 => bb(5u128) as T,
                    from_usize => bb(5usize) as T,
                    from_i8 => bb(5i8) as T,
                    from_i16 => bb(5i16) as T,
                    from_i32 => bb(5i32) as T,
                    from_i64 => bb(5i64) as T,
                    from_i128 => bb(5i128) as T,
                    from_isize => bb(5isize) as T,
                    from_lossless_u8 => T::from(bb(5u8)),
                    from_lossless_i16 => T::from(bb(5i16)),
                    to_other => x() as $other,
                    from_other => bb(1.5 as $other) as T,
                    to_bits => x().to_bits(),
                    from_bits => T::from_bits(bb(x().to_bits())),
                }
                pub(crate) static ALL: &[&[fn()]] = &[ARITH, CMP, CONV];
            }
        };
    }

    float!(f32_, f32, f64);
    float!(f64_, f64, f32);

    pub(crate) static ALL: &[&[&[fn()]]] = &[f32_::ALL, f64_::ALL];
}

/// Memory: copies, fills and comparisons with runtime lengths and large sizes.
mod mem {
    use super::bb;

    #[derive(Clone, Copy, PartialEq)]
    struct Big([u64; 64]);

    #[inline(always)]
    fn len() -> usize {
        bb(40)
    }

    probes! { MEM;
        copy => {
            let (s, mut d) = ([1u8; 256], [0u8; 256]);
            core::ptr::copy(bb(&s).as_ptr(), bb(&mut d).as_mut_ptr(), len());
            d
        },
        copy_nonoverlapping => {
            let (s, mut d) = ([1u8; 256], [0u8; 256]);
            core::ptr::copy_nonoverlapping(bb(&s).as_ptr(), bb(&mut d).as_mut_ptr(), len());
            d
        },
        copy_from_slice => {
            let (s, mut d) = ([1u8; 256], [0u8; 256]);
            d[..len()].copy_from_slice(&bb(&s)[..len()]);
            d
        },
        copy_within => {
            let mut d = [1u8; 256];
            bb(&mut d).copy_within(..len(), 8);
            d
        },
        write_bytes => {
            let mut d = [1u8; 256];
            core::ptr::write_bytes(bb(&mut d).as_mut_ptr(), bb(7), len());
            d
        },
        fill => {
            let mut d = [1u8; 256];
            bb(&mut d)[..len()].fill(bb(7));
            d
        },
        fill_zero => {
            let mut d = [1u8; 256];
            bb(&mut d)[..len()].fill(0);
            d
        },
        fill_u64 => {
            let mut d = [1u64; 64];
            bb(&mut d)[..len()].fill(bb(7));
            d
        },
        zero_large => [0u8; 1024],
        struct_move => {
            let a = bb(Big([bb(3); 64]));
            bb(&a);
            let b = a;
            b
        },
        struct_eq => bb(Big([3; 64])) == bb(Big([4; 64])),
        slice_eq => bb(&[1u8; 64][..len()]) == bb(&[2u8; 64][..len()]),
        slice_ne => bb(&[1u8; 64][..len()]) != bb(&[2u8; 64][..len()]),
        slice_cmp => bb(&[1u8; 64][..len()]).cmp(bb(&[2u8; 64][..len()])),
        slice_lt => bb(&[1u8; 64][..len()]) < bb(&[2u8; 64][..len()]),
        slice_u64_eq => bb(&[1u64; 64][..len()]) == bb(&[2u64; 64][..len()]),
        array_eq => bb([1u8; 64]) == bb([2u8; 64]),
        str_eq => bb("probe-string-one") == bb("probe-string-two"),
        str_cmp => bb("probe-string-one").cmp(bb("probe-string-two")),
        swap => {
            let (mut a, mut b) = ([1u8; 256], [2u8; 256]);
            core::mem::swap(bb(&mut a), bb(&mut b));
            (a, b)
        },
        swap_slices => {
            let (mut a, mut b) = ([1u8; 256], [2u8; 256]);
            bb(&mut a)[..len()].swap_with_slice(&mut bb(&mut b)[..len()]);
            (a, b)
        },
        read_unaligned => core::ptr::read_unaligned(bb(&[1u8; 600]).as_ptr() as *const Big),
    }
}

static ALL: &[&[&[&[fn()]]]] = &[int::ALL, float::ALL, &[&[mem::MEM]]];

/// Takes the address of every probe table, so that LTO keeps every probe.
#[no_mangle]
pub fn entrypoint(_input: *mut u8) -> u64 {
    bb(ALL);
    0
}
