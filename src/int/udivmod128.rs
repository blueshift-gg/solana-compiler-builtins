/// Leading zeros by binary search, the VM has no instruction for it and LLVM's expansion is longer
#[cfg(target_arch = "bpf")]
#[inline(always)]
fn clz64(mut x: u64) -> u32 {
    if x == 0 {
        return 64;
    }
    let mut n = 0u32;
    if x >> 32 == 0 {
        n = n.wrapping_add(32);
        x <<= 32;
    }
    if x >> 48 == 0 {
        n = n.wrapping_add(16);
        x <<= 16;
    }
    if x >> 56 == 0 {
        n = n.wrapping_add(8);
        x <<= 8;
    }
    if x >> 60 == 0 {
        n = n.wrapping_add(4);
        x <<= 4;
    }
    if x >> 62 == 0 {
        n = n.wrapping_add(2);
        x <<= 2;
    }
    if x >> 63 == 0 {
        n = n.wrapping_add(1);
    }
    n
}

/// 128-by-64 division in 32-bit digits for a normalized `v` (top bit set) and `un32 < v`
#[cfg(target_arch = "bpf")]
#[inline(always)]
fn divlu_norm(un32: u64, un10: u64, v: u64) -> (u64, u64) {
    const B: u64 = 1 << 32;
    const MASK: u64 = B - 1;

    let (vn1, vn0) = (v >> 32, v & MASK);
    let (un1, un0) = (un10 >> 32, un10 & MASK);

    let mut q1 = un32 / vn1;
    let mut rhat = un32.wrapping_sub(q1.wrapping_mul(vn1));
    while q1 >= B || q1.wrapping_mul(vn0) > (rhat << 32).wrapping_add(un1) {
        q1 = q1.wrapping_sub(1);
        rhat = rhat.wrapping_add(vn1);
        if rhat >= B {
            break;
        }
    }

    let un21 = (un32 << 32)
        .wrapping_add(un1)
        .wrapping_sub(q1.wrapping_mul(v));
    let mut q0 = un21 / vn1;
    let mut rhat = un21.wrapping_sub(q0.wrapping_mul(vn1));
    while q0 >= B || q0.wrapping_mul(vn0) > (rhat << 32).wrapping_add(un0) {
        q0 = q0.wrapping_sub(1);
        rhat = rhat.wrapping_add(vn1);
        if rhat >= B {
            break;
        }
    }

    let r = (un21 << 32)
        .wrapping_add(un0)
        .wrapping_sub(q0.wrapping_mul(v));
    ((q1 << 32) | q0, r)
}

/// Full 64x64 product as (hi, lo) from 32-bit halves
#[cfg(target_arch = "bpf")]
#[inline(always)]
pub(crate) fn mul64(a: u64, b: u64) -> (u64, u64) {
    const MASK: u64 = (1 << 32) - 1;
    let (a1, a0, b1, b0) = (a >> 32, a & MASK, b >> 32, b & MASK);
    let p00 = a0.wrapping_mul(b0);
    let p01 = a0.wrapping_mul(b1);
    let p10 = a1.wrapping_mul(b0);
    let p11 = a1.wrapping_mul(b1);
    let mid = (p00 >> 32)
        .wrapping_add(p01 & MASK)
        .wrapping_add(p10 & MASK);
    (
        p11.wrapping_add(p01 >> 32)
            .wrapping_add(p10 >> 32)
            .strict_add(mid >> 32),
        (mid << 32) | (p00 & MASK),
    )
}

/**
 * Its arithmetic never overflows where it runs (the Lean proofs show it), and none of it depends
 * on the build's overflow checks: `wrapping_*` where that compiles to the proved bytecode,
 * `strict_*` where only its dead overflow edge (LLVM removes it) steers LLVM there, and one
 * `unchecked_shr` (its count is `96 - s` with `s > 32`) where neither does
 *
 * u128 division on 64-bit halves. It never divides or shifts a whole u128, since LLVM lowers
 * those to libcalls, this one included. A zero divisor gives a quotient of 0 and leaves the
 * remainder as the dividend, like eBPF's own division, safe Rust never gets here because `/`
 * checks for zero first
 **/
#[cfg(target_arch = "bpf")]
#[inline(always)]
pub(crate) fn udivmod128(n: u128, d: u128) -> (u128, u128) {
    let (n_hi, n_lo) = ((n >> 64) as u64, n as u64);
    let (d_hi, d_lo) = ((d >> 64) as u64, d as u64);

    if d_hi == 0 {
        if d_lo == 0 {
            return (0, n);
        }
        if n_hi == 0 {
            return ((n_lo / d_lo) as u128, (n_lo % d_lo) as u128);
        }

        // Under 2^32 every partial remainder shifted by 32 bits still fits a u64
        if d_lo >> 32 == 0 {
            let mut q: u128 = 0;
            let mut r: u64 = 0;
            for word in [
                n_hi >> 32,
                n_hi & 0xFFFF_FFFF,
                n_lo >> 32,
                n_lo & 0xFFFF_FFFF,
            ] {
                let cur = (r << 32) | word;
                q = (q << 32) | (cur / d_lo) as u128;
                r = cur % d_lo;
            }
            return (q, r as u128);
        }

        let (q_hi, r_hi) = (n_hi / d_lo, n_hi % d_lo);
        let s = clz64(d_lo);
        let v = d_lo.wrapping_shl(s);
        let un32 = if s == 0 {
            r_hi
        } else {
            r_hi.wrapping_shl(s) | n_lo.wrapping_shr(64u32.wrapping_sub(s))
        };
        let (q_lo, r) = divlu_norm(un32, n_lo.wrapping_shl(s), v);
        return (
            ((q_hi as u128) << 64) | q_lo as u128,
            r.wrapping_shr(s) as u128,
        );
    }

    if d_hi > n_hi || (d_hi == n_hi && d_lo > n_lo) {
        return (0, n);
    }

    // Close operands give a quotient of 1, so one subtraction answers them before any estimate,
    // and the high halves alone rule it out when n_hi - d_hi passes d_hi + 1
    if n_hi.wrapping_sub(d_hi) <= d_hi.wrapping_add(1) {
        let (r_lo, borrow) = n_lo.overflowing_sub(d_lo);
        let r_hi = n_hi.wrapping_sub(d_hi).wrapping_sub(borrow as u64);
        if r_hi < d_hi || (r_hi == d_hi && r_lo < d_lo) {
            return (1, ((r_hi as u128) << 64) | r_lo as u128);
        }
    }

    let s = clz64(d_hi);

    // With 33 quotient bits or fewer one native division of the top 64 bits lands at most a few
    // units low, the shift test equals s - clz64(n_hi) <= 32 without counting zeros on large quotients
    if s <= 32 || unsafe { n_hi.unchecked_shr(96u32.wrapping_sub(s)) } == 0 {
        let k = clz64(n_hi);
        let (nt, dt) = if k == 0 {
            (n_hi, d_hi)
        } else {
            (
                n_hi.wrapping_shl(k) | n_lo.wrapping_shr(64u32.wrapping_sub(k)),
                d_hi.wrapping_shl(k) | d_lo.wrapping_shr(64u32.wrapping_sub(k)),
            )
        };
        let mut q = if dt == u64::MAX {
            0
        } else {
            nt / dt.strict_add(1)
        };
        let (p_hi, p_lo) = mul64(q, d_lo);
        let p_hi = p_hi.strict_add(q.wrapping_mul(d_hi));
        let (mut r_lo, borrow) = n_lo.overflowing_sub(p_lo);
        let mut r_hi = n_hi.wrapping_sub(p_hi).wrapping_sub(borrow as u64);
        while r_hi > d_hi || (r_hi == d_hi && r_lo >= d_lo) {
            q = q.strict_add(1);
            let (lo, borrow) = r_lo.overflowing_sub(d_lo);
            r_lo = lo;
            r_hi = r_hi.wrapping_sub(d_hi).strict_sub(borrow as u64);
        }
        return (q as u128, ((r_hi as u128) << 64) | r_lo as u128);
    }

    // The quotient fits in 64 bits, estimate it from the top 64 bits of the normalized divisor
    let v1 = if s == 0 {
        d_hi
    } else {
        d_hi.strict_shl(s) | d_lo.wrapping_shr(64u32.wrapping_sub(s))
    };
    let (q1, _) = divlu_norm(n_hi >> 1, (n_lo >> 1) | (n_hi << 63), v1);
    let mut q = q1.wrapping_shr(63u32.wrapping_sub(s)).saturating_sub(1);

    let (p_hi, p_lo) = mul64(q, d_lo);
    let p_hi = p_hi.strict_add(q.wrapping_mul(d_hi));
    let (mut r_lo, borrow) = n_lo.overflowing_sub(p_lo);
    let mut r_hi = n_hi.wrapping_sub(p_hi).wrapping_sub(borrow as u64);
    if r_hi > d_hi || (r_hi == d_hi && r_lo >= d_lo) {
        q = q.wrapping_add(1);
        let (lo, borrow) = r_lo.overflowing_sub(d_lo);
        r_lo = lo;
        r_hi = r_hi.wrapping_sub(d_hi).wrapping_sub(borrow as u64);
    }

    (q as u128, ((r_hi as u128) << 64) | r_lo as u128)
}
