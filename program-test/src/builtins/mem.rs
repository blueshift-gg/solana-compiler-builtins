//! Shared pieces of the memory builtin modules (`memcpy`, `memmove`,
//! `memset`, `memcmp`, `bcmp`); not a builtin itself.
//!
//! Every memory payload starts with two slots, `[n][sub]`: the length and a
//! sub-mode. [`SUB_DYN`] calls the exported C symbol through a black-boxed
//! function pointer with a runtime `n`, so the timed window holds exactly one
//! `callx` into our builtin. [`SUB_FIXED`] instead calls an `#[inline(never)]`
//! wrapper monomorphized for a compile-time `n` (one of [`FIXED_LENGTHS`])
//! around the Rust intrinsic (`ptr::copy_nonoverlapping`, `ptr::copy`,
//! `ptr::write_bytes`, `<[u8]>::cmp`, `<[u8]>::eq`): LLVM expands those inline
//! for small `n`, so this times what user code actually gets (wrapper call
//! included) and is what the inline thresholds are tuned against.
//!
//! `n` is at most [`MAX_N`]; anything larger fails. Buffers the builtin
//! writes live in a [`Scratch`] on the stack, fenced by guard bytes that must
//! survive the call.

/// Largest accepted `n`.
pub const MAX_N: usize = 256;
/// Largest accepted `|offset|` of a `memmove` payload.
pub const MAX_OFFSET: usize = 8;

/// Sub-mode: call the exported symbol with a runtime `n`.
pub const SUB_DYN: u8 = 0;
/// Sub-mode: call the compile-time-`n` intrinsic wrapper.
pub const SUB_FIXED: u8 = 1;
/// Sub-mode (`memcpy` only): as [`SUB_DYN`], with the source pointer equal
/// to the destination (aborts for `n` above the inline threshold).
pub const SUB_SAME: u8 = 2;

/// The `n` of the `fixed_<n>` scenarios.
pub const FIXED_LENGTHS: [usize; 20] = [
    0, 1, 2, 3, 7, 8, 9, 31, 32, 33, 39, 40, 41, 47, 48, 79, 80, 81, 127, 128,
];

/// Lengths of the `eq_<n>`, `ne_first_<n>` and `ne_last_<n>` scenarios of
/// `memcmp` and `bcmp` (no `ne_*` at 0, where no byte can differ): both
/// sides of each 8-byte word boundary, `INLINE_MEMCMP_THRESHOLD` (32) and
/// its neighbours, and one length well above it.
pub const CMP_LENGTHS: [usize; 12] = [0, 1, 7, 8, 9, 15, 16, 17, 31, 32, 33, 128];

/// Whether `lengths` contains `n` (for the const threshold checks).
pub const fn contains(lengths: &[usize], n: usize) -> bool {
    let mut i = 0;
    while i < lengths.len() {
        if lengths[i] == n {
            return true;
        }
        i += 1;
    }
    false
}

/// Whether `lengths` contains `t - 1` (if `t > 0`), `t` and `t + 1`: the
/// dynamic scenarios straddle the inline threshold `t` on both sides.
pub const fn straddles(lengths: &[usize], t: usize) -> bool {
    (t == 0 || contains(lengths, t - 1)) && contains(lengths, t) && contains(lengths, t + 1)
}

#[cfg(target_arch = "bpf")]
pub use target::*;

#[cfg(target_arch = "bpf")]
mod target {
    use super::{MAX_N, MAX_OFFSET, SUB_DYN, SUB_FIXED};
    use crate::wire::{Reader, MODE_EXACT, MODE_SKIP};

    /// Maps a runtime `n` to the wrapper `$f::<n>` (as `$ty`), `None` if `n`
    /// is not one of `FIXED_LENGTHS`.
    macro_rules! fixed_case {
        ($n:expr, $f:ident, $ty:ty) => {
            match $n {
                0 => Some($f::<0> as $ty),
                1 => Some($f::<1> as $ty),
                2 => Some($f::<2> as $ty),
                3 => Some($f::<3> as $ty),
                7 => Some($f::<7> as $ty),
                8 => Some($f::<8> as $ty),
                9 => Some($f::<9> as $ty),
                31 => Some($f::<31> as $ty),
                32 => Some($f::<32> as $ty),
                33 => Some($f::<33> as $ty),
                39 => Some($f::<39> as $ty),
                40 => Some($f::<40> as $ty),
                41 => Some($f::<41> as $ty),
                47 => Some($f::<47> as $ty),
                48 => Some($f::<48> as $ty),
                79 => Some($f::<79> as $ty),
                80 => Some($f::<80> as $ty),
                81 => Some($f::<81> as $ty),
                127 => Some($f::<127> as $ty),
                128 => Some($f::<128> as $ty),
                _ => None,
            }
        };
    }
    pub(crate) use fixed_case;

    /// `[n][sub]`: `None` if `n > MAX_N` or `sub` is neither [`SUB_DYN`]
    /// nor [`SUB_FIXED`].
    #[inline(always)]
    pub fn header(r: &mut Reader) -> Option<(usize, u8)> {
        let n = usize::try_from(r.u64()?).ok().filter(|&n| n <= MAX_N)?;
        let sub = r.u8().filter(|&s| s == SUB_DYN || s == SUB_FIXED)?;
        Some((n, sub))
    }

    /// `[n][sub]`: `None` if `n > MAX_N` or `sub` is not in `subs`.
    #[inline(always)]
    pub fn header_in(r: &mut Reader, subs: &[u8]) -> Option<(usize, u8)> {
        let n = usize::try_from(r.u64()?).ok().filter(|&n| n <= MAX_N)?;
        let sub = r.u8().filter(|s| subs.contains(s))?;
        Some((n, sub))
    }

    /// The check of a memory scenario under `mode`: `ok()` under
    /// `MODE_EXACT`, nothing under `MODE_SKIP`; any other mode fails.
    #[inline(always)]
    pub fn verdict(mode: u8, ok: impl FnOnce() -> bool) -> bool {
        match mode {
            MODE_EXACT => ok(),
            MODE_SKIP => true,
            _ => false,
        }
    }

    const GUARD: u8 = 0xA5;
    const GUARD_LEN: usize = 8;
    const REGION: usize = MAX_N + MAX_OFFSET;
    const TOTAL: usize = GUARD_LEN + REGION + GUARD_LEN;

    /// A writable region of up to `MAX_N + MAX_OFFSET` bytes with guard bytes
    /// before and after it.
    #[repr(C, align(8))]
    pub struct Scratch([u8; TOTAL]);

    impl Scratch {
        /// Guard bytes everywhere, then `init` at the start of the region;
        /// `None` if `init` does not fit.
        #[inline(always)]
        pub fn new(init: &[u8]) -> Option<Self> {
            if init.len() > REGION {
                return None;
            }
            let mut s = Self([GUARD; TOTAL]);
            s.0[GUARD_LEN..GUARD_LEN + init.len()].copy_from_slice(init);
            Some(s)
        }

        /// The start of the region. All later accesses (including
        /// [`Scratch::check`]) go through this pointer's provenance.
        #[inline(always)]
        pub fn region(this: *mut Self) -> *mut u8 {
            unsafe { this.cast::<u8>().add(GUARD_LEN) }
        }

        /// The region starts with `expected` and every other byte is still a
        /// guard byte.
        ///
        /// # Safety
        /// `this` points to a live `Scratch`.
        #[inline(always)]
        pub unsafe fn check(this: *const Self, expected: &[u8]) -> bool {
            let all = unsafe { &(*this).0 };
            let len = expected.len();
            len <= REGION
                && all[GUARD_LEN..GUARD_LEN + len] == *expected
                && all[..GUARD_LEN].iter().all(|&b| b == GUARD)
                && all[GUARD_LEN + len..].iter().all(|&b| b == GUARD)
        }
    }
}

#[cfg(not(target_arch = "bpf"))]
pub use host::*;

#[cfg(not(target_arch = "bpf"))]
mod host {
    use super::{CMP_LENGTHS, FIXED_LENGTHS, MAX_N, SUB_DYN, SUB_FIXED};
    use crate::host::rng::Rng;

    /// A scenario name built at runtime (host tests only, so leaking is fine).
    pub fn name(s: String) -> &'static str {
        Box::leak(s.into_boxed_str())
    }

    /// Appends one 8-byte slot.
    pub fn slot(payload: &mut Vec<u8>, v: u64) {
        payload.extend_from_slice(&v.to_le_bytes());
    }

    /// Appends a byte buffer, zero-padded to the next slot boundary.
    pub fn buf(payload: &mut Vec<u8>, bytes: &[u8]) {
        payload.extend_from_slice(bytes);
        payload.resize(payload.len().next_multiple_of(crate::wire::SLOT), 0);
    }

    /// The `[n][sub]` slots, `sub` being [`SUB_FIXED`] or [`SUB_DYN`].
    pub fn header(n: usize, fixed: bool) -> Vec<u8> {
        header_sub(n, if fixed { SUB_FIXED } else { SUB_DYN })
    }

    /// The `[n][sub]` slots.
    pub fn header_sub(n: usize, sub: u8) -> Vec<u8> {
        let mut payload = Vec::new();
        slot(&mut payload, n as u64);
        slot(&mut payload, u64::from(sub));
        payload
    }

    /// Deterministic non-constant bytes for scenarios (`seed` varies them
    /// between buffers).
    pub fn pattern(n: usize, seed: u8) -> Vec<u8> {
        (0..n)
            .map(|i| (i as u8).wrapping_mul(37).wrapping_add(seed))
            .collect()
    }

    pub fn random_bytes(rng: &mut Rng, n: usize) -> Vec<u8> {
        (0..n).map(|_| rng.next_u64() as u8).collect()
    }

    /// A fuzz length and sub-mode: a quarter of the draws take the fixed path
    /// at one of `FIXED_LENGTHS`, the rest the dynamic path at `0..=MAX_N`.
    pub fn draw_n(rng: &mut Rng) -> (usize, bool) {
        if rng.below(4) == 0 {
            (
                FIXED_LENGTHS[rng.below(FIXED_LENGTHS.len() as u64) as usize],
                true,
            )
        } else {
            (rng.below(MAX_N as u64 + 1) as usize, false)
        }
    }

    /// The `memcmp`/`bcmp` scenarios: `eq_<n>`, `ne_first_<n>` (first byte
    /// differs, `a < b`), `ne_last_<n>` (last byte differs, `a > b`; neither
    /// `ne_*` at `n = 0`) and the equal `fixed_<n>`; `data(n, fixed, a, b)` builds the instruction data.
    pub fn cmp_scenarios(
        data: fn(usize, bool, &[u8], &[u8]) -> Vec<u8>,
    ) -> Vec<crate::host::Scenario> {
        let mut out = Vec::new();
        for n in CMP_LENGTHS {
            let a = pattern(n, 11);
            out.push((name(format!("eq_{n}")), data(n, false, &a, &a)));
            if n == 0 {
                continue;
            }
            let (mut lo, mut hi) = (a.clone(), a.clone());
            lo[0] = 0x10;
            hi[0] = 0x90;
            out.push((name(format!("ne_first_{n}")), data(n, false, &lo, &hi)));
            let (mut lo, mut hi) = (a.clone(), a);
            lo[n - 1] = 0x10;
            hi[n - 1] = 0x90;
            out.push((name(format!("ne_last_{n}")), data(n, false, &hi, &lo)));
        }
        for n in FIXED_LENGTHS {
            let a = pattern(n, 11);
            out.push((name(format!("fixed_{n}")), data(n, true, &a, &a)));
        }
        out.into_iter()
            .map(|(name, data)| crate::host::Scenario { name, data })
            .collect()
    }

    /// `memcmp`/`bcmp` fuzz inputs: random bytes, equal half of the time;
    /// otherwise one byte differs, and half of those also differ at a later
    /// byte (so only the first difference may decide the sign).
    pub fn cmp_fuzz(rng: &mut Rng, data: fn(usize, bool, &[u8], &[u8]) -> Vec<u8>) -> Vec<u8> {
        let (n, fixed) = draw_n(rng);
        let a = random_bytes(rng, n);
        let mut b = a.clone();
        if n > 0 && rng.bool() {
            let i = rng.below(n as u64) as usize;
            b[i] ^= 1 + rng.below(255) as u8;
            if i + 1 < n && rng.bool() {
                let j = i + 1 + rng.below((n - i - 1) as u64) as usize;
                b[j] ^= 1 + rng.below(255) as u8;
            }
        }
        data(n, fixed, &a, &b)
    }

    /// `memcmp`/`bcmp` payload: `[n][sub][a][b][expected]`, where `expected`
    /// is the host's `a.cmp(b)` as -1/0/1 in a slot (two's complement).
    pub fn cmp_payload(n: usize, fixed: bool, a: &[u8], b: &[u8]) -> Vec<u8> {
        let mut payload = header(n, fixed);
        buf(&mut payload, a);
        buf(&mut payload, b);
        slot(&mut payload, a.cmp(b) as i8 as i64 as u64);
        payload
    }

    /// The scenario names every memory module must produce besides its own
    /// dynamic ones: `fixed_<n>` for each of `FIXED_LENGTHS`, spelled out.
    #[cfg(test)]
    pub fn fixed_names() -> Vec<String> {
        [
            0, 1, 2, 3, 7, 8, 9, 31, 32, 33, 39, 40, 41, 47, 48, 79, 80, 81, 127, 128,
        ]
        .iter()
        .map(|n| format!("fixed_{n}"))
        .collect()
    }

    /// Sorted scenario names of `scenarios`, for the name tests.
    #[cfg(test)]
    pub fn names_of(scenarios: Vec<crate::host::Scenario>) -> Vec<String> {
        let mut v: Vec<String> = scenarios.into_iter().map(|s| s.name.to_string()).collect();
        v.sort();
        v
    }

    /// `prefix<n>` for each `n`, plus the fixed names, sorted.
    #[cfg(test)]
    pub fn expected_names(groups: &[(&str, &[usize])]) -> Vec<String> {
        let mut v = fixed_names();
        for (prefix, ns) in groups {
            v.extend(ns.iter().map(|n| format!("{prefix}{n}")));
        }
        v.sort();
        v
    }

    #[cfg(test)]
    mod tests {
        use super::*;

        #[test]
        fn cmp_names() {
            let names = names_of(cmp_scenarios(cmp_payload));
            let eq: &[usize] = &[0, 1, 7, 8, 9, 15, 16, 17, 31, 32, 33, 128];
            let ne = &eq[1..];
            assert_eq!(
                names,
                expected_names(&[("eq_", eq), ("ne_first_", ne), ("ne_last_", ne)])
            );
        }

        #[test]
        fn cmp_scenarios_differ_where_named() {
            for s in cmp_scenarios(cmp_payload) {
                // Slots: n, sub, then a and b padded; expected is the last slot.
                let n = u64::from_le_bytes(s.data[..8].try_into().unwrap()) as usize;
                let padded = n.next_multiple_of(8);
                let a = &s.data[16..16 + n];
                let b = &s.data[16 + padded..16 + padded + n];
                let sign = i64::from_le_bytes(s.data[s.data.len() - 8..].try_into().unwrap());
                let want = if s.name.starts_with("ne_first_") {
                    assert_ne!(a[0], b[0]);
                    -1
                } else if s.name.starts_with("ne_last_") {
                    assert_eq!(a[..n - 1], b[..n - 1]);
                    1
                } else {
                    0
                };
                assert_eq!(sign, want, "{}", s.name);
            }
        }

        #[test]
        fn payload_slots() {
            let mut p = Vec::new();
            buf(&mut p, &[1, 2, 3]);
            assert_eq!(p, [1, 2, 3, 0, 0, 0, 0, 0]);
            buf(&mut p, &[]);
            assert_eq!(p.len(), 8);
            assert_eq!(
                header(5, true),
                [5, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0]
            );
        }
    }
}
