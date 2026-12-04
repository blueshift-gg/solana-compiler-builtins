//! Instruction-data wire format shared by the program and the host harness.
//!
//! Everything is little-endian and 8-byte aligned, so the program decodes with
//! aligned word loads (`ldxdw`) instead of byte-by-byte unaligned reads:
//!
//! ```text
//! offset 0   id: u64          FNV-1a 64 of the builtin's module name (`id`)
//! offset 8   mode: u8         MODE_EXACT / MODE_NAN / MODE_SKIP
//! offset 9   7 zero bytes     padding
//! offset 16  payload…         builtin-specific; 8-aligned (data starts at input+16)
//! ```
//!
//! Payload rules (later builtins write their layouts against these):
//! - every scalar field occupies whole 8-byte slots: `u64`/`f64` one slot,
//!   `u128`/`i128` two slots (low word first, i.e. plain 16-byte LE);
//! - narrower values (bool, i8, u8, u16 lengths, …) are widened to a `u64` slot;
//! - byte buffers come after all scalars and start on a slot boundary; a
//!   buffer is padded up to the next slot boundary when read with
//!   [`Reader::bytes`];
//! - inputs come first, then the host-computed expected result.

/// Compare the result bit-exactly with the expected value.
pub const MODE_EXACT: u8 = 0;
/// The expected result is a NaN: any NaN matches.
pub const MODE_NAN: u8 = 1;
/// Run the builtin but do not check its result.
pub const MODE_SKIP: u8 = 2;

/// Size of the `[id][mode][pad]` header; the payload starts here.
pub const HEADER_LEN: usize = 16;
/// Size of one payload slot.
pub const SLOT: usize = 8;

/// FNV-1a 64 of `name`: the registry id of the builtin module `name`.
pub const fn id(name: &str) -> u64 {
    let bytes = name.as_bytes();
    let mut hash = 0xcbf2_9ce4_8422_2325u64;
    let mut i = 0;
    while i < bytes.len() {
        hash ^= bytes[i] as u64;
        hash = hash.wrapping_mul(0x0000_0100_0000_01b3);
        i += 1;
    }
    hash
}

/// Little-endian slot reader over an 8-aligned payload; every read returns
/// `None` when the remaining input is too short.
///
/// Invariant: `buf` starts 8-aligned. Every read consumes a multiple of
/// [`SLOT`] bytes (or the rest of the buffer), so it stays aligned.
pub struct Reader<'a> {
    buf: &'a [u8],
}

impl<'a> Reader<'a> {
    /// `None` if `buf` is not 8-aligned.
    pub fn new(buf: &'a [u8]) -> Option<Self> {
        if buf.as_ptr().align_offset(SLOT) == 0 {
            Some(Self { buf })
        } else {
            None
        }
    }

    /// # Safety
    /// `buf.as_ptr()` must be 8-aligned.
    pub const unsafe fn new_unchecked(buf: &'a [u8]) -> Self {
        Self { buf }
    }

    /// The bytes not yet consumed.
    pub const fn remaining(&self) -> &'a [u8] {
        self.buf
    }

    /// `n` bytes; then skips the padding up to the next slot boundary (or to
    /// the end of the buffer, whichever comes first).
    pub fn bytes(&mut self, n: usize) -> Option<&'a [u8]> {
        if self.buf.len() < n {
            return None;
        }
        let head = &self.buf[..n];
        let skip = n.next_multiple_of(SLOT).min(self.buf.len());
        self.buf = &self.buf[skip..];
        Some(head)
    }

    /// One slot as a `u64`.
    pub fn u64(&mut self) -> Option<u64> {
        if self.buf.len() < SLOT {
            return None;
        }
        // SAFETY: at least 8 bytes remain and `buf` is 8-aligned (invariant).
        let v = unsafe { core::ptr::read(self.buf.as_ptr().cast::<u64>()) };
        self.buf = &self.buf[SLOT..];
        Some(u64::from_le(v))
    }

    /// One slot holding a widened `u8`; `None` if the slot exceeds `u8::MAX`.
    pub fn u8(&mut self) -> Option<u8> {
        self.u64().and_then(|v| u8::try_from(v).ok())
    }

    /// Two slots, low word first.
    pub fn u128(&mut self) -> Option<u128> {
        if self.buf.len() < 2 * SLOT {
            return None;
        }
        let lo = self.u64()?;
        let hi = self.u64()?;
        Some((hi as u128) << 64 | lo as u128)
    }

    /// One slot holding the `f64` bits.
    pub fn f64(&mut self) -> Option<f64> {
        self.u64().map(f64::from_bits)
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn fnv1a_vectors() {
        assert_eq!(id(""), 0xcbf2_9ce4_8422_2325);
        assert_eq!(id("a"), 0xaf63_dc4c_8601_ec8c);
        assert_ne!(id("multi3"), id("_harness"));
    }

    fn aligned(bytes: &[u8]) -> Vec<u64> {
        let mut words = vec![0u64; bytes.len().div_ceil(8)];
        for (i, b) in bytes.iter().enumerate() {
            words[i / 8] |= (*b as u64) << (8 * (i % 8));
        }
        words
    }

    fn as_bytes(words: &[u64], len: usize) -> &[u8] {
        unsafe { core::slice::from_raw_parts(words.as_ptr().cast(), len) }
    }

    #[test]
    fn reader_slots_and_short() {
        let mut raw = Vec::new();
        raw.extend_from_slice(&7u64.to_le_bytes());
        raw.extend_from_slice(&0x1122_3344_5566_7788_99aa_bbcc_ddee_ff00u128.to_le_bytes());
        raw.extend_from_slice(&1.5f64.to_le_bytes());
        raw.extend_from_slice(&[1, 2, 3]);
        let words = aligned(&raw);
        let mut r = Reader::new(as_bytes(&words, raw.len())).unwrap();
        assert_eq!(r.u8(), Some(7));
        assert_eq!(r.u128(), Some(0x1122_3344_5566_7788_99aa_bbcc_ddee_ff00));
        assert_eq!(r.f64(), Some(1.5));
        assert_eq!(r.u64(), None);
        assert_eq!(r.bytes(3), Some(&[1u8, 2, 3][..]));
        assert_eq!(r.remaining(), &[] as &[u8]);
        assert_eq!(r.u8(), None);
    }

    #[test]
    fn reader_rejects_misaligned_and_wide_u8() {
        let words = aligned(&[0; 24]);
        assert!(Reader::new(&as_bytes(&words, 24)[1..]).is_none());
        let words = aligned(&256u64.to_le_bytes());
        assert_eq!(Reader::new(as_bytes(&words, 8)).unwrap().u8(), None);
    }

    #[test]
    fn bytes_pads_to_slot() {
        let words = aligned(&[1, 2, 3, 0, 0, 0, 0, 0, 9, 0, 0, 0, 0, 0, 0, 0]);
        let mut r = Reader::new(as_bytes(&words, 16)).unwrap();
        assert_eq!(r.bytes(3), Some(&[1u8, 2, 3][..]));
        assert_eq!(r.u64(), Some(9));
    }
}
