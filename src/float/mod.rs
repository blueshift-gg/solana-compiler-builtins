//! The f64 builtins. This module is bpf-only (see `lib.rs`), but its files
//! carry no `cfg` of their own: `program-test/tests/float_model.rs` includes
//! them on the host with `#[path]` and sweeps them against the host's native
//! operations. Only `no_mangle` is bpf-gated, so the host copies do not clash
//! with the host's own `compiler-builtins` symbols.

mod adddf3;
mod cmp;
mod common;
mod divdf3;
mod eqdf2;
mod fixunsdfdi;
mod floatundidf;
mod gedf2;
mod gtdf2;
mod ledf2;
mod ltdf2;
mod muldf3;
mod nedf2;
mod negdf2;
mod subdf3;
mod unorddf2;
