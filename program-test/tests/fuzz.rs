//! Differential fuzzing: each builtin's `fuzz()` produces instruction data whose
//! expected result was computed on the host; the program checks it on-chain.
//!
//! `FUZZ_ITERS` (default 256) iterations per builtin. Each builtin draws from
//! its own generator seeded with `base ^ wire::id(name)`, so adding a builtin
//! or changing one's draws leaves the others' inputs unchanged. The base seed
//! is `FUZZ_SEED` from the environment (hex with `0x`, or decimal) or else
//! [`program_test::host::FUZZ_SEED`]. A failure prints both seeds.
//! `FUZZ_ONLY=<name>[,<name>]` restricts the run to those builtins and fails
//! on an unknown name or an empty list.

use std::fmt::Write as _;

use mollusk_svm::Mollusk;
use program_test::{
    host::{rng::Rng, FUZZ_SEED},
    registry::BUILTINS,
    wire,
};
use solana_instruction::Instruction;

fn hex(data: &[u8]) -> String {
    data.iter().fold(String::new(), |mut s, b| {
        let _ = write!(s, "{b:02x}");
        s
    })
}

/// `FUZZ_SEED` from the environment (`0x…` hex or decimal), else the default.
fn base_seed() -> u64 {
    let Ok(v) = std::env::var("FUZZ_SEED") else {
        return FUZZ_SEED;
    };
    let v = v.trim().replace('_', "");
    let parsed = match v.strip_prefix("0x").or_else(|| v.strip_prefix("0X")) {
        Some(h) => u64::from_str_radix(h, 16),
        None => v.parse(),
    };
    parsed.unwrap_or_else(|_| panic!("FUZZ_SEED must be 0x-prefixed hex or decimal, got {v:?}"))
}

#[test]
fn fuzz_all() {
    let iters: usize = std::env::var("FUZZ_ITERS")
        .ok()
        .map(|v| v.parse().expect("FUZZ_ITERS must be a number"))
        .unwrap_or(256);
    let base = base_seed();
    println!("fuzz: {iters} iterations per builtin, FUZZ_SEED={base:#018x}");
    let program_id = [2u8; 32].into();
    let m = Mollusk::new(
        &program_id,
        "target/bpfel-unknown-none/release/libprogram_test",
    );

    let only: Option<Vec<String>> = std::env::var("FUZZ_ONLY").ok().map(|v| {
        v.split(',')
            .map(|n| n.trim().to_string())
            .filter(|n| !n.is_empty())
            .collect()
    });
    if let Some(names) = &only {
        assert!(!names.is_empty(), "FUZZ_ONLY: no builtin names given");
        for n in names {
            assert!(
                BUILTINS.iter().any(|b| b.name == n),
                "FUZZ_ONLY: unknown builtin {n:?}"
            );
        }
        println!("fuzz: only {names:?}");
    }

    for builtin in BUILTINS {
        if only
            .as_ref()
            .is_some_and(|names| !names.iter().any(|n| n == builtin.name))
        {
            continue;
        }
        let seed = base ^ wire::id(builtin.name);
        let mut rng = Rng::new(seed);
        for i in 0..iters {
            let data = (builtin.fuzz)(&mut rng);
            let result = m.process_instruction(
                &Instruction {
                    program_id,
                    accounts: vec![],
                    data: data.clone(),
                },
                &[],
            );
            assert!(
                result.program_result.is_ok(),
                "fuzz {} iteration {i} failed: {:?}\n\
                 FUZZ_SEED={base:#018x} (this builtin's seed {seed:#018x})\n\
                 data: {}",
                builtin.name,
                result.program_result,
                hex(&data)
            );
        }
    }
}
