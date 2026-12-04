//! Per-builtin compute-unit baselines.
//!
//! Runs every scenario of every registered builtin (plus the `_harness`
//! calibration) in Mollusk and compares the CUs the program measured around
//! the builtin call (its return data) with `cu/<name>.txt`.
//! `CU_BLESS=1` rewrites the baselines instead of checking them.
//!
//! The measured CU includes a fixed spill/reload overhead per signature, so
//! compare baselines within one builtin, not across builtins with different
//! signatures.

use std::{fmt::Write as _, fs, path::PathBuf};

use mollusk_svm::{result::InstructionResult, Mollusk};
use program_test::{
    host::{encode, Builtin, HARNESS},
    registry::BUILTINS,
    wire::MODE_EXACT,
};
use solana_instruction::Instruction;

const PROGRAM: &str = "target/bpfel-unknown-none/release/libprogram_test";

const PROGRAM_ID: [u8; 32] = [2; 32];

fn mollusk() -> Mollusk {
    Mollusk::new(&PROGRAM_ID.into(), PROGRAM)
}

fn execute(m: &Mollusk, data: Vec<u8>) -> InstructionResult {
    m.process_instruction(
        &Instruction {
            program_id: PROGRAM_ID.into(),
            accounts: vec![],
            data,
        },
        &[],
    )
}

fn hex(data: &[u8]) -> String {
    data.iter().fold(String::new(), |mut s, b| {
        let _ = write!(s, "{b:02x}");
        s
    })
}

/// The builtin's own CU, as reported by the program in its return data (see
/// `builtins::measure`): independent of decoding, dispatch and registry size.
fn measured_cu(result: &InstructionResult) -> u64 {
    let bytes: [u8; 8] = result
        .return_data
        .as_slice()
        .try_into()
        .unwrap_or_else(|_| {
            panic!(
                "expected 8 bytes of return data, got {:?}",
                result.return_data
            )
        });
    u64::from_le_bytes(bytes)
}

/// Measures every scenario of `builtin`, returning sorted `name cu` lines.
fn measure(m: &Mollusk, builtin: &Builtin) -> Vec<(String, u64)> {
    let mut rows: Vec<(String, u64)> = (builtin.scenarios)()
        .into_iter()
        .map(|s| {
            let result = execute(m, s.data.clone());
            assert!(
                result.program_result.is_ok(),
                "{}/{} failed: {:?}\ndata: {}",
                builtin.name,
                s.name,
                result.program_result,
                hex(&s.data)
            );
            (s.name.to_string(), measured_cu(&result))
        })
        .collect();
    rows.sort();
    let mut names: Vec<&str> = rows.iter().map(|(n, _)| n.as_str()).collect();
    names.dedup();
    assert_eq!(
        names.len(),
        rows.len(),
        "{}: duplicate scenario names",
        builtin.name
    );
    rows
}

fn render(rows: &[(String, u64)]) -> String {
    rows.iter().map(|(n, cu)| format!("{n} {cu}\n")).collect()
}

fn parse(text: &str) -> Vec<(String, u64)> {
    text.lines()
        .filter(|l| !l.trim().is_empty())
        .map(|l| {
            let (n, cu) = l
                .rsplit_once(' ')
                .unwrap_or_else(|| panic!("bad baseline line: {l:?}"));
            (
                n.to_string(),
                cu.parse()
                    .unwrap_or_else(|_| panic!("bad baseline line: {l:?}")),
            )
        })
        .collect()
}

/// A `scenario  baseline → measured (±delta)` table covering every name in either list.
fn delta_table(baseline: &[(String, u64)], measured: &[(String, u64)]) -> String {
    let mut names: Vec<&str> = baseline
        .iter()
        .chain(measured)
        .map(|(n, _)| n.as_str())
        .collect();
    names.sort();
    names.dedup();
    let get =
        |rows: &[(String, u64)], n: &str| rows.iter().find(|(m, _)| m == n).map(|(_, cu)| *cu);
    let width = names.iter().map(|n| n.len()).max().unwrap_or(0);
    let mut out = String::new();
    for n in names {
        let (b, m) = (get(baseline, n), get(measured, n));
        let fmt = |v: Option<u64>| v.map_or("-".to_string(), |v| v.to_string());
        let delta = match (b, m) {
            (Some(b), Some(m)) if b == m => "(=)".to_string(),
            (Some(b), Some(m)) => format!("({:+})", m as i64 - b as i64),
            (None, Some(_)) => "(new)".to_string(),
            (Some(_), None) => "(removed)".to_string(),
            (None, None) => unreachable!(),
        };
        let _ = writeln!(out, "{n:<width$}  {} → {} {delta}", fmt(b), fmt(m));
    }
    out
}

#[test]
fn cu_baselines() {
    let m = mollusk();
    let bless = std::env::var("CU_BLESS").is_ok_and(|v| v == "1");
    let dir = PathBuf::from("cu");
    let mut failures = String::new();

    for builtin in BUILTINS.iter().chain(std::iter::once(&HARNESS)) {
        let measured = measure(&m, builtin);
        let path = dir.join(format!("{}.txt", builtin.name));
        if bless {
            fs::create_dir_all(&dir).unwrap();
            fs::write(&path, render(&measured)).unwrap();
            continue;
        }
        let baseline = match fs::read_to_string(&path) {
            Ok(text) => parse(&text),
            Err(e) => {
                let _ = writeln!(
                    failures,
                    "{}: cannot read {} ({e}); run `make cu-bless`\n{}",
                    builtin.name,
                    path.display(),
                    delta_table(&[], &measured)
                );
                continue;
            }
        };
        if baseline != measured {
            let _ = writeln!(
                failures,
                "{} ({}):\n{}",
                builtin.name,
                path.display(),
                delta_table(&baseline, &measured)
            );
        }
    }

    // Baselines with no registered builtin: stale after a rename or removal.
    let known: Vec<&str> = BUILTINS
        .iter()
        .chain(std::iter::once(&HARNESS))
        .map(|b| b.name)
        .collect();
    for entry in fs::read_dir(&dir).unwrap() {
        let path = entry.unwrap().path();
        let Some(stem) = path
            .extension()
            .is_some_and(|e| e == "txt")
            .then(|| path.file_stem())
            .flatten()
            .and_then(|s| s.to_str())
        else {
            continue;
        };
        if known.contains(&stem) {
            continue;
        }
        if bless {
            fs::remove_file(&path).unwrap();
        } else {
            let _ = writeln!(
                failures,
                "{}: no registered builtin `{stem}` (stale baseline)\n",
                path.display()
            );
        }
    }

    assert!(
        failures.is_empty(),
        "CU baselines differ (run `make cu-bless` to accept):\n\n{failures}"
    );
}

/// A valid multi3 payload (`[a][b][expected]`, two slots each).
fn multi3_data() -> Vec<u8> {
    let builtin = BUILTINS.iter().find(|b| b.name == "multi3").unwrap();
    (builtin.scenarios)().swap_remove(0).data
}

/// `_harness` measures nothing between the two compute-meter reads, so with
/// the right `CALIBRATION` it reports exactly 0.
#[test]
fn harness_calibration_is_zero() {
    let m = mollusk();
    for s in (HARNESS.scenarios)() {
        let result = execute(&m, s.data);
        assert!(result.program_result.is_ok());
        assert_eq!(measured_cu(&result), 0, "CALIBRATION is off");
    }
}

#[test]
fn wrong_expected_fails() {
    let m = mollusk();
    let mut data = multi3_data();
    assert!(execute(&m, data.clone()).program_result.is_ok());
    let low = data.len() - 16;
    data[low] ^= 1;
    assert!(!execute(&m, data).program_result.is_ok());
}

#[test]
fn trailing_bytes_fail() {
    let m = mollusk();
    let mut data = multi3_data();
    assert!(execute(&m, data.clone()).program_result.is_ok());
    data.extend_from_slice(&[0; 8]);
    assert!(!execute(&m, data).program_result.is_ok());
}

#[test]
fn truncated_payload_fails() {
    let m = mollusk();
    let result = execute(&m, encode("multi3", MODE_EXACT, &[0u8; 5]));
    assert!(!result.program_result.is_ok());
}

fn scenario(builtin: &str, name: &str) -> Vec<u8> {
    let builtin = BUILTINS.iter().find(|b| b.name == builtin).unwrap();
    (builtin.scenarios)()
        .into_iter()
        .find(|s| s.name == name)
        .unwrap()
        .data
}

/// Header is `[id][mode][pad]`; the expected result is the last slot.
fn set_expected(data: &mut [u8], bits: u64) {
    let n = data.len();
    data[n - 8..].copy_from_slice(&bits.to_le_bytes());
}

#[test]
fn nan_mode_matches_any_nan_only() {
    let m = mollusk();
    // inf + -inf is a NaN: MODE_NAN accepts any NaN as the expected bits...
    let mut data = scenario("adddf3", "vec_06");
    assert_eq!(data[8], program_test::wire::MODE_NAN);
    assert!(execute(&m, data.clone()).program_result.is_ok());
    set_expected(&mut data, 0xFFF8_0000_0000_0123);
    assert!(execute(&m, data.clone()).program_result.is_ok());
    // ...but MODE_EXACT compares the bits...
    data[8] = MODE_EXACT;
    assert!(!execute(&m, data).program_result.is_ok());
    // ...and a number is not a NaN.
    let mut data = scenario("adddf3", "normal");
    data[8] = program_test::wire::MODE_NAN;
    assert!(!execute(&m, data).program_result.is_ok());
}

#[test]
fn float_sign_of_zero_is_checked() {
    let m = mollusk();
    let mut data = scenario("adddf3", "vec_07"); // 0.0 + -0.0 = +0.0
    assert!(execute(&m, data.clone()).program_result.is_ok());
    set_expected(&mut data, 1 << 63);
    assert!(!execute(&m, data).program_result.is_ok());
}

/// `n` above 256 (or a memmove offset beyond ±8) fails cleanly, even with
/// well-formed buffers of that size.
#[test]
fn mem_oversize_fails() {
    use program_test::builtins::{memcmp, memcpy, memmove, memset};
    let m = mollusk();
    let ok = |data: Vec<u8>| execute(&m, data).program_result.is_ok();
    for n in [256, 257] {
        let a = vec![7u8; n];
        let b = vec![9u8; n];
        let fits = n <= 256;
        assert_eq!(ok(memcpy::data(false, &a, &b)), fits, "memcpy {n}");
        assert_eq!(ok(memset::data(false, 1, &a)), fits, "memset {n}");
        assert_eq!(ok(memcmp::data(n, false, &a, &b)), fits, "memcmp {n}");
        assert_eq!(
            ok(memmove::data(false, n, 1, &vec![3u8; n + 1])),
            fits,
            "memmove {n}"
        );
    }
    assert!(ok(memmove::data(false, 4, -8, &[1u8; 12])));
    assert!(!ok(memmove::data(false, 4, -9, &[1u8; 13])));
    assert!(!ok(memmove::data(false, 4, 9, &[1u8; 13])));
    // A fixed scenario at a length without a compiled wrapper.
    assert!(!ok(memcpy::data(true, &[1u8; 4], &[2u8; 4])));
    // An unknown sub-mode (the slot after `n`; 0 is dyn, 1 is fixed, 2 is
    // memcpy's same-pointer).
    let mut data = scenario("memcpy", "dyn_33");
    assert!(ok(data.clone()));
    data[24..32].copy_from_slice(&3u64.to_le_bytes());
    assert!(!ok(data));
}

/// `memcpy` with `dst == src` above the inline threshold aborts in
/// `sol_memcpy_` with "Overlapping copy" (`memcpy` requires non-overlapping
/// ranges), and nowhere else: the same calls with disjoint buffers succeed.
#[test]
fn memcpy_same_ptr_aborts() {
    use program_test::builtins::memcpy;
    use solana_instruction::error::InstructionError;
    use solana_svm_log_collector::LogCollector;
    let mut m = mollusk();
    for s in memcpy::faults() {
        let logs = LogCollector::new_ref();
        m.logger = Some(logs.clone());
        let result = execute(&m, s.data);
        assert_eq!(
            result.raw_result,
            Err(InstructionError::ProgramFailedToComplete),
            "memcpy/{}",
            s.name
        );
        let logs = logs.borrow();
        assert!(
            logs.get_recorded_content()
                .iter()
                .any(|l| l.contains("Overlapping copy")),
            "memcpy/{}: no \"Overlapping copy\" in {:?}",
            s.name,
            logs.get_recorded_content()
        );
        let n: usize = s.name["same_ptr_".len()..].parse().unwrap();
        let data = memcpy::data(false, &vec![1u8; n], &vec![2u8; n]);
        assert!(execute(&m, data).program_result.is_ok(), "memcpy dyn {n}");
    }
}

/// A wrong expected buffer or sign fails the memory builtins.
#[test]
fn mem_wrong_expected_fails() {
    let m = mollusk();
    for (builtin, name) in [
        ("memcpy", "dyn_33"),
        ("memcpy", "fixed_33"),
        ("memset", "dyn_33"),
        ("memset", "fixed_33"),
        ("memmove", "bwd_32"),
        ("memmove", "fixed_33"),
    ] {
        let mut data = scenario(builtin, name);
        assert!(execute(&m, data.clone()).program_result.is_ok());
        // The expected buffer is the last one; flip its first byte.
        let n = u64::from_le_bytes(data[16..24].try_into().unwrap()) as usize;
        let len = if builtin == "memmove" { n + 1 } else { n };
        let at = data.len() - len.next_multiple_of(8);
        data[at] ^= 1;
        assert!(
            !execute(&m, data).program_result.is_ok(),
            "{builtin}/{name}"
        );
    }
    for (builtin, name) in [
        ("memcmp", "eq_33"),
        ("memcmp", "ne_first_8"),
        ("memcmp", "ne_last_33"),
        ("memcmp", "fixed_33"),
        ("bcmp", "eq_33"),
        ("bcmp", "ne_last_33"),
        ("bcmp", "fixed_33"),
    ] {
        let mut data = scenario(builtin, name);
        assert!(execute(&m, data.clone()).program_result.is_ok());
        let sign = i64::from_le_bytes(data[data.len() - 8..].try_into().unwrap());
        // memcmp: any other sign; bcmp: flip equal/unequal.
        let wrong: i64 = if sign == 0 {
            1
        } else if builtin == "memcmp" {
            -sign
        } else {
            0
        };
        set_expected(&mut data, wrong as u64);
        assert!(
            !execute(&m, data).program_result.is_ok(),
            "{builtin}/{name}"
        );
    }
}

/// `memmove` between disjoint parts of the buffer, in both directions, at
/// the inline-threshold lengths (the former mem_bench non-overlap check).
#[test]
fn memmove_disjoint() {
    use program_test::builtins::memmove;
    let m = mollusk();
    for n in [1, 2, 3, 8] {
        for offset in [-8i64, 8] {
            let init: Vec<u8> = (0..n as u8 + 8).map(|i| i.wrapping_mul(29) + 1).collect();
            let data = memmove::data(false, n, offset, &init);
            assert!(
                execute(&m, data).program_result.is_ok(),
                "n {n} offset {offset}"
            );
        }
    }
}
