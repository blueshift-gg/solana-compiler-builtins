//! Developer tasks, run as `cargo xtask <task>` from the repository root.
//! `cu-check` and `cu-diff`: see `cu.rs`; `proved-check`: see `proved.rs`;
//! `difftest`: see `difftest.rs` (its coverage target: `coverage.rs`);
//! `extract` and `cu-bounds`: see `extract.rs`; `proof-aid`: see `proof_aid.rs`.

mod coverage;
mod cu;
mod difftest;
mod elf;
mod extract;
mod generate;
mod git;
mod proof_aid;
mod proved;
mod vm;

use std::path::{Path, PathBuf};

const USAGE: &str = "usage: xtask cu-check <base-ref>
       xtask cu-diff [--markdown] <base-ref> [name...]
       xtask proved-check <base-ref>
       xtask difftest [--cases N] [--seed S] [--jobs J] [--builtins] [--fuzz F]
                      [--regressions] [--require-jit] [--sbpf-run PATH] [--so PATH]
       xtask extract [--verify] [--so PATH] [--out DIR] [--sbpf-check PATH]
       xtask cu-bounds [--cu-bound PATH]
       xtask proof-aid <cfg|states|worst> ...

cu-check: fail if a CU baseline (program-test/cu/*.txt) of the working tree is worse
  than at <base-ref>: a scenario's CU rose, a scenario is missing (renamed or removed),
  or a baseline file is missing. New scenarios and new files do not count.

cu-diff: per scenario of program-test/cu/<name>.txt (default: every file on either
  side), `name base head delta` against <base-ref> (`new` / `removed` where a side
  is absent), the per-file sum (an absent side counts as 0) and `sum (common)`,
  the sum over the scenarios present on both sides
  --markdown      only the new, removed and changed scenarios and each such file's
                  sums, as Markdown tables (\"No changes.\" if none)

proved-check: fail if a theorem listed in lean/proved.txt at <base-ref> is no longer
  listed in the working tree (compared by name; new entries do not count)

difftest:
  --cases N       generated cases (default 0 unless no other mode is given: 10000); with N > 0
                  the coverage sweep runs first, and the run fails unless the generated cases
                  cover every (opcode, edge class) pair of the target (see coverage.rs)
  --seed S        generator seed (default 1)
  --builtins      run every builtin scenario (+ memcpy's aborting calls, + F fuzz inputs, default 16) of the harness .so
  --regressions   run xtask/tests/regressions/**/*.json
  --sbpf-run PATH the model (default lean/.lake/build/bin/sbpf-run)
  --require-jit   fail unless the JIT was available and compared on every case
  --so PATH       the harness (default program-test/target/bpfel-unknown-none/release/libprogram_test.so)

extract: write lean/Builtins/Generated/{Program,Entries}.lean from the harness .so
  --verify          write nothing; fail if the generated files are stale, then run every
                    non-fixed scenario of every builtin from its entry in the model
                    (sbpf-check) and the reference VM, and compare
  --out DIR         output directory (default lean/Builtins/Generated)
  --sbpf-check PATH the model (default lean/.lake/build/bin/sbpf-check)
  --so PATH         as for difftest

cu-bounds: every builtin's spec CU bound (lean/CuBound.lean) against its CU on each
  non-fixed scenario, called directly in the model, and the program-test/cu baseline;
  fails if a CU exceeds its bound (see extract.rs, `cu_bounds`)
  --cu-bound PATH   the model with bounds (default lean/.lake/build/bin/cu-bound)

proof-aid: build and run `lake exe proof-aid` (lean/ProofAid.lean) from the repository
  root: CFG and cut points, concrete states for Worst.lean, worst-input search (see
  CONTRIBUTING.md, \"Repairing proofs after a bytecode change\"); `--diff REV` with a
  commit uses that commit's lean/Builtins/Generated/";

fn usage_exit(msg: &str) -> ! {
    eprintln!("{msg}\n{USAGE}");
    std::process::exit(2)
}

fn main() {
    let args: Vec<String> = std::env::args().skip(1).collect();
    let root = Path::new(env!("CARGO_MANIFEST_DIR"))
        .parent()
        .unwrap()
        .to_path_buf();
    match args.first().map(String::as_str) {
        Some("cu-check") => cu_check_main(&root, &args[1..]),
        Some("cu-diff") => cu_diff_main(&root, &args[1..]),
        Some("proved-check") => proved_check_main(&root, &args[1..]),
        Some("difftest") => difftest_main(&root, &args[1..]),
        Some("extract") => extract_main(&root, &args[1..]),
        Some("cu-bounds") => cu_bounds_main(&root, &args[1..]),
        Some("proof-aid") => match proof_aid::run(&root, &args[1..]) {
            Ok(code) => std::process::exit(code),
            Err(e) => {
                eprintln!("proof-aid: {e}");
                std::process::exit(2)
            }
        },
        _ => usage_exit("missing subcommand"),
    }
}

/// Exits with status 2 unless `base` names a commit.
fn require_commit(root: &Path, base: &str) {
    match git::is_commit(root, base) {
        Ok(true) => {}
        Ok(false) => {
            eprintln!("unknown base ref: {base}");
            std::process::exit(2)
        }
        Err(e) => {
            eprintln!("{e}");
            std::process::exit(2)
        }
    }
}

fn cu_check_main(root: &Path, args: &[String]) {
    let [base] = args else {
        usage_exit("cu-check takes one argument, the base ref")
    };
    require_commit(root, base);
    match cu::check_main(root, base) {
        Ok(true) => {}
        Ok(false) => std::process::exit(1),
        Err(e) => {
            eprintln!("cu-check: {e}");
            std::process::exit(2)
        }
    }
}

fn proved_check_main(root: &Path, args: &[String]) {
    let [base] = args else {
        usage_exit("proved-check takes one argument, the base ref")
    };
    require_commit(root, base);
    match proved::check_main(root, base) {
        Ok(true) => {}
        Ok(false) => std::process::exit(1),
        Err(e) => {
            eprintln!("proved-check: {e}");
            std::process::exit(2)
        }
    }
}

fn cu_diff_main(root: &Path, args: &[String]) {
    let markdown = args.iter().any(|a| a == "--markdown");
    let mut rest = args.iter().filter(|a| *a != "--markdown").cloned();
    let Some(base) = rest.next() else {
        usage_exit("cu-diff needs a base ref")
    };
    let names: Vec<String> = rest.collect();
    if let Some(a) = names.iter().find(|a| a.starts_with('-')) {
        usage_exit(&format!("unknown argument {a}"));
    }
    require_commit(root, &base);
    match cu::diff_main(root, &base, &names) {
        Ok(diffs) if markdown => print!("{}", cu::render_markdown(&base, &diffs)),
        Ok(diffs) => print!("{}", cu::render_text(&diffs)),
        Err(e) => {
            eprintln!("cu-diff: {e}");
            std::process::exit(2)
        }
    }
}

fn default_so(root: &Path) -> PathBuf {
    root.join("program-test/target/bpfel-unknown-none/release/libprogram_test.so")
}

fn extract_main(root: &Path, args: &[String]) {
    let mut verify = false;
    let mut so = default_so(root);
    let mut out = root.join("lean/Builtins/Generated");
    let mut sbpf_check = root.join("lean/.lake/build/bin/sbpf-check");
    let mut it = args.iter();
    while let Some(a) = it.next() {
        let mut val = || {
            it.next()
                .cloned()
                .unwrap_or_else(|| usage_exit(&format!("{a} needs a value")))
        };
        match a.as_str() {
            "--verify" => verify = true,
            "--so" => so = PathBuf::from(val()),
            "--out" => out = PathBuf::from(val()),
            "--sbpf-check" => sbpf_check = PathBuf::from(val()),
            _ => usage_exit(&format!("unknown argument {a}")),
        }
    }
    let ok = if verify {
        extract::verify(&so, &out, &sbpf_check)
    } else {
        extract::extract(&so, &out)
    };
    if let Err(e) = ok {
        eprintln!("extract: FAILED\n{e}");
        std::process::exit(1);
    }
}

fn cu_bounds_main(root: &Path, args: &[String]) {
    let mut exe = root.join("lean/.lake/build/bin/cu-bound");
    let mut it = args.iter();
    while let Some(a) = it.next() {
        match a.as_str() {
            "--cu-bound" => {
                exe = PathBuf::from(
                    it.next()
                        .unwrap_or_else(|| usage_exit("--cu-bound needs a value")),
                )
            }
            _ => usage_exit(&format!("unknown argument {a}")),
        }
    }
    if let Err(e) = extract::cu_bounds(
        &root.join("program-test/cu"),
        &root.join("lean/proved.txt"),
        &exe,
    ) {
        eprintln!("cu-bounds: FAILED\n{e}");
        std::process::exit(1);
    }
}

fn difftest_main(root: &Path, args: &[String]) {
    let mut cases: Option<u64> = None;
    let mut seed = 1u64;
    let mut jobs = std::thread::available_parallelism().map_or(4, |n| n.get());
    let mut builtins = false;
    let mut regressions = false;
    let mut require_jit = false;
    let mut fuzz = 16usize;
    let mut sbpf_run = root.join("lean/.lake/build/bin/sbpf-run");
    let mut so = default_so(root);
    let mut it = args.iter();
    while let Some(a) = it.next() {
        let mut val = || {
            it.next()
                .cloned()
                .unwrap_or_else(|| usage_exit(&format!("{a} needs a value")))
        };
        match a.as_str() {
            "--cases" => cases = Some(val().parse().expect("--cases")),
            "--seed" => seed = val().parse().expect("--seed"),
            "--jobs" => jobs = val().parse().expect("--jobs"),
            "--fuzz" => fuzz = val().parse().expect("--fuzz"),
            "--builtins" => builtins = true,
            "--regressions" => regressions = true,
            "--require-jit" => require_jit = true,
            "--sbpf-run" => sbpf_run = PathBuf::from(val()),
            "--so" => so = PathBuf::from(val()),
            _ => usage_exit(&format!("unknown argument {a}")),
        }
    }
    let cases = cases.unwrap_or(if builtins || regressions { 0 } else { 10_000 });
    let failures = root.join("xtask/target/difftest-failures");
    println!(
        "reference: solana-sbpf 0.23.0 interpreter{}",
        if cfg!(target_arch = "x86_64") {
            " + JIT"
        } else {
            " (no JIT on this host)"
        }
    );
    let mut ok = true;
    match coverage::check_opcode_set(root, &vm::loaders()) {
        Ok(n) => println!(
            "opcode set: {n} opcodes; lean/Sbpf/Isa.lean, the coverage target and the v3 verifier agree"
        ),
        Err(e) => {
            println!("opcode set: MISMATCH\n  {}", e.replace('\n', "\n  "));
            ok = false;
        }
    }
    if regressions {
        let s = difftest::regressions(&sbpf_run, &root.join("xtask/tests/regressions"));
        ok &= s.report("regressions");
    }
    if cases > 0 {
        let t = std::time::Instant::now();
        let s = difftest::random(&sbpf_run, cases, seed, jobs);
        ok &= s.report(&format!(
            "generated (seed {seed}, {} sweep + {cases} random, {:.1?})",
            coverage::sweep_len(),
            t.elapsed()
        ));
        s.save_failures(&failures);
        // The coverage gate: every target pair, from agreeing cases.
        let gate = coverage::report("  coverage gate", &s.coverage);
        println!("{gate}");
        if !coverage::missing(&s.coverage).is_empty() {
            ok = false;
        }
    }
    if builtins {
        let (s, base_ok) = difftest::builtins(&sbpf_run, &so, &root.join("program-test/cu"), fuzz);
        ok &= s.report("builtins") && base_ok;
        s.save_failures(&failures);
    }
    let jit_runs = difftest::JIT_RUNS.load(std::sync::atomic::Ordering::Relaxed);
    println!("JIT runs compared: {jit_runs}");
    if require_jit && (!cfg!(target_arch = "x86_64") || jit_runs == 0) {
        println!("--require-jit: the JIT was not compared (needs an x86_64 host)");
        ok = false;
    }
    if !ok {
        println!("difftest: FAILED");
        std::process::exit(1);
    }
    println!("difftest: OK");
}
