//! The builtins mode of `xtask difftest`: every scenario (and fuzz inputs) of
//! every builtin in the harness `.so`, run from the program entry in the Lean
//! model (`sbpf-run`) and in the reference VM, compared like any other case
//! (`sbpf_lean_conformance::difftest`, in the sbpf-lean dependency, which also
//! has the generic modes: regressions and generated cases). The reference must
//! also reproduce each scenario's CU baseline (program-test/cu).

use std::{collections::BTreeMap, path::Path};

use sbpf_lean_conformance::{
    difftest::{check, reference, Case, Model, Prog, Stats},
    elf, generate,
    vm::{self, RegionSpec},
};
use solana_sbpf::ebpf::{MM_HEAP_START, MM_INPUT_START, MM_STACK_START};

use crate::extract;

/// The standard 0-account invocation of the harness with instruction `data`
/// (sbpf-lean docs/sbpf-v3-semantics.md §4, §8.2 item 12): stack, heap, serialized input; `r1`, `r2`, `r10`.
pub fn harness_case(name: String, entry: u64, data: &[u8]) -> Case {
    let (input, r2) = vm::serialize_input(data);
    let mut regions = vec![
        RegionSpec {
            vaddr: MM_STACK_START,
            len: 64 * 4096,
            writable: true,
            data: vec![],
        },
        RegionSpec {
            vaddr: MM_HEAP_START,
            len: 32 * 1024,
            writable: true,
            data: vec![],
        },
    ];
    regions.extend(input);
    let mut regs = [0u64; 11];
    regs[1] = MM_INPUT_START;
    regs[2] = r2;
    regs[10] = generate::STACK_TOP_FRAME;
    Case {
        name,
        note: String::new(),
        text: vec![],
        rodata: vec![],
        entry,
        cu: 1_400_000,
        regs,
        regions,
        full_mem: false,
        env: Default::default(),
    }
}

/// Baseline CU of each scenario from program-test/cu/<name>.txt.
fn baselines(dir: &Path, name: &str) -> BTreeMap<String, u64> {
    let path = dir.join(format!("{name}.txt"));
    let text = std::fs::read_to_string(&path).unwrap_or_default();
    program_test::host::baseline::parse(&text)
        .unwrap_or_else(|e| panic!("{}: {e}", path.display()))
        .into_iter()
        .collect()
}

/// Every scenario (and `fuzz` fuzz inputs) of every builtin in the harness
/// `.so`, run from the program entry.
pub fn builtins(sbpf_run: &Path, so: &Path, cu_dir: &Path, fuzz: usize) -> (Stats, bool) {
    use program_test::host::{rng::Rng as HostRng, HARNESS};
    use program_test::registry::BUILTINS;
    let loaders = vm::loaders();
    let bytes = std::fs::read(so).unwrap_or_else(|e| panic!("{}: {e}", so.display()));
    let prog = Prog::from_elf("harness".into(), &bytes, &loaders).expect("load harness .so");
    let entry = elf::parse(&bytes).unwrap().entry;
    let tails = extract::lddw_tails(&prog.text);
    let mut model = Model::spawn(sbpf_run).expect("sbpf-run");
    let mut s = Stats::default();
    let mut ok = true;
    println!(
        "harness .so: {} slots, entry pc {entry}",
        prog.text.len() / 8
    );
    for b in BUILTINS.iter().chain(std::iter::once(&HARNESS)) {
        let base = baselines(cu_dir, b.name);
        let mut inputs: Vec<(String, Vec<u8>, bool)> = (b.scenarios)()
            .into_iter()
            .map(|sc| (sc.name.to_string(), sc.data, true))
            .collect();
        // The calls that abort (no CU baseline): compared like fuzz inputs.
        if b.name == "memcpy" {
            inputs.extend(
                program_test::builtins::memcpy::faults()
                    .into_iter()
                    .map(|sc| (sc.name.to_string(), sc.data, false)),
            );
        }
        let mut rng = HostRng::new(program_test::host::FUZZ_SEED);
        for k in 0..fuzz {
            inputs.push((format!("fuzz{k}"), (b.fuzz)(&mut rng), false));
        }
        let mut entries: BTreeMap<String, u64> = BTreeMap::new();
        let mut cu_mismatch = 0;
        let (before, nscen) = (s.mismatches.len(), inputs.iter().filter(|i| i.2).count());
        for (name, data, scenario) in inputs {
            let mut case = harness_case(format!("{}/{name}", b.name), entry, &data);
            case.note = b.name.to_string();
            let r = reference(&prog, &case);
            // The timed window's call target (`xtask extract` finds and
            // checks the entries; here it is only reported).
            match extract::timed_window(&prog.text, prog.vaddr, &tails, &r.run.trace) {
                Ok(Some(c)) => *entries.entry(c.target.to_string()).or_default() += 1,
                Ok(None) => *entries.entry("none".into()).or_default() += 1,
                Err(_) => *entries.entry("contract error".into()).or_default() += 1,
            }
            if scenario {
                // The reference must reproduce the CU suite (Mollusk).
                let measured = <[u8; 8]>::try_from(r.run.return_data.as_slice())
                    .map(u64::from_le_bytes)
                    .ok();
                let ok_run = r.run.result.as_ref().ok() == Some(&0);
                if !ok_run || base.get(&name).copied() != measured {
                    cu_mismatch += 1;
                    println!(
                        "  {}/{name}: reference {:?} measured {measured:?}, baseline {:?}",
                        b.name,
                        r.status,
                        base.get(&name)
                    );
                }
            }
            let c = check(&mut model, &prog, &case);
            s.add(&case, b.name, c);
        }
        if cu_mismatch > 0 {
            ok = false;
        }
        println!(
            "  {:<12} {nscen:>3} scenarios + {fuzz} fuzz: {} mismatches; {} reference CU != baseline; window call targets (pc: count) {:?}",
            b.name,
            s.mismatches.len() - before,
            cu_mismatch,
            entries
        );
    }
    (s, ok)
}
