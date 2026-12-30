#[path = "support/functional_profile.rs"]
mod profile;

use profile::{ECHO, LINE, OMIT, profile};
use sigil_compiler::{
    SOLVER_ENABLED,
    air::AirStmt,
    functional::{CaptureError, observe},
};

#[test]
fn captures_and_replays_only_fresh_solver_subjects() {
    for source in [ECHO, LINE, OMIT] {
        let observed = observe("pilot.sigil", source, &profile()).unwrap();
        if !SOLVER_ENABLED {
            assert_eq!(
                observed.artifact().unwrap_err(),
                CaptureError::SolverRequired
            );
            assert_eq!(
                observed.reverify(&profile()).err(),
                Some(CaptureError::SolverRequired)
            );
            continue;
        }
        let artifact = observed.artifact().unwrap();
        let fresh = observe("pilot.sigil", source, &profile()).unwrap();
        let replay = fresh.replay(artifact.bytes()).unwrap();
        let (rerun, current) = fresh.reverify(&profile()).unwrap();
        assert_eq!(current.bytes(), artifact.bytes());
        assert_eq!(
            rerun.compilation().formal_security_report,
            observed.compilation().formal_security_report
        );
        let stages = artifact.lowering_sections();
        assert_eq!(replay.lowering_sections(), stages);
        assert_eq!(stages[0], artifact.air_bytes());
        assert_eq!(stages[4], observed.compilation().wasm_inner);
        assert!(stages[5].is_empty());
        let mut pos = 9;
        for tag in 1..=13 {
            let raw = artifact.bytes();
            assert_eq!(raw[pos], tag);
            let size = u32::from_le_bytes(raw[pos + 1..pos + 5].try_into().unwrap()) as usize;
            pos += 5;
            if let Some(i) = [6, 7, 8, 11, 12, 13].iter().position(|&x| x == tag) {
                assert_eq!(stages[i].as_ptr(), raw[pos..].as_ptr());
                assert_eq!(stages[i], &raw[pos..pos + size]);
            }
            pos += size;
        }
        assert_eq!(pos, artifact.bytes().len());
        let debits = |air: &sigil_compiler::air::AirProgram| {
            air.functions[0]
                .blocks
                .iter()
                .flat_map(|b| &b.stmts)
                .filter(|s| matches!(s, AirStmt::FuelDecrement { .. }))
                .count()
        };
        assert_eq!(debits(observed.before_memory()), 0);
        assert_eq!(debits(observed.before_fuel()), 0);
        assert_eq!(
            debits(&observed.compilation().air),
            usize::from(source != ECHO)
        );
    }
}

#[cfg(feature = "solver")]
#[test]
fn refinement_observations_bypass_both_verdict_caches() {
    use sigil_compiler::{z3_cache::stats_snapshot, z3_fragment_guard};
    use std::process::Command;

    // Use separate processes for an empty cache and a disk-only cache.
    // Their counters and environment cannot race other tests in this binary.
    let Ok(state) = std::env::var("SIGIL_TEST_FRESH_PROCESS") else {
        let dir = tempfile::tempdir().unwrap();
        for state in ["cold", "disk"] {
            let run = Command::new(std::env::current_exe().unwrap())
                .args([
                    "--exact",
                    "refinement_observations_bypass_both_verdict_caches",
                ])
                .env("SIGIL_TEST_FRESH_PROCESS", state)
                .env("SIGIL_Z3_CACHE_DIR", dir.path())
                .env("SIGIL_Z3_CACHE", "on")
                .env("SIGIL_Z3_CACHE_VERIFY", "always")
                .output()
                .unwrap();
            let out = String::from_utf8_lossy(&run.stdout);
            assert!(
                run.status.success() && out.contains("1 passed; 0 failed"),
                "{out}\n{}",
                String::from_utf8_lossy(&run.stderr)
            );
        }
        return;
    };
    let ctx = profile();
    // The original call is discharged syntactically. Force both outcomes
    // of SubsumptionAny without changing the concrete return value.
    let param = include_str!("z3_corpus/56_fn_param_subsumption.sigil");
    let stronger_source = param.replace("where @ > 0", "where @ > 1");
    let stronger_target = param.replace("where x > 0", "where x > 2");
    assert_ne!(stronger_source, param);
    let cases = [
        (
            include_str!("z3_corpus/34_refinement_semantic_subset.sigil"),
            None,
        ),
        (
            include_str!("z3_corpus/36_refinement_semantic_non_subset.sigil"),
            Some("T215"),
        ),
        (
            include_str!("z3_corpus/42_refinement_xfield_pass.sigil"),
            None,
        ),
        (
            include_str!("z3_corpus/43_refinement_xfield_fail.sigil"),
            Some("T210"),
        ),
        (
            include_str!("z3_corpus/54_fn_return_refinement_pass.sigil"),
            None,
        ),
        (
            include_str!("z3_corpus/55_fn_return_refinement_fail.sigil"),
            Some("T225"),
        ),
        (param, None),
        (stronger_source.as_str(), None),
        (stronger_target.as_str(), Some("T224")),
    ];
    let original = |text: &str| {
        sigil_compiler::compile_named_module_with_context(
            "query.sigil",
            text,
            Default::default(),
            &ctx,
        )
    };
    let check = || {
        let before = stats_snapshot();
        let results = cases.map(|(text, expected)| {
            z3_fragment_guard::reset_observations_for_test();
            let result = observe("query.sigil", text, &ctx);
            assert!(!z3_fragment_guard::observed_snapshot().0.is_empty());
            let err = result.err();
            assert_eq!(
                err.as_ref().map(|e| e.diagnostics()[0].code().as_str()),
                expected
            );
            if expected == Some("T215") {
                let message = err.as_ref().unwrap().diagnostics()[0].message();
                let (_, model) = message.split_once("x = ").unwrap();
                let x: i64 = model.trim_end_matches('.').parse().unwrap();
                assert!((0..5).contains(&x), "{message}");
            }
            err.map(|e| e.diagnostics().to_vec())
        });
        assert_eq!(stats_snapshot(), before);
        results
    };
    let first = check();
    assert_eq!(stats_snapshot(), (0, 0));
    if state == "cold" {
        let dir = std::env::var_os("SIGIL_Z3_CACHE_DIR").unwrap();
        assert!(std::fs::read_dir(dir).unwrap().next().is_none());
    }
    let compare_ordinary = || {
        for ((text, _), expected) in cases.into_iter().zip(&first) {
            assert_eq!(
                original(text).err().as_ref().map(|e| e.diagnostics()),
                expected.as_deref()
            );
        }
    };
    compare_ordinary();
    let (hits, misses) = stats_snapshot();
    match state.as_str() {
        "cold" => assert!(misses > 0),
        "disk" => assert!(hits > 0 && misses == 0),
        _ => panic!("unknown probe"),
    }
    assert_eq!(check(), first);
    compare_ordinary();
    let (again, after) = stats_snapshot();
    assert!(again > hits && after == misses);
}

#[test]
fn rejections_and_diagnostics_survive_observation() {
    for input in [
        "",
        "module broken; fn",
        include_str!("../../../tests/reject/use_after_move.sigil"),
        include_str!("../../../tests/reject/ring_outer_cap.sigil"),
    ] {
        let original = sigil_compiler::compile_named_module_with_context(
            "p.sigil",
            input,
            Default::default(),
            &profile(),
        )
        .unwrap_err();
        let Err(rejected) = observe("p.sigil", input, &profile()) else {
            panic!("security check lost")
        };
        assert_eq!(original.diagnostics(), rejected.diagnostics());
    }
}

#[test]
fn identical_results_do_not_excuse_secret_ct_control_flow() {
    let program = "module ex; fn f(x: bool @Public) -> i64 @SecretCT {
        if x { return 1; } else { return 1; }
    }";
    let compile = |text: &str| {
        sigil_compiler::compile_named_module_with_context(
            "branch.sigil",
            text,
            Default::default(),
            &profile(),
        )
    };
    compile(program).unwrap();
    observe("branch.sigil", program, &profile()).unwrap();
    let secret = program.replace("@Public", "@SecretCT");
    let original = compile(&secret).unwrap_err();
    let Err(rejected) = observe("branch.sigil", &secret, &profile()) else {
        panic!("observing a SecretCT branch must fail before capture")
    };
    assert_eq!(rejected.diagnostics(), original.diagnostics());
    assert!(
        rejected
            .diagnostics()
            .iter()
            .any(|d| d.code().as_str() == "T020")
    );
}

#[cfg(feature = "solver")]
#[test]
fn malformed_or_stale_data_cannot_replay() {
    let captured = observe("pilot.sigil", LINE, &profile()).unwrap();
    let artifact = captured.artifact().unwrap();
    let bytes = artifact.bytes();
    let mut pos = 9;
    for tag in 1..=13 {
        assert_eq!(bytes[pos], tag);
        let length = u32::from_le_bytes(bytes[pos + 1..pos + 5].try_into().unwrap()) as usize;
        let mut changed = bytes.to_vec();
        changed[pos] = tag - 1;
        assert_eq!(
            captured.replay(&changed).unwrap_err(),
            CaptureError::Malformed
        );
        let mut wide = bytes.to_vec();
        wide[pos + 1..pos + 5].fill(255);
        assert!(captured.replay(&wide).is_err());
        let mut modified = bytes.to_vec();
        if length > 0 {
            modified[pos + 5 + length - 1] ^= 1;
            assert_eq!(
                captured.replay(&modified).unwrap_err(),
                CaptureError::ChangedSection(tag)
            );
        }
        pos += 5 + length;
    }
    assert_eq!(pos, bytes.len());
    for bad in [
        &bytes[..8],
        &bytes[..pos - 1],
        &[bytes, &[0]].concat(),
        &vec![0; 4 * 1024 * 1024 + 1],
    ] {
        assert!(captured.replay(bad).is_err());
    }
    for edit in [OMIT.to_string(), LINE.replace("== 10", "== 13")] {
        let edited = observe("pilot.sigil", &edit, &profile()).unwrap();
        let second = edited.artifact().unwrap();
        assert_ne!(second.air_bytes(), artifact.air_bytes());
        assert!(edited.replay(bytes).is_err());
    }
}

#[cfg(feature = "solver")]
#[test]
fn unsupported_profiles_and_operations_are_named() {
    let legacy = observe("p.sigil", LINE, &sigil_compiler::CompilerContext::default()).unwrap();
    assert_eq!(legacy.artifact().unwrap_err(), CaptureError::HostProfile);
    let outer = observe(
        "p.sigil",
        include_str!("../../../tools/task036_csv_header.sigil"),
        &profile(),
    )
    .unwrap();
    assert!(outer.compilation().wasm_outer.is_some());
    assert_eq!(outer.artifact().unwrap_err(), CaptureError::Entry);
    for (body, err) in [
        (ECHO.replace("Alloc", "UnknownMarker"), CaptureError::Effect),
        (
            LINE.replace("p * 4294967296 + n", "alloc(n)"),
            CaptureError::Unsupported("AirStmt::IntrinsicAlloc"),
        ),
        (
            LINE.replace("i < n", "i > n"),
            CaptureError::Unsupported("BinaryOp::Gt"),
        ),
        (
            LINE.replace("p * 4294967296 + n", "p / n"),
            CaptureError::Unsupported("BinaryOp::Div"),
        ),
    ] {
        let observed = observe("p.sigil", &body, &profile()).unwrap();
        assert_eq!(observed.artifact().unwrap_err(), err);
    }
}
