use std::path::PathBuf;
use std::process::Command;
use std::sync::atomic::{AtomicU64, Ordering};

static TEMP_SEQUENCE: AtomicU64 = AtomicU64::new(0);

struct TestDir {
    path: PathBuf,
}

impl TestDir {
    fn new() -> Self {
        loop {
            let sequence = TEMP_SEQUENCE.fetch_add(1, Ordering::Relaxed);
            let path = std::env::temp_dir().join(format!(
                "sigil-package-cli-test-{}-{sequence}",
                std::process::id()
            ));
            match std::fs::create_dir(&path) {
                Ok(()) => return Self { path },
                Err(error) if error.kind() == std::io::ErrorKind::AlreadyExists => continue,
                Err(error) => panic!(
                    "failed to create test directory {}: {error}",
                    path.display()
                ),
            }
        }
    }

    fn path(&self) -> &std::path::Path {
        &self.path
    }
}

impl Drop for TestDir {
    fn drop(&mut self) {
        std::fs::remove_dir_all(&self.path).unwrap_or_else(|error| {
            panic!(
                "failed to remove test directory {}: {error}",
                self.path.display()
            )
        });
    }
}

fn fixture() -> PathBuf {
    PathBuf::from(env!("CARGO_MANIFEST_DIR"))
        .join("../sigil-compiler/tests/fixtures/packages/neutral-boundaries")
}

// Gated like its callers: the solver lane's test on any host, and the solver-off tests that run
// only where package traversal is supported (unix). Ungated, a Windows build without `solver`
// has no caller and `-D warnings` fails on dead code that Linux CI never compiles.
#[cfg(any(unix, feature = "solver"))]
fn solver_negative_fixture() -> PathBuf {
    PathBuf::from(env!("CARGO_MANIFEST_DIR"))
        .join("../sigil-compiler/tests/fixtures/packages/solver-refinement-negative")
}

// Every caller is a unix-only test (package traversal refuses on other hosts), so this is too.
#[cfg(unix)]
fn write_fresh_package_certificate(path: &std::path::Path) {
    let package = sigil_compiler::package::compile_local_package_structural(
        &fixture(),
        sigil_compiler::CompileOptions::default(),
    )
    .expect("neutral package fixture should compile");
    std::fs::write(
        path,
        serde_json::to_vec_pretty(&package.certificate())
            .expect("package certificate should serialize"),
    )
    .expect("package certificate should be writable");
}

#[cfg(feature = "solver")]
#[test]
fn explicit_package_check_and_verification_round_trip() {
    let temp = TestDir::new();
    let cert = temp.path().join("package-cert.json");
    let wasm = temp.path().join("package.wasm");
    let check = Command::new(env!("CARGO_BIN_EXE_sigil"))
        .args(["check", "--package"])
        .arg(fixture())
        .args(["--cert"])
        .arg(&cert)
        .args(["--emit-wasm"])
        .arg(&wasm)
        .arg("--json")
        .output()
        .unwrap();
    assert!(
        check.status.success(),
        "stderr={} stdout={}",
        String::from_utf8_lossy(&check.stderr),
        String::from_utf8_lossy(&check.stdout)
    );
    let envelope: serde_json::Value = serde_json::from_slice(&check.stdout).unwrap();
    assert_eq!(envelope["status"], "ok");
    assert_eq!(envelope["data"]["root_package"], "test/app");
    assert!(cert.is_file());
    assert!(wasm.is_file());

    let verify = Command::new(env!("CARGO_BIN_EXE_sigil"))
        .args(["verify-cert", "--cert"])
        .arg(&cert)
        .args(["--package"])
        .arg(fixture())
        .arg("--json")
        .output()
        .unwrap();
    assert!(
        verify.status.success(),
        "stderr={} stdout={}",
        String::from_utf8_lossy(&verify.stderr),
        String::from_utf8_lossy(&verify.stdout)
    );
    let envelope: serde_json::Value = serde_json::from_slice(&verify.stdout).unwrap();
    assert_eq!(envelope["data"]["verified"], true);
}

#[test]
fn package_mode_is_explicit_and_mutually_exclusive_with_files() {
    let output = Command::new(env!("CARGO_BIN_EXE_sigil"))
        .args(["check", "--package"])
        .arg(fixture())
        .arg("some-file.sigil")
        .output()
        .unwrap();
    assert!(!output.status.success());
    assert!(
        String::from_utf8_lossy(&output.stderr).contains("mutually exclusive"),
        "{}",
        String::from_utf8_lossy(&output.stderr)
    );
}

#[cfg(unix)]
#[test]
fn package_certificate_missing_graph_field_fails_closed() {
    let temp = TestDir::new();
    let cert = temp.path().join("package-cert.json");
    write_fresh_package_certificate(&cert);

    let mut value: serde_json::Value =
        serde_json::from_slice(&std::fs::read(&cert).unwrap()).unwrap();
    value.as_object_mut().unwrap().remove("package_graph_hash");
    std::fs::write(&cert, serde_json::to_vec_pretty(&value).unwrap()).unwrap();
    let verify = Command::new(env!("CARGO_BIN_EXE_sigil"))
        .args(["verify-cert", "--cert"])
        .arg(&cert)
        .args(["--package"])
        .arg(fixture())
        .output()
        .unwrap();
    assert!(!verify.status.success());
    assert!(
        String::from_utf8_lossy(&verify.stderr).contains("R811"),
        "{}",
        String::from_utf8_lossy(&verify.stderr)
    );
}

#[cfg(unix)]
#[test]
fn package_certificate_nested_unknown_fields_fail_closed() {
    let temp = TestDir::new();
    let cert = temp.path().join("package-cert.json");
    write_fresh_package_certificate(&cert);
    let baseline: serde_json::Value =
        serde_json::from_slice(&std::fs::read(&cert).unwrap()).unwrap();

    for pointer in [
        "/base_certificate",
        "/base_certificate/source_fingerprint",
        "/base_certificate/capability",
        "/base_certificate/ownership",
        "/base_certificate/formal",
    ] {
        let mut value = baseline.clone();
        value
            .pointer_mut(pointer)
            .and_then(serde_json::Value::as_object_mut)
            .expect("test pointer must address a certificate object")
            .insert(
                "unexpected_nested".to_owned(),
                serde_json::Value::Bool(true),
            );
        std::fs::write(&cert, serde_json::to_vec_pretty(&value).unwrap()).unwrap();

        let verify = Command::new(env!("CARGO_BIN_EXE_sigil"))
            .args(["verify-cert", "--cert"])
            .arg(&cert)
            .args(["--package"])
            .arg(fixture())
            .output()
            .unwrap();
        let stderr = String::from_utf8_lossy(&verify.stderr);
        assert!(!verify.status.success(), "{pointer} unexpectedly verified");
        assert!(stderr.contains("R811"), "{pointer}: {stderr}");
        assert!(
            stderr.contains("unexpected_nested")
                && (stderr.contains("unknown field")
                    || stderr.contains("fields must match exactly")),
            "{pointer}: {stderr}"
        );
    }
}

#[cfg(unix)]
#[test]
fn package_certificate_duplicate_keys_fail_closed_at_every_depth() {
    let temp = TestDir::new();
    let cert = temp.path().join("package-cert.json");
    write_fresh_package_certificate(&cert);
    let baseline = std::fs::read_to_string(&cert).unwrap();

    for (label, duplicated) in [
        (
            "top-level",
            baseline.replacen(
                "\"schema_version\": \"2\",",
                "\"schema_version\": \"2\",\n  \"schema_version\": \"2\",",
                1,
            ),
        ),
        (
            "nested",
            baseline.replacen(
                "\"algorithm\": \"sha2-256\",",
                "\"algorithm\": \"sha2-256\",\n      \"algorithm\": \"sha2-256\",",
                1,
            ),
        ),
    ] {
        assert_ne!(duplicated, baseline, "{label} replacement must fire");
        std::fs::write(&cert, duplicated).unwrap();
        let verify = Command::new(env!("CARGO_BIN_EXE_sigil"))
            .args(["verify-cert", "--cert"])
            .arg(&cert)
            .args(["--package"])
            .arg(fixture())
            .output()
            .unwrap();
        let stderr = String::from_utf8_lossy(&verify.stderr);
        assert!(
            !verify.status.success(),
            "{label} duplicate unexpectedly verified"
        );
        assert!(stderr.contains("R811"), "{label}: {stderr}");
        assert!(stderr.contains("duplicate JSON key"), "{label}: {stderr}");
    }
}

#[test]
fn package_certificate_read_is_bounded() {
    let temp = TestDir::new();
    let cert = temp.path().join("oversized-package-cert.json");
    std::fs::write(&cert, vec![b' '; 1_048_577]).unwrap();

    let verify = Command::new(env!("CARGO_BIN_EXE_sigil"))
        .args(["verify-cert", "--cert"])
        .arg(&cert)
        .args(["--package"])
        .arg(fixture())
        .output()
        .unwrap();
    let stderr = String::from_utf8_lossy(&verify.stderr);
    assert!(!verify.status.success());
    assert!(stderr.contains("R810"), "{stderr}");
    assert!(stderr.contains("exceeds"), "{stderr}");
}

#[cfg(all(unix, not(feature = "solver")))]
#[test]
fn solver_off_package_check_and_verify_fail_before_success_or_artifacts() {
    let temp = TestDir::new();
    let emitted_cert = temp.path().join("emitted-package-cert.json");
    let emitted_wasm = temp.path().join("emitted-package.wasm");
    let check = Command::new(env!("CARGO_BIN_EXE_sigil"))
        .args(["check", "--package"])
        .arg(fixture())
        .args(["--cert"])
        .arg(&emitted_cert)
        .args(["--emit-wasm"])
        .arg(&emitted_wasm)
        .arg("--json")
        .env("SIGIL_ALLOW_UNVERIFIED_CERT", "1")
        .output()
        .unwrap();
    assert!(!check.status.success());
    let check_envelope: serde_json::Value = serde_json::from_slice(&check.stdout)
        .unwrap_or_else(|error| panic!("solver-off check did not emit JSON: {error}"));
    assert_eq!(check_envelope["status"], "error");
    assert_eq!(check_envelope["diagnostics"][0]["code"], "R817");
    assert!(
        check_envelope.get("certificate").is_none()
            && check_envelope
                .get("data")
                .and_then(|data| data.get("certificate"))
                .is_none(),
        "solver-off package check emitted certificate data: {check_envelope}"
    );
    assert!(
        !emitted_cert.exists(),
        "solver-off package check wrote a certificate before rejecting"
    );
    assert!(
        !emitted_wasm.exists(),
        "solver-off package check wrote Wasm before rejecting"
    );

    let supplied_cert = temp.path().join("supplied-package-cert.json");
    write_fresh_package_certificate(&supplied_cert);
    let verify = Command::new(env!("CARGO_BIN_EXE_sigil"))
        .args(["verify-cert", "--cert"])
        .arg(&supplied_cert)
        .args(["--package"])
        .arg(fixture())
        .env("SIGIL_ALLOW_UNVERIFIED_CERT", "1")
        .output()
        .unwrap();
    let verify_stderr = String::from_utf8_lossy(&verify.stderr);
    assert!(!verify.status.success());
    assert!(verify_stderr.contains("R817"), "{verify_stderr}");
    assert!(
        !String::from_utf8_lossy(&verify.stdout).contains("verify-cert: OK"),
        "solver-off package verification reported success"
    );
}

#[cfg(feature = "solver")]
#[test]
fn solver_only_refinement_violation_is_rejected_by_package_check() {
    let output = Command::new(env!("CARGO_BIN_EXE_sigil"))
        .args(["check", "--package"])
        .arg(solver_negative_fixture())
        .arg("--json")
        .output()
        .unwrap();
    assert!(!output.status.success());
    let envelope: serde_json::Value =
        serde_json::from_slice(&output.stdout).unwrap_or_else(|error| {
            panic!(
                "solver rejection did not emit JSON: {error}; stderr={}",
                String::from_utf8_lossy(&output.stderr)
            )
        });
    let codes: Vec<&str> = envelope["diagnostics"]
        .as_array()
        .unwrap()
        .iter()
        .filter_map(|diagnostic| diagnostic["code"].as_str())
        .collect();
    assert!(
        codes.contains(&"T210"),
        "codes={codes:?}, envelope={envelope}"
    );
}

/// Claim 56's package half (`docs/CLAIMS.md`): `sigil run --package` refuses a root
/// `tool::tool_main` whose result is declared above `@Public`, by the label predicate every host
/// applies (`tool_entry_label_violation`, the 2026-11-10 audit's HB-02). The package is written
/// here, with no dependency, so the test reads nothing outside its temporary directory. The
/// control is the same package with the result undeclared, so Public: it runs and prints "0", so
/// each refusal comes from the label, not from the manifest, the lock or the runner. Solver lane
/// only, like every package run: the run loads the package through the solver-requiring path.
#[cfg(all(unix, feature = "solver"))]
#[test]
fn package_run_refuses_a_root_entry_declared_above_public() {
    for (result_label, contract_label, refused) in [
        ("", "Public", false),
        (" @Internal", "Internal", true),
        (" @Secret", "Secret", true),
    ] {
        let temp = TestDir::new();
        let root = temp.path();
        std::fs::create_dir(root.join("src")).expect("create the package's source directory");
        std::fs::write(
            root.join("src/tool.sigil"),
            format!(
                "module tool;\n\
                 pub fn tool_main(p: i64, n: i64) -> i64{result_label} ! {{ Alloc }} {{\n\
                 let out = alloc(1); store8(out, 48); return out * 4294967296 + 1;\n\
                 }}\n"
            ),
        )
        .expect("write the entry");
        let hash = |fill: &str| format!("sha256:{}", fill.repeat(64));
        let manifest = serde_json::json!({
            "format_version": "1",
            "namespace": "test",
            "name": "tool",
            "version": "0.1.0",
            "maturity": "contracted",
            "description": "A root tool entry whose declared result label is the case under test.",
            "license": "CC0-1.0",
            "compiler": {"features": [], "requires": ">=0.1.0"},
            "modules": ["tool"],
            "dependencies": [],
            "features": {"available": {}, "default": []},
            "declared": {
                "rings": ["inner"],
                "effects": ["Alloc"],
                "host_imports": [],
                "grant_categories": [],
                "trusted_surface": [],
                "stable_errors": [],
                "trap_conditions": [],
                "determinism": "state_relative",
                "resource_contract_ref": "crates/sigil-cli/tests/package_cli.rs",
                "taint_contracts": [format!("tool::tool_main(p:Public,n:Public)->{contract_label}")],
            },
            "evidence": {
                "api_card_hash": hash("a"),
                "api_contract_hash": hash("b"),
                "charter_hash": hash("c"),
                "evidence_manifest_hash": hash("d"),
            },
        });
        std::fs::write(
            root.join("sigil-package.json"),
            serde_json::to_vec_pretty(&manifest).expect("encode the manifest"),
        )
        .expect("write the manifest");
        sigil_compiler::package::create_local_package_lock_with_dependencies(root, &[])
            .expect("lock the dependency-free package");
        let output = Command::new(env!("CARGO_BIN_EXE_sigil"))
            .args(["run", "--package"])
            .arg(root)
            .arg("--json")
            .output()
            .expect("invoke the package run");
        let envelope: serde_json::Value =
            serde_json::from_slice(&output.stdout).unwrap_or_else(|error| {
                panic!(
                    "the package run did not emit JSON ({result_label:?}): {error}; stderr={}",
                    String::from_utf8_lossy(&output.stderr)
                )
            });
        if refused {
            assert!(!output.status.success(), "{result_label:?}: {envelope}");
            assert_eq!(envelope["status"], "error", "{result_label:?}: {envelope}");
            let codes: Vec<&str> = envelope["diagnostics"]
                .as_array()
                .expect("an error envelope carries its diagnostics")
                .iter()
                .filter_map(|diagnostic| diagnostic["code"].as_str())
                .collect();
            assert_eq!(codes, [concat!("R", "800")], "{result_label:?}: {envelope}");
        } else {
            assert!(output.status.success(), "the control must run: {envelope}");
            assert_eq!(envelope["status"], "ok", "{envelope}");
            assert_eq!(envelope["data"]["output_text"], "0", "{envelope}");
        }
    }
}

#[cfg(all(unix, not(feature = "solver")))]
#[test]
fn solver_only_refinement_cannot_escape_through_structural_package_mode() {
    // DBC-1b: a solver-off build decides the refinement natively, so the violating package is
    // refused with T210 before any certificate, Wasm or OK verdict, through the CLI and both
    // package APIs; the structural API no longer offers a way around the contract.
    let temp = TestDir::new();
    let cert = temp.path().join("solver-negative-cert.json");
    let wasm = temp.path().join("solver-negative.wasm");
    let output = Command::new(env!("CARGO_BIN_EXE_sigil"))
        .args(["check", "--package"])
        .arg(solver_negative_fixture())
        .args(["--cert"])
        .arg(&cert)
        .args(["--emit-wasm"])
        .arg(&wasm)
        .arg("--json")
        .output()
        .unwrap();
    assert!(!output.status.success());
    let envelope: serde_json::Value = serde_json::from_slice(&output.stdout).unwrap();
    let codes: Vec<&str> = envelope["diagnostics"]
        .as_array()
        .unwrap()
        .iter()
        .filter_map(|diagnostic| diagnostic["code"].as_str())
        .collect();
    assert_eq!(codes, vec!["T210"], "envelope={envelope}");
    assert!(!cert.exists() && !wasm.exists());

    for (api, result) in [
        (
            "the accepting compiler API",
            sigil_compiler::package::compile_local_package(
                &solver_negative_fixture(),
                sigil_compiler::CompileOptions::default(),
            )
            .map(|_| ()),
        ),
        (
            "the explicit structural API",
            sigil_compiler::package::compile_local_package_structural(
                &solver_negative_fixture(),
                sigil_compiler::CompileOptions::default(),
            )
            .map(|_| ()),
        ),
    ] {
        match result.expect_err(api) {
            sigil_compiler::package::PackageCompileError::Compiler(_) => {}
            sigil_compiler::package::PackageCompileError::Package(error) => {
                panic!("{api}: expected the compiler's T210 refusal, got package error {error:?}")
            }
        }
    }
}

/// Where fd-based secure traversal is unavailable, package compilation must refuse
/// loudly rather than fall back to insecure path walking. On unix the certificate
/// tests above exercise the working path; here the refusal itself is the contract.
#[cfg(not(unix))]
#[test]
fn package_compile_fails_closed_where_secure_traversal_is_unavailable() {
    let error = match sigil_compiler::package::compile_local_package_structural(
        &fixture(),
        sigil_compiler::CompileOptions::default(),
    ) {
        Err(sigil_compiler::package::PackageCompileError::Package(error)) => error,
        other => panic!("expected the platform fail-closed refusal, got {other:?}"),
    };
    assert_eq!(error.code, "E_UNSUPPORTED_PLATFORM");
}
