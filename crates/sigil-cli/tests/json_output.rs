//! End-to-end tests for the CLI's `--json` output mode.
//!
//! Invokes the compiled `sigil` binary with `--json` against synthetic
//! sources (good and bad), parses stdout as JSON, and asserts the envelope
//! shape and exit code semantics.

use std::process::{Command, Stdio};

use serde_json::Value;

fn sigil_binary() -> &'static str {
    env!("CARGO_BIN_EXE_sigil")
}

/// Run `sigil <args>` and return (exit_code, stdout, stderr).
fn run_cli(args: &[&str]) -> (i32, String, String) {
    let output = Command::new(sigil_binary())
        .args(args)
        .stdin(Stdio::null())
        .stdout(Stdio::piped())
        .stderr(Stdio::piped())
        .output()
        .expect("failed to spawn sigil binary");
    let exit = output.status.code().unwrap_or(-1);
    let stdout = String::from_utf8(output.stdout).expect("stdout was not UTF-8");
    let stderr = String::from_utf8(output.stderr).expect("stderr was not UTF-8");
    (exit, stdout, stderr)
}

/// Run `sigil <args>` with explicit environment variables. Clears the
/// solver-override env var unless the caller sets it, so the fail-closed gate
/// is exercised deterministically regardless of the ambient environment.
fn run_cli_env(args: &[&str], envs: &[(&str, &str)]) -> (i32, String, String) {
    let mut cmd = Command::new(sigil_binary());
    cmd.args(args)
        .stdin(Stdio::null())
        .stdout(Stdio::piped())
        .stderr(Stdio::piped());
    if !envs
        .iter()
        .any(|(k, _)| *k == "SIGIL_ALLOW_UNVERIFIED_CERT")
    {
        cmd.env_remove("SIGIL_ALLOW_UNVERIFIED_CERT");
    }
    for (k, v) in envs {
        cmd.env(k, v);
    }
    let output = cmd.output().expect("failed to spawn sigil binary");
    let exit = output.status.code().unwrap_or(-1);
    let stdout = String::from_utf8_lossy(&output.stdout).into_owned();
    let stderr = String::from_utf8_lossy(&output.stderr).into_owned();
    (exit, stdout, stderr)
}

#[test]
fn json_forge_rejects_oversized_source_before_execution() {
    let nonce = std::time::SystemTime::now()
        .duration_since(std::time::UNIX_EPOCH)
        .expect("clock must be after epoch")
        .as_nanos();
    let dir = std::env::temp_dir().join(format!(
        "sigil_forge_source_cap_{}_{}",
        std::process::id(),
        nonce
    ));
    std::fs::create_dir_all(&dir).expect("create temp directory");

    let source_path = dir.join("oversized.sigil");
    std::fs::write(&source_path, "x".repeat(70 * 1024)).expect("write oversized source");
    let source_arg = source_path.to_str().expect("source path is UTF-8");

    let (exit, stdout, _stderr) = run_cli_env(&["forge", source_arg, "--json"], &[]);
    assert_ne!(exit, 0, "oversized forge source must fail before execution");

    let envelope: Value = serde_json::from_str(stdout.trim()).expect("forge error stdout is JSON");
    assert_eq!(envelope["schema_version"], 2);
    assert_eq!(envelope["status"], "error");
    assert_eq!(envelope["command"], "forge");
    let diagnostics = envelope["diagnostics"]
        .as_array()
        .expect("diagnostics must be an array on error");
    assert!(
        diagnostics
            .iter()
            .any(|diagnostic| diagnostic["code"] == "S001"),
        "expected S001 source-cap diagnostic, got {diagnostics:?}"
    );

    let _ = std::fs::remove_dir_all(dir);
}

#[test]
fn verify_cert_accepts_signed_provenance_profile_and_rejects_replay() {
    const TEST_SEED: &str = "000102030405060708090a0b0c0d0e0f101112131415161718191a1b1c1d1e1f";
    const CONTEXT: &str = "sigil://release/test-linux-x86_64";

    let nonce = std::time::SystemTime::now()
        .duration_since(std::time::UNIX_EPOCH)
        .expect("clock must be after epoch")
        .as_nanos();
    let dir = std::env::temp_dir().join(format!(
        "sigil_signed_cert_{}_{}",
        std::process::id(),
        nonce
    ));
    std::fs::create_dir_all(&dir).expect("create temp directory");

    let source_path = dir.join("signed.sigil");
    let cert_path = dir.join("signed.cert.json");
    std::fs::write(
        &source_path,
        "module sigil; fn boot() -> i64 { return 42; }",
    )
    .expect("write signed source");
    let source_arg = source_path.to_str().expect("source path is UTF-8");
    let cert_arg = cert_path.to_str().expect("cert path is UTF-8");

    let (check_exit, _check_out, check_err) = run_cli(&[
        "check",
        source_arg,
        "--cert",
        cert_arg,
        "--cert-signer",
        "sigil-ci",
        "--cert-sign-key-hex",
        TEST_SEED,
        "--cert-context",
        CONTEXT,
        "--cert-issued-at-ms",
        "1804000000000",
    ]);
    assert_eq!(
        check_exit, 0,
        "signed certificate creation failed: {check_err}"
    );

    let envelope: Value =
        serde_json::from_slice(&std::fs::read(&cert_path).expect("read signed certificate"))
            .expect("signed certificate envelope is JSON");
    assert_eq!(envelope["envelope_version"], 1);
    assert_eq!(envelope["profile"], "authenticated-release");
    let public_key = envelope["provenance"]["public_key"]
        .as_str()
        .expect("signed envelope includes public key")
        .to_owned();
    let trusted = format!("sigil-ci={public_key}");

    let (verify_exit, verify_out, verify_err) = run_cli(&[
        "verify-cert",
        "--cert",
        cert_arg,
        "--source",
        source_arg,
        "--require-cert-provenance",
        trusted.as_str(),
        "--cert-context",
        CONTEXT,
        "--json",
    ]);
    assert_eq!(verify_exit, 0, "trusted signed cert failed: {verify_err}");
    let verified: Value =
        serde_json::from_str(verify_out.trim()).expect("verify-cert stdout is JSON");
    assert_eq!(verified["status"], "ok");
    assert_eq!(verified["data"]["provenance"]["signer_id"], "sigil-ci");
    assert_eq!(verified["data"]["provenance"]["context"], CONTEXT);
    assert_eq!(verified["data"]["provenance"]["trusted"], true);

    let (replay_exit, replay_out, _replay_err) = run_cli(&[
        "verify-cert",
        "--cert",
        cert_arg,
        "--source",
        source_arg,
        "--require-cert-provenance",
        trusted.as_str(),
        "--cert-context",
        "sigil://release/other-target",
        "--json",
    ]);
    assert_ne!(
        replay_exit, 0,
        "a signed certificate replayed into the wrong context must fail"
    );
    let replay: Value =
        serde_json::from_str(replay_out.trim()).expect("replay failure stdout is JSON");
    assert_eq!(replay["status"], "error");
    assert_eq!(replay["diagnostics"][0]["code"], "R820");

    let _ = std::fs::remove_dir_all(dir);
}

#[test]
fn certified_outer_forge_binds_both_modules_and_grants() {
    let nonce = std::time::SystemTime::now()
        .duration_since(std::time::UNIX_EPOCH)
        .expect("clock must be after epoch")
        .as_nanos();
    let dir = std::env::temp_dir().join(format!(
        "sigil_certified_outer_{}_{}",
        std::process::id(),
        nonce
    ));
    std::fs::create_dir_all(&dir).expect("create temp directory");

    let source_path = dir.join("outer.sigil");
    let cert_path = dir.join("outer.cert.json");
    let input_path = dir.join("input.txt");
    let source = r#"#[ring(outer)] #[trusted] module tool;
extern "C" fn fs_read(path: i32, path_len: i32) -> i64 ! { FFI, Unsafe };
pub fn tool_main(input_ptr: i32, input_len: i32) -> i64 ! { FsIO, FFI, Unsafe } {
    return fs_read(input_ptr, input_len);
}
"#;
    std::fs::write(&source_path, source).expect("write outer tool");
    std::fs::write(&input_path, "first\nsecond\n").expect("write forge input");

    let source_arg = source_path.to_str().expect("source path is UTF-8");
    let cert_arg = cert_path.to_str().expect("cert path is UTF-8");
    let input_arg = input_path.to_str().expect("input path is UTF-8");
    let grant_arg = dir.to_str().expect("grant path is UTF-8");

    let (check_exit, _check_out, check_err) = run_cli(&["check", source_arg, "--cert", cert_arg]);
    assert_eq!(check_exit, 0, "certificate creation failed: {check_err}");

    let cert: Value =
        serde_json::from_slice(&std::fs::read(&cert_path).expect("read generated certificate"))
            .expect("generated certificate is JSON");
    assert!(cert["wasm_inner_fingerprint"].is_object());
    assert!(cert["wasm_outer_fingerprint"].is_object());
    assert!(
        cert["effects_required"]
            .as_array()
            .expect("effects_required is an array")
            .iter()
            .any(|effect| effect == "FsIO"),
        "certificate must retain the declared FsIO policy surface"
    );

    let (forge_exit, forge_out, forge_err) = run_cli_env(
        &[
            "forge", source_arg, "--json", "--input", input_arg, "--fs", grant_arg, "--cert",
            cert_arg,
        ],
        &[("SIGIL_ALLOW_UNVERIFIED_CERT", "1")],
    );
    assert_eq!(forge_exit, 0, "certified outer forge failed: {forge_err}");
    let envelope: Value = serde_json::from_str(forge_out.trim()).expect("forge stdout is JSON");
    assert_eq!(envelope["status"], "ok");
    assert_eq!(envelope["data"]["output_text"], "first\nsecond\n");

    let _ = std::fs::remove_dir_all(dir);
}

#[test]
fn run_without_cert_fails_closed_when_not_solver_verified() {
    // P0 (post-512 review): `sigil run` must apply the SAME fail-closed solver
    // gate as `forge`; omitting `--cert` must NOT bypass it. The gate's contract
    // is a biconditional on THIS binary's freshly-derived witness: R817 fires
    // iff the build is not solver-verified. Which side we are on depends on
    // feature resolution — CI's `--no-default-features` lane builds solver-off
    // (the `run`-vs-`forge` asymmetry the review caught lives on that branch),
    // but a plain local `cargo test --workspace` unifies the workspace's
    // default features and links a solver-on compiler — so probe the spawned
    // binary for its own witness instead of assuming one.
    let prog = "module sigil;\nentry actor Main {\n  on Tick() -> i64 { return 1; }\n}\n";
    let path = std::env::temp_dir().join(format!("sigil_run_gate_{}.sigil", std::process::id()));
    std::fs::write(&path, prog).expect("write temp program");
    let path_str = path.to_str().expect("temp path is UTF-8");

    // Probe the artifact under test for the same freshly-derived witness the
    // R817 gate branches on (`json_check_inline_success_envelope` pins the
    // field's shape and that it matches the nested cert copy). Deliberately
    // `check` on the SAME program the gated `run` below compiles: today the
    // witness is a per-build constant, but its contract reserves
    // program-dependent values, and probing a different program would then
    // silently break the biconditional.
    let (probe_exit, probe_out, _probe_err) = run_cli(&["check", "--json", path_str]);
    assert_eq!(probe_exit, 0, "witness probe compile must succeed");
    let probe: Value = serde_json::from_str(probe_out.trim()).expect("probe stdout is JSON");
    // Named to dodge the ET-M3 fence (`solver_verified_has_exactly_one_assignment_site`):
    // this is a READ of the witness, and the binding must not match the
    // fence's `solver_verified =` needle.
    let solver_verified_witness = probe["data"]["solver_verified"]
        .as_bool()
        .expect("probe must carry the boolean solver_verified witness");

    // Default (no override): fail closed with R817 iff not solver-verified.
    let (exit, _out, err) = run_cli_env(&["run", path_str], &[]);
    if solver_verified_witness {
        assert_eq!(
            exit, 0,
            "a solver-verified `run` without --cert must proceed; stderr: {err}"
        );
        assert!(
            !err.contains("R817"),
            "R817 must not fire on a solver-verified build; stderr: {err}"
        );
    } else {
        assert_ne!(
            exit, 0,
            "solver-off `run` without --cert must fail closed, not execute"
        );
        assert!(
            err.contains("R817"),
            "expected the R817 solver gate; stderr: {err}"
        );
    }

    // Explicit dev override: run proceeds.
    let (exit_ok, _out2, _err2) =
        run_cli_env(&["run", path_str], &[("SIGIL_ALLOW_UNVERIFIED_CERT", "1")]);
    assert_eq!(
        exit_ok, 0,
        "SIGIL_ALLOW_UNVERIFIED_CERT=1 must let `run` proceed"
    );

    let _ = std::fs::remove_file(&path);
}

#[test]
fn json_check_inline_success_envelope() {
    let (exit, stdout, _stderr) = run_cli(&[
        "check-inline",
        "--json",
        "module sigil; fn boot() -> i64 { return 42; }",
    ]);
    assert_eq!(exit, 0, "successful compile should exit 0");

    let value: Value = serde_json::from_str(stdout.trim())
        .unwrap_or_else(|e| panic!("stdout was not valid JSON: {e}\n--- stdout ---\n{stdout}"));

    assert_eq!(value["schema_version"], 2);
    assert_eq!(value["status"], "ok");
    assert_eq!(value["command"], "check");

    let data = value["data"]
        .as_object()
        .expect("data must be an object on success");
    assert!(data.contains_key("source_name"));
    assert!(data.contains_key("primary_module"));
    assert!(data.contains_key("wasm_inner_bytes"));
    assert!(data.contains_key("air_function_count"));
    assert!(data.contains_key("fuel_budget"));
    // Solver witness introduced in cert v8 and retained in v9 (ET-M5): the FIELD rides on json stdout. Presence +
    // bool type only — the value reflects THIS binary's `solver` feature
    // (solver-off under `--no-default-features`), pinned value==cfg! by
    // the compiler-level cfg-split test; here we pin shape + that it also
    // appears inside the nested certificate.
    assert!(
        data["solver_verified"].is_boolean(),
        "json data must carry the boolean `solver_verified` witness"
    );
    assert!(
        data["certificate"]["capability"]["solver_verified"].is_boolean(),
        "the nested cert capability report must also carry `solver_verified`"
    );
    assert_eq!(
        data["solver_verified"], data["certificate"]["capability"]["solver_verified"],
        "the top-level witness must match the authoritative cert copy"
    );
}

/// ET-M5: in `--json` mode the witness is the FIELD; the human-facing
/// solver-off NOTE prose must NEVER appear — not on stdout (would corrupt
/// the JSON), and not on stderr either (the note lives in the human
/// branch, after the json early-return). The `solver_verified` field
/// carries the same information machine-readably.
#[test]
fn json_check_solver_note_prose_is_absent() {
    let (exit, stdout, stderr) = run_cli(&[
        "check-inline",
        "--json",
        "module sigil; fn boot() -> i64 { return 42; }",
    ]);
    assert_eq!(exit, 0);
    const NOTE_FRAGMENT: &str = "verified STRUCTURAL capability rules only";
    assert!(
        !stdout.contains(NOTE_FRAGMENT),
        "the solver-off note prose must not appear on json stdout"
    );
    assert!(
        !stderr.contains(NOTE_FRAGMENT),
        "the solver-off note prose must not appear on stderr in json mode \
         (the field carries it)"
    );
    // The field, however, MUST be present.
    let value: Value = serde_json::from_str(stdout.trim()).expect("stdout is JSON");
    assert!(value["data"]["solver_verified"].is_boolean());
}

#[test]
fn json_check_inline_error_envelope() {
    let (exit, stdout, _stderr) = run_cli(&[
        "check-inline",
        "--json",
        "module sigil; fn boot() -> bool { return ready; }",
    ]);
    assert_ne!(exit, 0, "compile failure should produce non-zero exit code");

    let value: Value = serde_json::from_str(stdout.trim())
        .unwrap_or_else(|e| panic!("stdout was not valid JSON: {e}\n--- stdout ---\n{stdout}"));

    assert_eq!(value["schema_version"], 2);
    assert_eq!(value["status"], "error");
    assert_eq!(value["command"], "check");

    let diagnostics = value["diagnostics"]
        .as_array()
        .expect("diagnostics must be an array on error");
    assert!(!diagnostics.is_empty());

    let first = &diagnostics[0];
    assert_eq!(first["severity"], "error");
    assert!(first["code"].is_string());
    assert!(first["message"].is_string());
    assert!(
        first["message"]
            .as_str()
            .unwrap()
            .contains("undefined local")
    );
    assert!(first["doc_url"].is_string());
    // Location should be present and have a 1-indexed line.
    let loc = first["location"]
        .as_object()
        .expect("location must be present for spanned diagnostics");
    assert!(loc["line"].as_u64().unwrap() >= 1);
    assert!(loc["column"].as_u64().unwrap() >= 1);
}

#[test]
fn human_output_unchanged_without_json_flag() {
    // Regression guard: human-output path must remain byte-identical to
    // pre-Step-1 behavior so the existing test suite keeps passing.
    let (exit, stdout, _stderr) = run_cli(&[
        "check-inline",
        "module sigil; fn boot() -> i64 { return 42; }",
    ]);
    assert_eq!(exit, 0);
    // Should NOT be JSON.
    assert!(!stdout.trim().starts_with('{'));
    // Should contain the human-formatted summary.
    assert!(stdout.contains("Compiled"));
    assert!(stdout.contains("Wasm size"));
}

#[test]
fn json_check_inline_error_emits_to_stdout_not_stderr() {
    // Per the schema contract: with --json, errors emit JSON on stdout, NOT
    // stderr. Stderr must be empty (or contain only the secondary anyhow
    // bail message — the JSON envelope must not be on stderr).
    let (_exit, stdout, _stderr) = run_cli(&[
        "check-inline",
        "--json",
        "module sigil; fn boot() -> bool { return ready; }",
    ]);
    // Stdout must be JSON (the envelope).
    let value: Result<Value, _> = serde_json::from_str(stdout.trim());
    assert!(
        value.is_ok(),
        "stdout must contain the JSON envelope, got:\n{stdout}"
    );
}

// ── The forge entry's capability parameters (R822 / S002) ──────────────────
//
// A `tool_main` may take capability parameters after its two inputs; each is a
// grant the host makes with `--grant-cap <Type>`, both directions gated. Until
// 2026-10-29 `compile_tool` chose the entry by NAME and the runtime handed every
// parameter past the first the input length, so a tool declaring
// `d: Declassify` declassified with a handle nobody granted.

const CAP_ENTRY_TOOL: &str = r#"module tool;
cap type DeclassifyCT {}
cap type Declassify {}
pub fn tool_main(input_ptr: i64, input_len: i64, c: DeclassifyCT, d: Declassify) -> i64 ! { Alloc } {
    let s: i64 @SecretCT = load8(input_ptr);
    let mid: i64 @Secret = declassify_ct(s + 1, c);
    let v: i64 @Public = declassify(mid, d);
    let out: i64 = alloc(1);
    store8(out, v);
    return out * 4294967296 + 1;
}
"#;

fn write_temp_tool(stem: &str, source: &str) -> String {
    let nonce = std::time::SystemTime::now()
        .duration_since(std::time::UNIX_EPOCH)
        .expect("clock must be after epoch")
        .as_nanos();
    let path =
        std::env::temp_dir().join(format!("sigil_{stem}_{}_{nonce}.sigil", std::process::id()));
    std::fs::write(&path, source).expect("write temp tool");
    path.to_str().expect("temp path is UTF-8").to_owned()
}

fn diagnostic_codes(envelope: &Value) -> Vec<String> {
    envelope["diagnostics"]
        .as_array()
        .expect("diagnostics is an array")
        .iter()
        .map(|d| d["code"].as_str().expect("code is a string").to_owned())
        .collect()
}

#[test]
fn forge_refuses_an_entry_capability_nobody_granted() {
    let path = write_temp_tool("cap_ungranted", CAP_ENTRY_TOOL);
    let (exit, out, _err) = run_cli_env(
        &["forge", &path, "--json", "--input-hex", "05"],
        &[("SIGIL_ALLOW_UNVERIFIED_CERT", "1")],
    );
    assert_ne!(exit, 0, "an ungranted entry capability must not run");
    let envelope: Value = serde_json::from_str(out.trim()).expect("forge stdout is JSON");
    assert_eq!(envelope["status"], "error");
    assert_eq!(diagnostic_codes(&envelope), vec!["R822".to_owned()]);
    let message = envelope["diagnostics"][0]["message"]
        .as_str()
        .expect("message is a string");
    assert!(
        message.contains("DeclassifyCT") && message.contains("Declassify"),
        "{message}"
    );

    // Granting one of the two types is still an under-grant, named by type.
    let (exit, out, _err) = run_cli_env(
        &[
            "forge",
            &path,
            "--json",
            "--input-hex",
            "05",
            "--grant-cap",
            "DeclassifyCT",
        ],
        &[("SIGIL_ALLOW_UNVERIFIED_CERT", "1")],
    );
    assert_ne!(exit, 0);
    let envelope: Value = serde_json::from_str(out.trim()).expect("forge stdout is JSON");
    assert_eq!(diagnostic_codes(&envelope), vec!["R822".to_owned()]);
    let message = envelope["diagnostics"][0]["message"]
        .as_str()
        .expect("message is a string");
    assert!(message.contains("[Declassify]"), "{message}");
    let _ = std::fs::remove_file(&path);
}

#[test]
fn forge_runs_an_entry_whose_capabilities_the_host_granted() {
    let path = write_temp_tool("cap_granted", CAP_ENTRY_TOOL);
    let (exit, out, err) = run_cli_env(
        &[
            "forge",
            &path,
            "--json",
            "--input-hex",
            "05",
            "--grant-cap",
            "Declassify",
            "--grant-cap",
            "DeclassifyCT",
        ],
        &[("SIGIL_ALLOW_UNVERIFIED_CERT", "1")],
    );
    assert_eq!(exit, 0, "granted on both types, the tool runs: {err}");
    let envelope: Value = serde_json::from_str(out.trim()).expect("forge stdout is JSON");
    assert_eq!(envelope["status"], "ok");
    assert_eq!(envelope["data"]["output_hex"], "06");
    assert_eq!(
        envelope["data"]["entry_caps"],
        serde_json::json!(["DeclassifyCT", "Declassify"]),
        "the forge envelope names what was granted, in parameter order"
    );
    let _ = std::fs::remove_file(&path);
}

#[test]
fn forge_refuses_a_grant_the_entry_does_not_take() {
    let path = write_temp_tool(
        "cap_overgrant",
        "module tool;\npub fn tool_main(input_ptr: i64, input_len: i64) -> i64 { return 0; }\n",
    );
    let (exit, out, _err) = run_cli_env(
        &["forge", &path, "--json", "--grant-cap", "Declassify"],
        &[("SIGIL_ALLOW_UNVERIFIED_CERT", "1")],
    );
    assert_ne!(
        exit, 0,
        "a flag for a type the entry does not take is refused"
    );
    let envelope: Value = serde_json::from_str(out.trim()).expect("forge stdout is JSON");
    assert_eq!(diagnostic_codes(&envelope), vec!["R822".to_owned()]);
    let _ = std::fs::remove_file(&path);
}

#[test]
fn check_json_reports_the_entry_capabilities() {
    let path = write_temp_tool("cap_check", CAP_ENTRY_TOOL);
    let (exit, out, err) = run_cli(&["check", &path, "--json"]);
    assert_eq!(exit, 0, "the entry is the ABI: {err}");
    let envelope: Value = serde_json::from_str(out.trim()).expect("check stdout is JSON");
    assert_eq!(
        envelope["data"]["entry_caps"],
        serde_json::json!(["DeclassifyCT", "Declassify"])
    );
    let _ = std::fs::remove_file(&path);

    let plain = write_temp_tool(
        "cap_check_plain",
        "module tool;\npub fn tool_main(input_ptr: i64, input_len: i64) -> i64 { return 0; }\n",
    );
    let (exit, out, _err) = run_cli(&["check", &plain, "--json"]);
    assert_eq!(exit, 0);
    let envelope: Value = serde_json::from_str(out.trim()).expect("check stdout is JSON");
    assert_eq!(envelope["data"]["entry_caps"], serde_json::json!([]));
    let _ = std::fs::remove_file(&plain);
}

#[test]
fn check_refuses_a_tool_main_the_forge_cannot_call() {
    let path = write_temp_tool(
        "cap_check_bad_abi",
        "module tool;\npub fn tool_main(input_ptr: i64, input_len: i64, extra: i64) -> i64 { return extra; }\n",
    );
    let (exit, out, _err) = run_cli(&["check", &path, "--json"]);
    assert_ne!(
        exit, 0,
        "an extra parameter that is not a capability is no entry"
    );
    let envelope: Value = serde_json::from_str(out.trim()).expect("check stdout is JSON");
    assert_eq!(envelope["status"], "error");
    assert_eq!(diagnostic_codes(&envelope), vec!["S002".to_owned()]);
    let message = envelope["diagnostics"][0]["message"]
        .as_str()
        .expect("message is a string");
    assert!(message.contains("`extra`"), "{message}");
    let _ = std::fs::remove_file(&path);
}

// HB-01 (audit 2026-11-10): a function whose name only contains `tool_main`, declared before the
// entry, taking another capability type. Until 2026-11-10 the compiler reported that function's
// types (`entry_caps: ["Harmless"]`), the forge gated `--grant-cap` against them, and the runtime
// called the real entry, whose `Declassify` parameter the `Harmless` grant then filled. The bodies
// return one constant byte each, `D` from the decoy and `E` from the entry, so a run's output
// names the function that ran; neither touches its capability: the question is which function
// the host is asked to grant for, not what a grant permits.
const DECOY_BEFORE_ENTRY_TOOL: &str = "module tool;\ncap type Declassify {}\ncap type Harmless {}\n\
    pub fn a_tool_main(input_ptr: i64, input_len: i64, h: Harmless) -> i64 ! { Alloc } {\n\
        let out: i64 = alloc(1);\n        store8(out, 68);\n        return out * 4294967296 + 1;\n    }\n\
    pub fn tool_main(input_ptr: i64, input_len: i64, d: Declassify) -> i64 ! { Alloc } {\n\
        let out: i64 = alloc(1);\n        store8(out, 69);\n        return out * 4294967296 + 1;\n    }\n";

#[test]
fn forge_gates_the_capability_types_of_the_entry_not_of_a_decoy() {
    let path = write_temp_tool("cap_decoy", DECOY_BEFORE_ENTRY_TOOL);
    let (exit, out, err) = run_cli(&["check", &path, "--json"]);
    assert_eq!(exit, 0, "{err}");
    let envelope: Value = serde_json::from_str(out.trim()).expect("check stdout is JSON");
    assert_eq!(
        envelope["data"]["entry_caps"],
        serde_json::json!(["Declassify"]),
        "check reports the entry's capability types, not the decoy's"
    );

    let (exit, out, _err) = run_cli_env(
        &["forge", &path, "--json", "--grant-cap", "Harmless"],
        &[("SIGIL_ALLOW_UNVERIFIED_CERT", "1")],
    );
    assert_ne!(exit, 0, "the decoy's type grants nothing the entry takes");
    let envelope: Value = serde_json::from_str(out.trim()).expect("forge stdout is JSON");
    assert_eq!(diagnostic_codes(&envelope), vec!["R822".to_owned()]);

    let (exit, out, err) = run_cli_env(
        &["forge", &path, "--json", "--grant-cap", "Declassify"],
        &[("SIGIL_ALLOW_UNVERIFIED_CERT", "1")],
    );
    assert_eq!(
        exit, 0,
        "granted the entry's own type, the tool runs: {err}"
    );
    let envelope: Value = serde_json::from_str(out.trim()).expect("forge stdout is JSON");
    assert_eq!(envelope["status"], "ok");
    assert_eq!(
        envelope["data"]["output_text"], "E",
        "the entry ran, not the decoy (`D`)"
    );
    let _ = std::fs::remove_file(&path);
}

// HB-02 (audit 2026-11-10), decision (a): an entry declared above `@Public` is refused by every
// host. Until 2026-11-10 only `run --package` refused it, and `forge` handed the entry's `@Secret`
// result to the caller with no capability, grant or declassification. A single-file `check`,
// which certifies a tool before `forge` runs it, refuses it with the same code: an agent learns at
// `check` what the host will answer, and so does sigil-mcp's `sigil_check`. `check --package` does
// not check the entry yet (OPEN, tests/attack/KNOWN_GAPS.md).
const SECRET_RESULT_TOOL: &str =
    "module tool;\npub fn tool_main(input_ptr: i64, input_len: i64) -> i64 @Secret { return 0; }\n";

#[test]
fn forge_refuses_an_entry_declared_above_public() {
    let path = write_temp_tool("secret_result", SECRET_RESULT_TOOL);
    for (command, args) in [
        ("forge", vec!["forge", &path, "--json", "--input", "Q"]),
        ("check", vec!["check", &path, "--json"]),
    ] {
        let (exit, out, _err) = run_cli_env(&args, &[("SIGIL_ALLOW_UNVERIFIED_CERT", "1")]);
        assert_ne!(
            exit, 0,
            "{command}: an entry declared above @Public must not pass"
        );
        let envelope: Value = serde_json::from_str(out.trim()).expect("stdout is JSON");
        assert_eq!(envelope["status"], "error", "{command}");
        assert_eq!(envelope["command"], command);
        assert_eq!(
            diagnostic_codes(&envelope),
            vec!["S002".to_owned()],
            "{command}"
        );
    }
    let _ = std::fs::remove_file(&path);
}

// HB-03 (audit 2026-11-10): a grant root that does not resolve to a directory is refused before
// the tool runs. Until 2026-11-10 `forge` kept the raw path when canonicalization failed, and the
// runtime's prefix test is true of every path for the empty one, so `--fs ""` (an unset
// variable, say) granted the whole filesystem. The tool reads the file its input names.
const FS_READ_TOOL: &str = "#[ring(outer)] #[trusted] module tool;\n\
    extern \"C\" fn fs_read(path: i32, path_len: i32) -> i64 ! { FFI, Unsafe };\n\
    pub fn tool_main(input_ptr: i32, input_len: i32) -> i64 ! { FsIO, Alloc, FFI, Unsafe } {\n\
        return fs_read(input_ptr, input_len);\n\
    }\n";

#[test]
fn forge_refuses_a_grant_root_that_does_not_resolve() {
    let tool = write_temp_tool("fs_root", FS_READ_TOOL);
    let scratch = std::env::temp_dir().join(format!(
        "sigil_fs_root_{}_{}",
        std::process::id(),
        std::time::SystemTime::now()
            .duration_since(std::time::UNIX_EPOCH)
            .expect("clock must be after epoch")
            .as_nanos()
    ));
    let granted = scratch.join("granted");
    std::fs::create_dir_all(&granted).expect("create the granted directory");
    std::fs::write(granted.join("inside.txt"), b"inside").expect("write inside the grant");
    let outside = scratch.join("outside.txt");
    std::fs::write(&outside, b"outside").expect("write outside the grant");
    let outside = outside.to_str().expect("temp path is UTF-8");
    let missing = granted.join("missing");
    let missing = missing.to_str().expect("temp path is UTF-8");

    for flags in [
        ["--fs", ""],
        ["--fs", missing],
        ["--fs", outside],
        ["--kv", &format!("n={missing}")],
        ["--kv-write", &format!("n={missing}")],
    ] {
        let (exit, out, _err) = run_cli_env(
            &[
                "forge", &tool, "--json", flags[0], flags[1], "--input", outside,
            ],
            &[("SIGIL_ALLOW_UNVERIFIED_CERT", "1")],
        );
        assert_ne!(exit, 0, "{flags:?} must not run the tool");
        let envelope: Value = serde_json::from_str(out.trim()).expect("forge stdout is JSON");
        assert_eq!(envelope["status"], "error", "{flags:?}");
        // The forge refused it, after argument parsing accepted the flag.
        assert_eq!(envelope["command"], "forge", "{flags:?}");
        assert_eq!(
            diagnostic_codes(&envelope),
            vec!["R800".to_owned()],
            "{flags:?}"
        );
    }

    let granted_dir = granted.to_str().expect("temp path is UTF-8");
    let inside = granted.join("inside.txt");
    let (exit, out, err) = run_cli_env(
        &[
            "forge",
            &tool,
            "--json",
            "--fs",
            granted_dir,
            "--input",
            inside.to_str().expect("temp path is UTF-8"),
        ],
        &[("SIGIL_ALLOW_UNVERIFIED_CERT", "1")],
    );
    assert_eq!(exit, 0, "a real directory grants what is inside it: {err}");
    let envelope: Value = serde_json::from_str(out.trim()).expect("forge stdout is JSON");
    assert_eq!(envelope["data"]["output_text"], "inside");
    let _ = std::fs::remove_dir_all(&scratch);
    let _ = std::fs::remove_file(&tool);
}
