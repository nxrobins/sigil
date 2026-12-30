//! Known gaps registered by the audit of 2026-11-22 (measured on `ebee71b3`): the certificate
//! half.
//!
//! WHY THIS FILE EXISTS. Three properties of a certificate are observable only through the
//! `sigil` binary: what `verify-cert` decides when a certificate has been edited, what a
//! certificate's source fingerprint covers, and which effects a certificate lists for a tool
//! that allocates. Each test drives the built binary, pins today's answer beside a control that
//! behaves correctly, and is written to FAIL on the day the gap closes; the closing change moves
//! the entry in `tests/attack/KNOWN_GAPS.md` to CLOSED with it.
//!
//! All three gaps reproduce without the solver, so the tests run on the default lane. Failure
//! direction: these tests guard nothing anyone should rely on. Deleting one hides an open gap.

use std::path::{Path, PathBuf};
use std::process::{Command, Stdio};

use serde_json::Value;

/// Run `sigil <args>` in `dir` and return (exit code, stdout, stderr).
fn sigil(dir: &Path, args: &[&str]) -> (i32, String, String) {
    let output = Command::new(env!("CARGO_BIN_EXE_sigil"))
        .args(args)
        .current_dir(dir)
        .env_remove("SIGIL_ALLOW_UNVERIFIED_CERT")
        .stdin(Stdio::null())
        .stdout(Stdio::piped())
        .stderr(Stdio::piped())
        .output()
        .expect("the sigil binary starts");
    (
        output.status.code().unwrap_or(-1),
        String::from_utf8_lossy(&output.stdout).into_owned(),
        String::from_utf8_lossy(&output.stderr).into_owned(),
    )
}

/// A fresh directory for one test. Left behind on failure, as evidence.
fn scratch(label: &str) -> PathBuf {
    let nonce = std::time::SystemTime::now()
        .duration_since(std::time::UNIX_EPOCH)
        .expect("the clock is after the epoch")
        .as_nanos();
    let dir = std::env::temp_dir().join(format!(
        "sigil-known-gap-{label}-{}-{nonce}",
        std::process::id()
    ));
    std::fs::create_dir_all(&dir).expect("the scratch directory is created");
    dir
}

fn write(dir: &Path, name: &str, text: &str) {
    std::fs::write(dir.join(name), text).expect("the file is written");
}

fn read_json(dir: &Path, name: &str) -> Value {
    serde_json::from_slice(&std::fs::read(dir.join(name)).expect("the file is read"))
        .expect("the file is JSON")
}

/// Write the certificate of `sources` to `cert` with `sigil check`.
fn certify(dir: &Path, sources: &[&str], cert: &str) {
    let mut args = vec!["check"];
    args.extend_from_slice(sources);
    args.extend_from_slice(&["--cert", cert]);
    let (exit, _, stderr) = sigil(dir, &args);
    assert_eq!(exit, 0, "`sigil check --cert` must succeed: {stderr}");
}

/// `verify-cert --forbid-effect <effect> --json` on `cert` and `source`: (exit code, envelope).
fn verify_forbidding(dir: &Path, cert: &str, source: &str, effect: &str) -> (i32, Value) {
    let (exit, stdout, stderr) = sigil(
        dir,
        &[
            "verify-cert",
            "--cert",
            cert,
            "--source",
            source,
            "--forbid-effect",
            effect,
            "--json",
        ],
    );
    let envelope = serde_json::from_str(stdout.trim())
        .unwrap_or_else(|error| panic!("verify-cert --json prints JSON ({error}): {stderr}"));
    (exit, envelope)
}

/// KNOWN GAP, OPEN (`tests/attack/KNOWN_GAPS.md`, "`verify-cert` reads effect policy from the
/// certificate when `compiler_version` differs"): `compiler_version` is not fingerprinted, a
/// mismatch skips re-derivation, and the policy gates then read the certificate's own
/// `effects_required`. So a certificate with `NetIO` deleted and the version string changed
/// passes `--forbid-effect NetIO` for a tool whose row is `! { NetIO, Alloc }`. The certificate
/// as issued is refused.
#[test]
fn known_gap_verify_cert_trusts_an_edited_certificates_effect_list() {
    let dir = scratch("cert-effects");
    write(
        &dir,
        "net.sigil",
        "#[ring(outer)] module tool;\n\
         pub fn tool_main(input_ptr: i64, input_len: i64) -> i64 ! { NetIO, Alloc } { return 0; }\n",
    );
    certify(&dir, &["net.sigil"], "issued.json");

    let (exit, envelope) = verify_forbidding(&dir, "issued.json", "net.sigil", "NetIO");
    assert_eq!(
        (
            exit,
            envelope["status"].as_str(),
            envelope["data"]["rederivation_attempted"].as_bool(),
            &envelope["data"]["forbidden_effects_present"],
        ),
        (1, Some("error"), Some(true), &serde_json::json!(["NetIO"])),
        "the control: the issued certificate is refused under --forbid-effect NetIO"
    );

    let mut edited = read_json(&dir, "issued.json");
    let certificate = edited
        .as_object_mut()
        .expect("a plain certificate is a JSON object");
    certificate.insert("compiler_version".to_owned(), Value::from("0.0.0-edited"));
    certificate.insert("effects_required".to_owned(), serde_json::json!(["Alloc"]));
    write(&dir, "edited.json", &edited.to_string());

    let (exit, envelope) = verify_forbidding(&dir, "edited.json", "net.sigil", "NetIO");
    assert_eq!(
        (
            exit,
            envelope["status"].as_str(),
            envelope["data"]["rederivation_attempted"].as_bool(),
            &envelope["data"]["forbidden_effects_present"],
        ),
        (0, Some("ok"), Some(false), &serde_json::json!([])),
        "known gap moved: update tests/attack/KNOWN_GAPS.md (\"`verify-cert` reads effect \
         policy from the certificate when `compiler_version` differs\")"
    );
    std::fs::remove_dir_all(&dir).expect("the scratch directory is removed");
}

/// KNOWN GAP, OPEN ("`alloc` is charged to a row only when the program names `Alloc`"): the
/// certificate half; the verdict half is in the compiler crate's file. A tool whose `tool_main`
/// calls `alloc` and names `Alloc` nowhere is certified with `effects_required: []` and passes
/// `--forbid-effect Alloc`, re-derivation included. With the row written the certificate lists
/// `Alloc` and the same policy refuses it.
#[test]
fn known_gap_an_allocating_tool_is_certified_with_no_effects() {
    let tool = |row: &str| {
        format!(
            "#[ring(outer)]\n\
             module tool;\n\
             pub fn tool_main(input_ptr: i64, input_len: i64) -> i64{row} {{\n\
             \x20   let p: i64 = alloc(8);\n\
             \x20   return 0;\n}}\n"
        )
    };
    // For the tool whose `tool_main` carries `row`, certified in `dir`: (exit code, status,
    // re-derivation attempted, the certificate's effects, the forbidden effects found).
    let certified = |dir: &Path, row: &str| {
        write(dir, "tool.sigil", &tool(row));
        certify(dir, &["tool.sigil"], "tool.json");
        let (exit, envelope) = verify_forbidding(dir, "tool.json", "tool.sigil", "Alloc");
        (
            exit,
            envelope["status"].as_str().map(str::to_owned),
            envelope["data"]["rederivation_attempted"].as_bool(),
            read_json(dir, "tool.json")["effects_required"].clone(),
            envelope["data"]["forbidden_effects_present"].clone(),
        )
    };
    let (named, unnamed) = (scratch("cert-alloc-named"), scratch("cert-alloc-unnamed"));
    assert_eq!(
        certified(&named, " ! { Alloc }"),
        (
            1,
            Some("error".to_owned()),
            Some(true),
            serde_json::json!(["Alloc"]),
            serde_json::json!(["Alloc"]),
        ),
        "the control: with the row written, the certificate lists Alloc and the policy refuses"
    );
    assert_eq!(
        certified(&unnamed, ""),
        (
            0,
            Some("ok".to_owned()),
            Some(true),
            serde_json::json!([]),
            serde_json::json!([]),
        ),
        "known gap moved: update tests/attack/KNOWN_GAPS.md (\"`alloc` is charged to a row only \
         when the program names `Alloc`\")"
    );
    std::fs::remove_dir_all(&named).expect("the scratch directory is removed");
    std::fs::remove_dir_all(&unnamed).expect("the scratch directory is removed");
}

/// KNOWN GAP, OPEN ("A multi-file certificate's source fingerprint covers no source text"): with
/// more than one source file the fingerprinted text is empty, so the fingerprint covers the name
/// framing alone and is unchanged by an edit. With one file the same edit changes it. (An edit
/// that changes the emitted module is still caught by the module fingerprint.)
#[test]
fn known_gap_a_multi_file_source_fingerprint_ignores_the_sources() {
    let comment = "// a comment added after certification\n";
    let tool =
        "module tool; pub fn tool_main(input_ptr: i64, input_len: i64) -> i64 { return 0; }\n";
    let helper = "module helper; pub fn value() -> i64 { return 1; }\n";

    let single = scratch("cert-single");
    write(&single, "tool.sigil", tool);
    certify(&single, &["tool.sigil"], "before.json");
    write(&single, "tool.sigil", &format!("{tool}{comment}"));
    certify(&single, &["tool.sigil"], "after.json");
    assert_ne!(
        read_json(&single, "before.json")["source_fingerprint"],
        read_json(&single, "after.json")["source_fingerprint"],
        "the control: a one-file certificate's fingerprint follows its source"
    );

    let project = scratch("cert-project");
    write(&project, "tool.sigil", tool);
    write(&project, "helper.sigil", helper);
    certify(&project, &["tool.sigil", "helper.sigil"], "before.json");
    write(&project, "helper.sigil", &format!("{helper}{comment}"));
    certify(&project, &["tool.sigil", "helper.sigil"], "after.json");
    assert_eq!(
        read_json(&project, "before.json")["source_fingerprint"],
        read_json(&project, "after.json")["source_fingerprint"],
        "known gap moved: update tests/attack/KNOWN_GAPS.md (\"A multi-file certificate's \
         source fingerprint covers no source text\")"
    );
    std::fs::remove_dir_all(&single).expect("the scratch directory is removed");
    std::fs::remove_dir_all(&project).expect("the scratch directory is removed");
}
