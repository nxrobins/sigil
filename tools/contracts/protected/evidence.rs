//! Bounded proof replay is a separate installation step. Only the immutable
//! operator-selected checkout supplies executable code. The release is data.
use crate::{Config, Failure, Result, hash, hex, scan::Scan, state};
use rustix::process::{self, Pid, Signal};
use sha2::{Digest, Sha256};
use std::{
    fs::File,
    io::Read,
    os::unix::{fs::OpenOptionsExt, process::CommandExt},
    path::Path,
    process::{Command, Stdio},
    time::{Duration, Instant},
};

const VERIFY: &str = "tools/contracts/guest/prove.py";
const CLI: &str = "target/release/sigil";
const OBSERVER: &str = "target/release/sigil-contract-capture";

fn file(path: &Path, pin: &str) -> Result<()> {
    let mut f = File::options()
        .read(true)
        .custom_flags(libc::O_NOFOLLOW | libc::O_NONBLOCK)
        .open(path)
        .map_err(|_| Failure::Proof)?;
    let meta = f.metadata().map_err(|_| Failure::Proof)?;
    if !meta.is_file() || meta.len() == 0 || meta.len() > (512 << 20) {
        return Err(Failure::Proof);
    }
    let mut digest = Sha256::new();
    let mut chunk = [0; 32768];
    let mut total = 0;
    loop {
        let n = f.read(&mut chunk).map_err(|_| Failure::Proof)?;
        if n == 0 {
            break;
        }
        total += n as u64;
        if total > meta.len() {
            return Err(Failure::Proof);
        }
        digest.update(&chunk[..n]);
    }
    if total != meta.len() || hex(&digest.finalize()) != pin {
        return Err(Failure::Proof);
    }
    Ok(())
}

fn data(cfg: &Config, name: &str, pin: &str, limit: usize) -> Result<Vec<u8>> {
    let bytes = state::read(&cfg.release.join(name), limit).map_err(|_| Failure::Proof)?;
    if hex(&hash(&bytes)) != pin {
        return Err(Failure::Proof);
    }
    Ok(bytes)
}

pub(crate) fn check_live(cfg: &Config) -> Result<()> {
    // The exact verifier source set must match the one built into the
    // signed launcher. The operator must protect the checkout and tools,
    // their ancestors, Python installation, shared libraries and Lean sysroot.
    macro_rules! pin {
        ($($name:literal),+) => {$(
            file(&cfg.root.join("tools/contracts").join($name),
                &hex(&hash(include_bytes!(concat!("../",$name)))))?;
        )+};
    }
    pin!(
        "contract.py",
        "verify.py",
        "Kernel.lean",
        "guest/build.py",
        "guest/capture.rs",
        "guest/front.py",
        "guest/wire.py",
        "guest/proof.py",
        "guest/Guest.lean.in",
        "guest/prove.py",
        "guest/slices.py",
        "protected/Admission.lean.in"
    );
    file(
        &cfg.root.join("Cargo.lock"),
        &hex(&hash(include_bytes!("../../../Cargo.lock"))),
    )?;
    file(&cfg.root.join(CLI), &cfg.cli_sha256)?;
    file(&cfg.root.join(OBSERVER), &cfg.observer_sha256)?;
    file(&cfg.solver, &cfg.solver_sha256)?;
    file(&cfg.lean, &cfg.lean_sha256)?;
    file(&cfg.python, &cfg.python_sha256)?;
    file(
        &std::env::current_exe().map_err(|_| Failure::Persistence)?,
        &cfg.launcher_sha256,
    )?;
    file(&cfg.worker, &cfg.worker_sha256)?;
    data(cfg, "proof.json", &cfg.report, 512 * 1024)?;
    data(cfg, "program.json", &cfg.program, 65536)?;
    data(cfg, "spec.json", &cfg.spec, 4096)?;
    data(cfg, "subject.sigil", &cfg.source, 65536)?;
    data(cfg, "review.json", &cfg.review, 65536)?;
    Ok(())
}

fn verify(cfg: &Config) -> Result<()> {
    let path = cfg.lean.parent().ok_or(Failure::Proof)?;
    if cfg.lean.file_name() != Some("lean".as_ref())
        || path.as_os_str().as_encoded_bytes().contains(&b':')
    {
        return Err(Failure::Proof);
    }
    // Only pass a fresh, private snapshot of the signed data to the checker.
    // Do not reopen operator paths from a separate process during replay.
    let snapshot = tempfile::Builder::new()
        .prefix("replay-")
        .tempdir_in(&cfg.staging)
        .map_err(|_| Failure::Persistence)?;
    std::fs::set_permissions(
        snapshot.path(),
        std::os::unix::fs::PermissionsExt::from_mode(0o700),
    )
    .map_err(|_| Failure::Persistence)?;
    for (name, pin, limit) in [
        ("program.json", &cfg.program, 65536),
        ("spec.json", &cfg.spec, 4096),
        ("subject.sigil", &cfg.source, 65536),
        ("review.json", &cfg.review, 65536),
        ("proof.json", &cfg.report, 512 * 1024),
    ] {
        use std::io::Write;
        let raw = data(cfg, name, pin, limit)?;
        let mut f = File::options()
            .write(true)
            .create_new(true)
            .mode(0o600)
            .open(snapshot.path().join(name))
            .map_err(|_| Failure::Persistence)?;
        f.write_all(&raw).map_err(|_| Failure::Persistence)?;
    }
    let mut command = Command::new(&cfg.python);
    command
        .env_clear()
        .env("PATH", path)
        .env("SIGIL_Z3_CACHE_VERIFY", "always")
        .env("SIGIL_Z3_CACHE", "off")
        .current_dir(&cfg.root)
        .args(["-ISB", VERIFY]);
    // The frozen capture executable links against the pinned Z3. Supply
    // only the signed directory, never inherited library search paths.
    #[cfg(target_os = "linux")]
    {
        let lib = cfg.solver.parent().ok_or(Failure::Proof)?;
        if lib
            .as_os_str()
            .as_encoded_bytes()
            .iter()
            .any(|b| matches!(*b, b':' | b';' | b'$'))
        {
            return Err(Failure::Proof);
        }
        command.env("LD_LIBRARY_PATH", lib);
    }
    for name in ["program.json", "spec.json", "subject.sigil", "review.json"] {
        command.arg(snapshot.path().join(name));
    }
    command
        .arg("--invariant")
        .arg(&cfg.invariant)
        .arg("--evidence")
        .arg(snapshot.path().join("proof.json"));
    let start = Instant::now();
    let mut child = command
        .process_group(0)
        .stdin(Stdio::null())
        .stdout(Stdio::null())
        .stderr(Stdio::null())
        .spawn()
        .map_err(|_| Failure::Proof)?;
    loop {
        match child.try_wait() {
            Ok(Some(status)) if status.success() => return Ok(()),
            Ok(Some(_)) | Err(_) => return Err(Failure::Proof),
            Ok(None) if start.elapsed() < Duration::from_secs(180) => {
                std::thread::sleep(Duration::from_millis(10))
            }
            Ok(None) => {
                // The leader is still our unreaped child on timeout.
                let _ = process::kill_process_group(Pid::from_child(&child), Signal::KILL);
                let _ = child.kill();
                let _ = child.wait();
                return Err(Failure::Deadline);
            }
        }
    }
}

pub(crate) fn replay(cfg: &Config) -> Result<(String, String)> {
    check_live(cfg)?;
    let text = |name, pin, limit| {
        String::from_utf8(data(cfg, name, pin, limit)?).map_err(|_| Failure::Proof)
    };
    let source = text("subject.sigil", &cfg.source, 65536)?;
    let spec = text("spec.json", &cfg.spec, 4096)?;
    let scan = Scan::parse(&spec)?;
    let program: serde_json::Value =
        serde_json::from_slice(&data(cfg, "program.json", &cfg.program, 65536)?)
            .map_err(|_| Failure::Proof)?;
    if program["kind"] != "scan"
        || program["width"] != 1
        || program["stride"] != 1
        || program["entry"] != "tool_main"
        || program["helpers"].as_array().is_none_or(|h| !h.is_empty())
        || program["input"] != if scan.keyed { "keyed" } else { "plain" }
        || program["output"] != if scan.suffix { "suffix" } else { "prefix" }
    {
        return Err(Failure::HostProfile);
    }
    let proof: serde_json::Value =
        serde_json::from_slice(&data(cfg, "proof.json", &cfg.report, 512 * 1024)?)
            .map_err(|_| Failure::Proof)?;
    let payload = &proof["payload"];
    let h = &payload["header"];
    let b = &h["binding"];
    if h["scope"] != "modeled-wasm"
        || h["authority"] != false
        || h["entry"]["index"] != 8
        || h["entry"]["export"] != cfg.entry
        || b["inner"] != cfg.wasm
        || b["csir"] != cfg.csir
        || b["security_checker"] != cfg.checker
        || b["source"] != cfg.source
        || payload["theorem"] != cfg.theorem
        || h["checker"]["ordinary"] != cfg.cli_sha256
        || h["checker"]["observer"] != cfg.observer_sha256
    {
        return Err(Failure::Proof);
    }
    // The frozen checker re-renders from typed data, invokes a fresh solver
    // and observer, checks the complete ordered translation and rechecks
    // generated Lean at trust zero, including equality to this full record.
    verify(cfg)?;
    check_live(cfg)?;
    Ok((source, spec))
}
