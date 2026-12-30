//! Integration checks across a real OS process boundary.
#![cfg(any(target_os = "linux", target_os = "macos"))]
#![forbid(unsafe_code)]

#[path = "support/functional_inputs.rs"]
mod functional_inputs;

use sha2::{Digest, Sha256};
use sigil_compiler::{
    CompilerContext,
    certificate::CertificateJson,
    functional::observe,
    type_check::{collect_function_sigs_call_count, reset_collect_function_sigs_counter},
};
use sigil_runtime::{
    IoGrants,
    ephemeral::pilot::{
        Contract, Failure,
        companion::{
            Candidate, Controller, DurableController, DurableEndpoint, Endpoint, MemoryBound,
            SignedController, SignedEndpoint, Worker,
        },
    },
    ephemeral_host_profile,
};
use std::{
    fs,
    io::Write,
    path::Path,
    process::{Command, Stdio},
};

const ECHO: &str = include_str!("../../../tools/task001_echo.sigil");
static OTHER_WORKERS: std::sync::Mutex<()> = std::sync::Mutex::new(());
const LINE: &str = include_str!("../../../docs/formal/functional/fixtures/first_line.sigil");
const OTHER: &str = include_str!("../../../docs/formal/functional/pilot/advance_first.sigil");
const OMIT: &str = include_str!("../../../docs/formal/functional/fixtures/omit_lf.sigil");
const BIN: &str = env!("CARGO_BIN_EXE_sigil-functional-worker");

fn memory() -> MemoryBound {
    if cfg!(target_os = "macos") {
        MemoryBound::External
    } else {
        MemoryBound::AddressSpace
    }
}

fn pin() -> Worker {
    let binary = Path::new(BIN);
    let hash = Sha256::digest(fs::read(binary).unwrap());
    Worker::pin(binary, hash.into(), &std::env::temp_dir(), memory()).unwrap()
}

#[path = "support/functional_subject.rs"]
mod functional_subject;
use functional_subject::Subject;

impl Subject {
    fn publish(&self, owner: &mut Controller, worker: &Worker) -> Result<Endpoint, Failure> {
        owner.begin(self.policy.generation)?.install_isolated(
            worker,
            self.policy,
            self.candidate(),
            &self.bytes,
            self.cert.clone(),
        )
    }
}

#[test]
fn isolated_install_and_execution_keep_compilation_out_of_the_parent() {
    let _guard = OTHER_WORKERS.lock().unwrap();
    let worker = pin();
    let mut owner = Controller::new(0);
    let mut a = Subject::build(1, LINE);
    let b = Subject::build(2, OTHER);
    a.cert.capability.z3_cache_hits = u64::MAX;
    reset_collect_function_sigs_counter();
    let current = a.publish(&mut owner, &worker).unwrap();
    let g = IoGrants::none();
    let grants = IoGrants {
        time: vec![sigil_runtime::TimeGrant::Frozen(123)],
        ..IoGrants::none()
    };
    assert_eq!(
        current.execute(a.candidate(), b"x", 2, &grants).err(),
        Some(Failure::Grants)
    );
    for (input, budget, want, cost) in [
        (&b""[..], 1, &b""[..], 1),
        (b"\nxy", 4, b"\n", 1),
        (b"\xff\0\r\nx", 6, b"\xff\0\r\n", 4),
        (&[b'x'; 4096], 4097, &[b'x'; 4096], 4097),
    ] {
        let result = current.execute(a.candidate(), input, budget, &g).unwrap();
        assert_eq!(result.output, want);
        assert_eq!(result.fuel_consumed, cost);
    }
    for (input, budget) in [(&b"\nx"[..], 2), (b"", 0), (b"z", 4098)] {
        assert_eq!(
            current.execute(a.candidate(), input, budget, &g).err(),
            Some(Failure::Policy)
        );
    }
    assert_eq!(
        current.execute(a.candidate(), &[0; 4097], 4097, &g).err(),
        Some(Failure::InputSize)
    );
    assert_eq!(
        current.execute(b.candidate(), b"", 1, &g).err(),
        Some(Failure::Companion)
    );
    let wrong = Candidate {
        source: OTHER,
        ..a.candidate()
    };
    assert_eq!(
        current.execute(wrong, b"", 1, &g).err(),
        Some(Failure::Subject)
    );
    let next = b.publish(&mut owner, &worker).unwrap();
    assert_eq!(
        current.execute(b.candidate(), b"", 1, &g).err(),
        Some(Failure::Retired)
    );
    assert_eq!(
        next.execute(b.candidate(), b"!\n", 3, &g).unwrap().output,
        b"!\n"
    );
    owner.withdraw();
    assert_eq!(
        next.execute(b.candidate(), b"", 1, &g).err(),
        Some(Failure::Retired)
    );
    assert_eq!(collect_function_sigs_call_count(), 0);
}

#[test]
fn isolated_replacement_refuses_mixed_or_unproved_subjects() {
    let _guard = OTHER_WORKERS.lock().unwrap();
    let worker = pin();
    let mut owner = Controller::new(0);
    let mut tool = Subject::build(1, LINE);
    let old = tool.publish(&mut owner, &worker).unwrap();
    let mut bad = Subject::build(2, LINE);
    bad.cert.formal = None;
    assert_eq!(
        bad.publish(&mut owner, &worker).err(),
        Some(Failure::Worker)
    );
    assert_eq!(
        old.execute(tool.candidate(), b"", 1, &IoGrants::none())
            .err(),
        Some(Failure::Retired)
    );
    assert_eq!(
        bad.publish(&mut owner, &worker).err(),
        Some(Failure::Generation)
    );
    for (i, change) in ([
        |s: &mut Subject| {
            // Simulate an older file without a solver witness. Only the
            // compiler can set the witness during real verification.
            let mut data = serde_json::to_value(&s.cert).unwrap();
            data["capability"]
                .as_object_mut()
                .unwrap()
                .remove("solver_verified")
                .unwrap();
            s.cert = serde_json::from_value(data).unwrap();
            assert!(!s.cert.capability.solver_verified);
        },
        |s: &mut Subject| s.cert.schema_version = 8,
        |s: &mut Subject| s.cert.schema_version = 6,
        |s: &mut Subject| s.cert.effects_required.push("NetIO".into()),
        |s: &mut Subject| s.source = OTHER,
        |s: &mut Subject| s.source = "invalid",
    ] as [fn(&mut Subject); 6])
        .into_iter()
        .enumerate()
    {
        let mut bad = Subject::build(i as u64 + 3, LINE);
        change(&mut bad);
        assert_eq!(
            bad.publish(&mut owner, &worker).err(),
            Some(Failure::Worker)
        );
    }
    // Recompute the comparison digest around a fully valid v9/M1 record
    // whose code omits LF. The independent functional check must still fail.
    let ctx = CompilerContext::with_host_profile(ephemeral_host_profile());
    let obs = observe("pilot.sigil", OMIT, &ctx).unwrap();
    let c = obs.compilation();
    tool.cert = CertificateJson::new(
        c.source_name.clone(),
        OMIT,
        &c.wasm_inner,
        None,
        c.primary_module_name().map(str::to_owned),
        c.module_names.clone(),
        &c.capability_report,
        &c.ownership_report,
        &c.formal_security_report,
        c.effects_required.clone(),
    );
    tool.source = OMIT;
    tool.bytes = obs.artifact().unwrap().bytes().to_vec();
    tool.policy.generation = 10;
    tool.companion[11..19].copy_from_slice(&10u64.to_be_bytes());
    tool.companion[29..61].copy_from_slice(&Sha256::digest(&tool.bytes));
    assert_eq!(
        tool.publish(&mut owner, &worker).err(),
        Some(Failure::Worker)
    );
    let mut other = Subject::build(11, LINE);
    other.bytes[20] ^= 1;
    assert_eq!(
        other.publish(&mut owner, &worker).err(),
        Some(Failure::Companion)
    );
    other.policy.generation = 12;
    other.companion[11..19].copy_from_slice(&12u64.to_be_bytes());
    other.companion[29..61].copy_from_slice(&Sha256::digest(&other.bytes));
    assert_eq!(
        other.publish(&mut owner, &worker).err(),
        Some(Failure::Worker)
    );
}

#[test]
fn private_worker_is_pinned_before_use() {
    let _guard = OTHER_WORKERS.lock().unwrap();
    let parent = tempfile::tempdir().unwrap();
    let input = parent.path().join("release");
    let data = fs::read(BIN).unwrap();
    let hash: [u8; 32] = Sha256::digest(&data).into();
    fs::write(&input, &data).unwrap();
    #[cfg(target_os = "macos")]
    assert!(matches!(
        Worker::pin(&input, hash, parent.path(), MemoryBound::AddressSpace),
        Err(Failure::HostProfile)
    ));
    let mut wrong = hash;
    wrong[0] ^= 1;
    assert!(matches!(
        Worker::pin(&input, wrong, parent.path(), memory()),
        Err(Failure::Worker)
    ));
    let link = parent.path().join("link");
    std::os::unix::fs::symlink(&input, &link).unwrap();
    assert!(Worker::pin(&link, hash, parent.path(), memory()).is_err());
    let worker = Worker::pin(&input, hash, parent.path(), memory()).unwrap();
    let script = b"#!/bin/sh\nprintf 'not a worker'\n";
    fs::write(&input, script).unwrap();
    assert!(
        Worker::pin(
            &input,
            Sha256::digest(script).into(),
            parent.path(),
            memory()
        )
        .is_err()
    );
    let tool = Subject::build(1, LINE);
    let mut owner = Controller::new(0);
    let endpoint = tool.publish(&mut owner, &worker).unwrap();
    assert_eq!(
        endpoint
            .execute(tool.candidate(), b"a\nb", 4, &IoGrants::none())
            .unwrap()
            .output,
        b"a\n"
    );
    // Even a replacement in the trusted private staging area must fail.
    let staged = fs::read_dir(parent.path())
        .unwrap()
        .flatten()
        .map(|x| x.path())
        .find(|p| p.is_dir())
        .unwrap()
        .join("worker");
    let replacement = parent.path().join("damage");
    fs::write(&replacement, script).unwrap();
    fs::rename(replacement, staged).unwrap();
    assert_eq!(
        endpoint
            .execute(tool.candidate(), b"x", 2, &IoGrants::none())
            .err(),
        Some(Failure::Worker)
    );
}

#[test]
fn malformed_worker_frames_are_silent() {
    for frame in [vec![], b"SIGIL-W\x01".to_vec(), vec![0; 512]] {
        let mut p = Command::new(BIN)
            .stdin(Stdio::piped())
            .stdout(Stdio::piped())
            .stderr(Stdio::piped())
            .spawn()
            .unwrap();
        p.stdin.take().unwrap().write_all(&frame).unwrap();
        let out = p.wait_with_output().unwrap();
        assert!(!out.status.success());
        assert!(out.stdout.is_empty() && out.stderr.is_empty());
    }
}

#[test]
fn every_pilot_decision_matches_across_processes() {
    let binary = Path::new(BIN);
    let digest = Sha256::digest(fs::read(binary).unwrap());
    let worker = Worker::pin(binary, digest.into(), &std::env::temp_dir(), memory()).unwrap();
    let outcomes = std::thread::scope(|scope| {
        let worker = &worker;
        let threads = [("echo", ECHO), ("line", LINE), ("advance", OTHER)].map(|(name, source)| {
            scope.spawn(move || {
                let files = Files::signed();
                let key = signer();
                let mut owner = files.trust(worker,&key,REPORT).unwrap();
                let mut tool = Subject::build(1, source);
                tool.policy.max_budget = u64::MAX;
                tool.companion[21..29].copy_from_slice(&u64::MAX.to_be_bytes());
                reset_collect_function_sigs_counter();
                let approval=key.sign(&tool.message(&key,digest.into()));
                let endpoint = tool.signed(&mut owner,approval.as_ref()).unwrap();
                let mut completed = 0;
                let mut refused = 0;
                let mut times = Vec::new();
                for bytes in functional_inputs::inputs() {
                    let echo = tool.policy.contract == Contract::Echo;
                    let prefix = if echo {
                        &bytes[..]
                    } else {
                        bytes
                            .split_inclusive(|&b| b == 10)
                            .next()
                            .unwrap_or_default()
                    };
                    let charge = if echo {
                        0
                    } else {
                        prefix.len() as u64 + u64::from(!prefix.ends_with(b"\n"))
                    };
                    for budget in functional_inputs::budgets(&bytes, echo) {
                        let start = std::time::Instant::now();
                        let result =
                            endpoint.execute(tool.candidate(), &bytes, budget, &IoGrants::none());
                        let elapsed = start.elapsed().as_micros();
                        if !echo && budget <= bytes.len() as u64 {
                            assert_eq!(result.err(), Some(Failure::Policy));
                            refused += 1;
                        } else {
                            let actual = result.unwrap_or_else(|err| {
                                panic!("{name} case {} failed after {elapsed} us with {err:?}", completed + refused)
                            });
                            assert_eq!(actual.output, prefix);
                            assert_eq!(actual.fuel_consumed, charge);
                            times.push(elapsed);
                            completed += 1;
                        }
                    }
                }
                assert_eq!(collect_function_sigs_call_count(), 0);
                times.sort_unstable();
                let percentile = |p:usize| times[(p * times.len()).div_ceil(100) - 1];
                println!("{name} fresh workers, {completed} completions, microseconds p50 {} p95 {} maximum {}", percentile(50),percentile(95),percentile(100));
                (completed, refused)
            })
        });
        threads.map(|t| t.join().unwrap())
    });
    assert_eq!(outcomes, [(688, 0), (467, 565), (467, 565)]);
    println!("isolated worker sha256:{digest:x} signed decisions {outcomes:?}");
}

const DOMAIN: [u8; 32] = [0xb5; 32];

struct Files {
    state: tempfile::TempDir,
    trusted: tempfile::TempDir,
}

impl Files {
    fn empty() -> Self {
        use std::os::unix::fs::PermissionsExt;
        let dir = || {
            tempfile::Builder::new()
                .permissions(fs::Permissions::from_mode(0o700))
                .tempdir()
                .unwrap()
        };
        Self {
            state: dir(),
            trusted: dir(),
        }
    }
    fn new() -> Self {
        let f = Self::empty();
        DurableController::provision(&f.ledger(), &f.anchor(), DOMAIN).unwrap();
        f
    }

    fn ledger(&self) -> std::path::PathBuf {
        self.state.path().join("ledger")
    }
    fn anchor(&self) -> std::path::PathBuf {
        self.trusted.path().join("anchor")
    }

    fn open(&self, minimum: u64) -> Result<DurableController, Failure> {
        DurableController::open(&self.ledger(), &self.anchor(), DOMAIN, minimum)
    }
}

impl Subject {
    fn durable(
        &self,
        owner: &mut DurableController,
        worker: &Worker,
    ) -> Result<DurableEndpoint, Failure> {
        owner.begin(self.policy.generation)?.install_isolated(
            worker,
            self.policy,
            self.candidate(),
            &self.bytes,
            self.cert.clone(),
        )
    }
}

#[test]
fn durable_owner_excludes_contenders_and_recovers_after_process_exit() {
    // Run the same test as a subprocess. Exit without running Drop after
    // issuing a reservation. Never expose an initialization path here.
    if let (Some(ledger), Some(anchor)) = (
        std::env::var_os("SIGIL_TEST_LOCKED_LEDGER"),
        std::env::var_os("SIGIL_TEST_LOCKED_ANCHOR"),
    ) {
        let mut owner =
            match DurableController::open(Path::new(&ledger), Path::new(&anchor), DOMAIN, 0) {
                Err(Failure::Busy) => std::process::exit(71),
                other => other.unwrap(),
            };
        let _pending = owner.begin(19).unwrap();
        std::process::exit(72);
    }

    let f = Files::new();
    let contender = || {
        Command::new(std::env::current_exe().unwrap())
            .args([
                "--exact",
                "durable_owner_excludes_contenders_and_recovers_after_process_exit",
            ])
            .env("SIGIL_TEST_LOCKED_LEDGER", f.ledger())
            .env("SIGIL_TEST_LOCKED_ANCHOR", f.anchor())
            .output()
            .unwrap()
            .status
            .code()
    };
    let mut owner = f.open(0).unwrap();
    assert_eq!(f.open(0).err(), Some(Failure::Busy));
    assert_eq!(contender(), Some(71));
    let _ = owner.begin(5).unwrap();
    owner.withdraw();
    assert_eq!(contender(), Some(71));
    drop(owner);
    assert_eq!(contender(), Some(72));
    let mut recovered = f.open(19).unwrap();
    for old in [0, 5, 18, 19] {
        assert_eq!(recovered.begin(old).err(), Some(Failure::Generation));
    }
    let _ = recovered.begin(u64::MAX).unwrap();
    drop(recovered);
    let mut exhausted = f.open(u64::MAX).unwrap();
    for next in [0, 1, u64::MAX] {
        assert_eq!(exhausted.begin(next).err(), Some(Failure::Generation));
    }
}

#[test]
fn durable_copies_require_exact_role_tool_generation_and_floor() {
    use std::os::unix::fs::{PermissionsExt, symlink};
    let f = Files::new();
    let (l, a) = (f.ledger(), f.anchor());
    let zero = [fs::read(&l).unwrap(), fs::read(&a).unwrap()];
    assert!(DurableController::provision(&l, &a, DOMAIN).is_err());
    assert!(DurableController::open(&a, &l, DOMAIN, 0).is_err());
    assert!(DurableController::open(&l, &a, [1; 32], 0).is_err());
    assert!(
        DurableController::provision(&f.state.path().join("x"), &f.state.path().join("y"), DOMAIN)
            .is_err()
    );
    assert_eq!(f.open(1).err(), Some(Failure::Generation));
    let _ = f.open(0).unwrap().begin(10).unwrap();
    for (path, role, old) in [(&l, 2, &zero[0]), (&a, 1, &zero[1])] {
        let bytes = fs::read(path).unwrap();
        let mut expected = b"SIGIL-G\x01".to_vec();
        expected.push(role);
        expected.extend(DOMAIN);
        expected.extend(10u64.to_be_bytes());
        expected.extend(Sha256::digest(&expected));
        assert_eq!(bytes, expected);
        let fails = || assert_eq!(f.open(0).err(), Some(Failure::Persistence));
        for i in 0..bytes.len() {
            let mut bad = bytes.clone();
            bad[i] ^= 1;
            fs::write(path, bad).unwrap();
            fails();
            fs::write(path, &bytes[..i]).unwrap();
            fails();
        }
        fs::write(path, [bytes.as_slice(), b"x"].concat()).unwrap();
        fails();
        // Includes both possible mismatches after interrupted writes.
        fs::write(path, old).unwrap();
        fails();
        fs::write(path, &bytes).unwrap();
        fs::set_permissions(path, fs::Permissions::from_mode(0o640)).unwrap();
        fails();
        fs::set_permissions(path, fs::Permissions::from_mode(0o600)).unwrap();
        let alias = path.with_extension("copy");
        fs::hard_link(path, &alias).unwrap();
        fails();
        fs::remove_file(path).unwrap();
        fails();
        assert!(!path.exists());
        symlink(&alias, path).unwrap();
        fails();
        fs::remove_file(path).unwrap();
        fs::rename(alias, path).unwrap();
        f.open(10).unwrap();
    }
    fs::write(&l, &zero[0]).unwrap();
    fs::write(&a, &zero[1]).unwrap();
    assert_eq!(f.open(10).err(), Some(Failure::Generation));
}

#[test]
fn durable_replacement_drains_retires_and_latches_storage_faults() {
    let _guard = OTHER_WORKERS.lock().unwrap();
    let f = Files::new();
    let mut owner = f.open(0).unwrap();
    let w = pin();
    let a = Subject::build(1, LINE);
    let first = a.durable(&mut owner, &w).unwrap();
    let invoke = |ep: &DurableEndpoint, tool: &Subject| {
        ep.execute(tool.candidate(), b"ok\nz", 5, &IoGrants::none())
    };
    assert_eq!(invoke(&first, &a).unwrap().output, b"ok\n");
    assert_eq!(owner.begin(1).err(), Some(Failure::Generation));
    assert_eq!(invoke(&first, &a).err(), Some(Failure::Retired));
    let mut b = Subject::build(2, OTHER);
    b.cert.formal = None;
    assert_eq!(b.durable(&mut owner, &w).err(), Some(Failure::Worker));
    drop(owner);
    let mut owner = f.open(2).unwrap();
    assert_eq!(owner.begin(2).err(), Some(Failure::Generation));
    let c = Subject::build(3, OTHER);
    let next = c.durable(&mut owner, &w).unwrap();
    assert_eq!(invoke(&first, &a).err(), Some(Failure::Retired));
    assert_eq!(invoke(&next, &c).unwrap().output, b"ok\n");
    // A byte-identical replacement changes the locked file identity.
    let moved = f.ledger().with_extension("old");
    fs::rename(f.ledger(), &moved).unwrap();
    fs::copy(&moved, f.ledger()).unwrap();
    assert_eq!(invoke(&next, &c).err(), Some(Failure::Persistence));
    fs::rename(&moved, f.ledger()).unwrap();
    assert_eq!(invoke(&next, &c).err(), Some(Failure::Persistence));
    assert_eq!(owner.begin(4).err(), Some(Failure::Persistence));
    drop(owner);
    assert_eq!(invoke(&next, &c).err(), Some(Failure::Retired));
    let mut owner = f.open(3).unwrap();
    let pending = owner.begin(4).unwrap();
    let d = Subject::build(4, LINE);
    fs::write(f.anchor(), b"").unwrap();
    assert_eq!(
        pending
            .install_isolated(&w, d.policy, d.candidate(), &d.bytes, d.cert.clone())
            .err(),
        Some(Failure::Persistence)
    );
}

// Simulated trusted operator for the fixed fixtures. The final report is
// checked separately after the supervisor has published it.
const REPORT: [u8; 32] = [0x47; 32];
use ring::signature::{Ed25519KeyPair, KeyPair};

fn signer() -> Ed25519KeyPair {
    let key = Ed25519KeyPair::generate_pkcs8(&ring::rand::SystemRandom::new()).unwrap();
    Ed25519KeyPair::from_pkcs8(key.as_ref()).unwrap()
}

fn public(key: &Ed25519KeyPair) -> [u8; 32] {
    key.public_key().as_ref().try_into().unwrap()
}

impl Files {
    fn signed() -> Self {
        let f = Self::empty();
        SignedController::provision(&f.ledger(), &f.anchor(), DOMAIN).unwrap();
        f
    }

    fn trust(
        &self,
        worker: &Worker,
        key: &Ed25519KeyPair,
        report: [u8; 32],
    ) -> Result<SignedController, Failure> {
        SignedController::open(
            &self.ledger(),
            &self.anchor(),
            DOMAIN,
            0,
            worker.clone(),
            public(key),
            report,
        )
    }
}

impl Subject {
    fn message(&self, key: &Ed25519KeyPair, worker: [u8; 32]) -> Vec<u8> {
        let mut cert = self.cert.clone();
        cert.capability.z3_rlimit_consumed = None;
        cert.capability.z3_cache_hits = 0;
        cert.capability.z3_cache_misses = 0;
        let mut m = b"SIGIL-APPROVAL\x01".to_vec();
        m.push(if cfg!(target_os = "macos") { 1 } else { 2 });
        m.extend(public(key));
        m.extend(DOMAIN);
        m.extend(REPORT);
        m.extend(worker);
        m.extend(ephemeral_host_profile().fingerprint());
        m.extend(Sha256::digest(b"pilot.sigil"));
        m.extend(Sha256::digest(self.source.as_bytes()));
        m.extend(Sha256::digest(serde_json::to_vec(&cert).unwrap()));
        m.extend(&self.companion);
        assert_eq!(m.len(), 461);
        m
    }

    fn signed(&self, owner: &mut SignedController, sig: &[u8]) -> Result<SignedEndpoint, Failure> {
        owner
            .begin(self.policy)?
            .install(self.candidate(), &self.bytes, self.cert.clone(), sig)
    }
}

#[test]
fn signed_approval_rejects_substitutions_and_never_downgrades() {
    let _guard = OTHER_WORKERS.lock().unwrap();
    let key = signer();
    let other = signer();
    let worker = pin();
    let digest: [u8; 32] = Sha256::digest(fs::read(BIN).unwrap()).into();
    let f = Files::signed();
    assert_eq!(f.open(0).err(), Some(Failure::Persistence));
    assert_eq!(
        Files::new().trust(&worker, &key, REPORT).err(),
        Some(Failure::Persistence)
    );
    assert_eq!(
        f.trust(&worker, &key, [0; 32]).err(),
        Some(Failure::Approval)
    );
    let mut owner = f.trust(&worker, &key, REPORT).unwrap();
    let mut tool = Subject::build(1, LINE);
    let sig = key.sign(&tool.message(&key, digest));
    tool.cert.capability.z3_cache_misses = 41;
    let first = tool.signed(&mut owner, sig.as_ref()).unwrap();
    let invoke = |ep: &SignedEndpoint, t: &Subject| {
        ep.execute(t.candidate(), b"hello\nz", 8, &IoGrants::none())
    };
    assert_eq!(invoke(&first, &tool).unwrap().output, b"hello\n");
    let grants = IoGrants {
        time: vec![sigil_runtime::TimeGrant::Frozen(1)],
        ..IoGrants::none()
    };
    assert_eq!(
        first.execute(tool.candidate(), b"x", 2, &grants).err(),
        Some(Failure::Grants)
    );
    let mut next = Subject::build(2, OTHER);
    assert_eq!(
        next.signed(&mut owner, sig.as_ref()).err(),
        Some(Failure::Approval)
    );
    assert_eq!(invoke(&first, &tool).err(), Some(Failure::Retired));
    assert_eq!(
        next.signed(&mut owner, sig.as_ref()).err(),
        Some(Failure::Generation)
    );
    // Mutate every byte of the operator's intended message, including
    // worker, provider, source graph, report, certificate, FCP and limits.
    for i in 0..461 {
        next.policy.generation += 1;
        next.companion[11..19].copy_from_slice(&next.policy.generation.to_be_bytes());
        let mut m = next.message(&key, digest);
        m[i] ^= 1;
        assert_eq!(
            next.signed(&mut owner, key.sign(&m).as_ref()).err(),
            Some(Failure::Approval),
            "position {i}"
        );
    }
    for size in [0, 63, 64, 65] {
        next.policy.generation += 1;
        next.companion[11..19].copy_from_slice(&next.policy.generation.to_be_bytes());
        assert_eq!(
            next.signed(&mut owner, &vec![1u8; size]).err(),
            Some(Failure::Approval)
        );
    }
    drop(owner);
    assert_eq!(f.open(0).err(), Some(Failure::Persistence));
    for (trusted, report) in [(&other, REPORT), (&key, [0x19; 32])] {
        let mut changed = f.trust(&worker, trusted, report).unwrap();
        next.policy.generation += 1;
        next.companion[11..19].copy_from_slice(&next.policy.generation.to_be_bytes());
        let sig = key.sign(&next.message(&key, digest));
        assert_eq!(
            next.signed(&mut changed, sig.as_ref()).err(),
            Some(Failure::Approval)
        );
    }
    let mut owner = f.trust(&worker, &other, REPORT).unwrap();
    let last = Subject::build(500, OTHER);
    let ep = last
        .signed(
            &mut owner,
            other.sign(&last.message(&other, digest)).as_ref(),
        )
        .unwrap();
    assert_eq!(invoke(&ep, &last).unwrap().output, b"hello\n");
    owner.withdraw();
    assert_eq!(invoke(&ep, &last).err(), Some(Failure::Retired));
}

#[test]
fn valid_approval_cannot_override_security_or_unproved_output() {
    let _guard = OTHER_WORKERS.lock().unwrap();
    let key = signer();
    let worker = pin();
    let digest: [u8; 32] = Sha256::digest(fs::read(BIN).unwrap()).into();
    let f = Files::signed();
    let mut owner = f.trust(&worker, &key, REPORT).unwrap();
    let mut bad = Subject::build(1, LINE);
    bad.cert.formal = None;
    let signed = key.sign(&bad.message(&key, digest));
    assert_eq!(
        bad.signed(&mut owner, signed.as_ref()).err(),
        Some(Failure::Worker)
    );
    let mut edit = Subject::build(2, LINE);
    let ctx = CompilerContext::with_host_profile(ephemeral_host_profile());
    let observed = observe("pilot.sigil", OMIT, &ctx).unwrap();
    let c = observed.compilation();
    edit.source = OMIT;
    edit.cert = CertificateJson::new(
        c.source_name.clone(),
        OMIT,
        &c.wasm_inner,
        None,
        c.primary_module_name().map(str::to_owned),
        c.module_names.clone(),
        &c.capability_report,
        &c.ownership_report,
        &c.formal_security_report,
        c.effects_required.clone(),
    );
    edit.bytes = observed.artifact().unwrap().bytes().to_vec();
    edit.companion[29..61].copy_from_slice(&Sha256::digest(&edit.bytes));
    let signed = key.sign(&edit.message(&key, digest));
    assert_eq!(
        edit.signed(&mut owner, signed.as_ref()).err(),
        Some(Failure::Worker)
    );
}
