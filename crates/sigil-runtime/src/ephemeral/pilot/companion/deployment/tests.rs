//! Deployment lifecycle checks for the grantless pilot. Failed reloads must
//! retire the old tool, and withdrawal must drain readers already admitted.

use super::super::{CompilerContext, Contract, Policy, ephemeral_host_profile, observe};
use super::*;
use sigil_compiler::{
    certificate::{ArtifactFingerprint, CapabilityReportJson},
    type_check::{collect_function_sigs_call_count, reset_collect_function_sigs_counter},
};
use std::sync::mpsc;
use std::time::{Duration, Instant};

const LINE: &str =
    include_str!("../../../../../../../docs/formal/functional/fixtures/first_line.sigil");
const OTHER: &str =
    include_str!("../../../../../../../docs/formal/functional/pilot/advance_first.sigil");

fn capture(text: &str) -> Observation {
    let ctx = CompilerContext::with_host_profile(ephemeral_host_profile());
    observe("pilot.sigil", text, &ctx).expect("the first-line test sources compile")
}

fn choose(generation: u64) -> Review {
    Review::new(
        Policy {
            generation,
            contract: Contract::FirstLine,
            max_public_bytes: 4,
            max_budget: 5,
        },
        capture(LINE),
    )
    .expect("the fixture satisfies its first-line policy")
}

fn request(companion: &[u8]) -> Candidate<'_> {
    Candidate {
        name: "pilot.sigil",
        source: LINE,
        companion,
    }
}

fn publish(owner: &mut Controller, generation: u64) -> (Endpoint, Vec<u8>) {
    let pending = owner
        .begin(generation)
        .expect("the published generation increases");
    let review = choose(generation);
    let bytes = review.companion().to_vec();
    let cert = certificate(&capture(LINE));
    let endpoint = pending
        .install(review, &bytes, cert)
        .expect("the compiler and review agree on the fixture");
    (endpoint, bytes)
}

fn call(handle: &Endpoint, companion: &[u8]) -> Result<ToolResult> {
    handle.execute(request(companion), b"a\nb", 4, &IoGrants::none())
}

#[test]
fn generations_fail_closed_on_reload_interruption_and_drop() {
    let mut owner = Controller::new(5);
    assert!(matches!(owner.begin(5), Err(Failure::Generation)));
    let (a, old) = publish(&mut owner, 6);
    assert_eq!(
        call(&a, &old).expect("generation six is active").output,
        b"a\n"
    );
    let b = a.clone();
    {
        let _cancelled = owner.begin(7).expect("generation seven is fresh");
        assert_eq!(call(&b, &old).err(), Some(Failure::Retired));
    }
    assert!(matches!(owner.begin(7), Err(Failure::Generation)));
    let (c, bytes) = publish(&mut owner, 8);
    assert_eq!(call(&a, &bytes).err(), Some(Failure::Retired));
    assert_eq!(call(&c, &old).err(), Some(Failure::Companion));
    assert_eq!(
        call(&c, &bytes).expect("generation eight is active").output,
        b"a\n"
    );
    assert!(matches!(owner.begin(6), Err(Failure::Generation)));
    assert_eq!(call(&c, &bytes).err(), Some(Failure::Retired));
    assert!(matches!(owner.begin(8), Err(Failure::Generation)));
    let (d, current) = publish(&mut owner, 9);
    let pending = owner.begin(10).expect("generation ten is fresh");
    assert!(matches!(
        pending.install(choose(10), &current, certificate(&capture(LINE))),
        Err(Failure::Companion)
    ));
    assert_eq!(call(&d, &current).err(), Some(Failure::Retired));
    assert!(matches!(owner.begin(10), Err(Failure::Generation)));
    let pending = owner.begin(11).expect("generation eleven is fresh");
    assert!(matches!(
        pending.install(choose(9), &current, certificate(&capture(LINE))),
        Err(Failure::Generation)
    ));
    let (last, data) = publish(&mut owner, u64::MAX);
    assert_eq!(
        call(&last, &data)
            .expect("the maximum generation is valid once")
            .output,
        b"a\n"
    );
    assert!(matches!(owner.begin(0), Err(Failure::Generation)));
    assert_eq!(call(&last, &data).err(), Some(Failure::Retired));
    assert!(matches!(owner.begin(u64::MAX), Err(Failure::Generation)));
    let (abandoned, data) = publish(&mut Controller::new(0), 1);
    assert_eq!(call(&abandoned, &data).err(), Some(Failure::Retired));
}

#[test]
fn certificate_must_match_before_publication_and_at_use() {
    let mut owner = Controller::new(0);
    let cert = certificate(&capture(LINE));
    let changes: &[fn(&mut CertificateJson)] = &[
        |c| c.schema_version = 8,
        |c| c.schema_version = 6,
        |c| c.compiler_version.push('x'),
        |c| c.source_name.push('x'),
        |c| c.source_fingerprint.algorithm.clear(),
        |c| c.source_fingerprint.hash.clear(),
        |c| c.source_fingerprint.bytes += 1,
        |c| c.wasm_inner_fingerprint.algorithm.clear(),
        |c| c.wasm_inner_fingerprint.hash.clear(),
        |c| c.wasm_inner_fingerprint.bytes += 1,
        |c| c.wasm_outer_fingerprint = Some(ArtifactFingerprint::new(&[])),
        |c| c.primary_module = None,
        |c| c.module_names.clear(),
        |c| c.capability.verified_functions += 1,
        |c| c.capability.checked_blocks += 1,
        |c| c.capability.checked_sites += 1,
        |c| {
            c.capability = CapabilityReportJson {
                solver_verified: false,
                ..c.capability
            }
        },
        |c| c.ownership.verified_functions += 1,
        |c| c.ownership.linear_values_checked += 1,
        |c| c.ownership.move_sites += 1,
        |c| c.effects_required.push("NetIO".into()),
        |c| c.formal = None,
        |c| {
            c.formal
                .as_mut()
                .expect("the original certificate includes v9 evidence")
                .model_version = 8
        },
        |c| {
            c.formal
                .as_mut()
                .expect("the original certificate includes v9 evidence")
                .checker_source_fingerprint
                .clear()
        },
        |c| {
            c.formal
                .as_mut()
                .expect("the original certificate includes v9 evidence")
                .csir_fingerprint
                .clear()
        },
        |c| {
            c.formal
                .as_mut()
                .expect("the original certificate includes v9 evidence")
                .checked_nodes += 1
        },
        |c| *c = certificate(&capture(OTHER)),
    ];
    for (i, change) in changes.iter().enumerate() {
        let generation = 2 * i as u64 + 1;
        let (old, old_bytes) = publish(&mut owner, generation);
        let pending = owner
            .begin(generation + 1)
            .expect("each mutation uses a new generation");
        let review = choose(generation + 1);
        let bytes = review.companion().to_vec();
        let mut different = cert.clone();
        change(&mut different);
        assert_eq!(
            pending.install(review, &bytes, different).err(),
            Some(Failure::Certificate),
            "case {i}"
        );
        assert_eq!(call(&old, &old_bytes).err(), Some(Failure::Retired));
        assert!(owner.active.is_none());
    }

    let pending = owner
        .begin(100)
        .expect("the control follows every mutation");
    let review = choose(100);
    let bytes = review.companion().to_vec();
    let mut metrics = cert;
    metrics.capability.z3_cache_hits = u64::MAX;
    metrics.capability.z3_cache_misses = 10;
    metrics.capability.z3_rlimit_consumed = Some(0);
    reset_collect_function_sigs_counter();
    let endpoint = pending
        .install(review, &bytes, metrics)
        .expect("telemetry changes leave the proof intact");
    assert_eq!(collect_function_sigs_call_count(), 1);
    assert_eq!(
        call(&endpoint, &bytes)
            .expect("the control generation is active")
            .output,
        b"a\n"
    );
    assert_eq!(collect_function_sigs_call_count(), 2);

    // Simulate stale retained evidence inside the private slot. The same
    // call with a warm module must still run the compiler and refuse.
    let slot = owner
        .active
        .as_ref()
        .expect("successful installation has an active slot");
    slot.installed
        .write()
        .expect("the active slot has a healthy lock")
        .as_mut()
        .expect("the active slot holds a program")
        .certificate
        .formal = None;
    assert_eq!(call(&endpoint, &bytes).err(), Some(Failure::Certificate));
    assert_eq!(collect_function_sigs_call_count(), 3);
}

#[test]
fn deployment_never_falls_back_to_unreviewed_execution() {
    let mut owner = Controller::new(0);
    let (endpoint, bytes) = publish(&mut owner, 1);
    let req = request(&bytes);
    let g = IoGrants::none();
    reset_collect_function_sigs_counter();
    for grants in crate::ephemeral::pilot::tests::nonempty_grants() {
        assert_eq!(
            endpoint.execute(req, b"a", 5, &grants).err(),
            Some(Failure::Grants)
        );
    }
    assert_eq!(
        endpoint.execute(req, b"\n", 1, &g).err(),
        Some(Failure::Policy)
    );
    assert_eq!(
        endpoint.execute(req, b"x", 6, &g).err(),
        Some(Failure::Policy)
    );
    assert_eq!(
        endpoint.execute(req, b"abcde", 5, &g).err(),
        Some(Failure::Policy)
    );
    assert_eq!(
        endpoint.execute(req, &[0; 4097], 5, &g).err(),
        Some(Failure::InputSize)
    );
    assert_eq!(call(&endpoint, &[]).err(), Some(Failure::Companion));
    assert_eq!(
        endpoint
            .execute(
                Candidate {
                    source: OTHER,
                    ..req
                },
                b"x",
                5,
                &g
            )
            .err(),
        Some(Failure::Subject)
    );
    assert_eq!(collect_function_sigs_call_count(), 0);
    let slot = endpoint
        .0
        .upgrade()
        .expect("the owner still holds the published slot");
    let poisoned = std::panic::catch_unwind(|| {
        let _exclusive = slot
            .installed
            .write()
            .expect("the slot is healthy before simulating interruption");
        panic!("simulate interrupted write");
    });
    assert!(poisoned.is_err());
    assert_eq!(call(&endpoint, &bytes).err(), Some(Failure::Retired));
    owner.withdraw();
    assert_eq!(call(&endpoint, &bytes).err(), Some(Failure::Retired));
}

#[test]
fn withdrawal_drains_existing_call_and_closes_new_arrivals() {
    let mut owner = Controller::new(0);
    let (old, bytes) = publish(&mut owner, 1);
    let slot = old
        .0
        .upgrade()
        .expect("the owner holds the old slot until withdrawal");
    let (admitted, ready) = mpsc::channel();
    let (release, wait) = mpsc::channel();
    let (retired, done) = mpsc::channel();
    let timeout = Duration::from_secs(10);
    std::thread::scope(|scope| {
        let old_call = old.clone();
        let req = request(&bytes);
        let task = scope.spawn(move || {
            old_call.with_current(|live| {
                admitted
                    .send(())
                    .expect("the withdrawal test is waiting for admission");
                wait.recv_timeout(timeout)
                    .expect("the test releases the admitted call");
                live.run(req, b"x\n", 3, &IoGrants::none())
            })
        });
        ready
            .recv_timeout(timeout)
            .expect("the call should acquire its reader");
        let writer = scope.spawn(|| {
            owner.withdraw();
            retired
                .send(())
                .expect("the withdrawal test is waiting for retirement");
        });
        let limit = Instant::now() + timeout;
        while !slot.retiring.load(Ordering::SeqCst) {
            assert!(Instant::now() < limit);
            std::thread::yield_now();
        }
        assert_eq!(done.try_recv(), Err(mpsc::TryRecvError::Empty));
        reset_collect_function_sigs_counter();
        assert_eq!(call(&old, &bytes).err(), Some(Failure::Retired));
        assert_eq!(collect_function_sigs_call_count(), 0);
        release
            .send(())
            .expect("the admitted reader is still waiting");
        assert_eq!(
            task.join()
                .expect("the admitted reader finished")
                .expect("the admitted call survived withdrawal")
                .output,
            b"x\n"
        );
        writer.join().expect("the withdrawal thread finished");
        done.recv_timeout(timeout)
            .expect("withdrawal drained the reader");
    });
    assert!(
        slot.installed
            .read()
            .expect("normal retirement leaves a healthy lock")
            .is_none()
    );
    let (new, data) = publish(&mut owner, 2);
    assert_eq!(call(&old, &data).err(), Some(Failure::Retired));
    assert_eq!(call(&new, &bytes).err(), Some(Failure::Companion));
    assert_eq!(
        call(&new, &data)
            .expect("the replacement generation is active")
            .output,
        b"a\n"
    );
    owner.withdraw();
    owner.withdraw();
    assert_eq!(call(&new, &data).err(), Some(Failure::Retired));
}
