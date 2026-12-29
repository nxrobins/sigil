//! Negative controls for the restricted launcher. Modified modules are
//! only inspected. All executed images are from verified observations.

use super::*;
use crate::{
    CapGrant, FsGrant, FsWriteGrant, KvGrant, KvWriteGrant, NetGrant, RandomGrant, SecretGrant,
    TimeGrant, Z3Grant, execute_ephemeral,
};
use companion::{Candidate, Policy, Review};
use sigil_compiler::{CompilerContext, functional::observe};

const ECHO: &str = include_str!("../../../../../tools/task001_echo.sigil");
const LINE: &str = include_str!("../../../../../docs/formal/functional/fixtures/first_line.sigil");
const ADVANCE: &str =
    include_str!("../../../../../docs/formal/functional/pilot/advance_first.sigil");
const OMIT: &str = include_str!("../../../../../docs/formal/functional/fixtures/omit_lf.sigil");
const EMPTY: &str = include_str!("../../../../../docs/formal/functional/fixtures/empty.sigil");
const STUCK: &str = include_str!("../../../../../docs/formal/functional/fixtures/stuck.sigil");

fn capture(source: &str) -> Observation {
    observe(
        "pilot.sigil",
        source,
        &CompilerContext::with_host_profile(ephemeral_host_profile()),
    )
    .expect("security checks pass for these fixtures")
}

#[test]
fn recompiles_at_use_including_warm_hits_and_refusals() {
    use sigil_compiler::type_check::{
        collect_function_sigs_call_count, reset_collect_function_sigs_counter,
    };

    let grants = IoGrants::none();
    for (src, budget, refusal) in [
        (LINE, 1, None),
        (LINE, 1, None),
        (LINE, 0, Some(Failure::FuelExhausted { consumed: 0 })),
        (OMIT, 1, Some(Failure::UnknownImage)),
    ] {
        let observed = capture(src);
        reset_collect_function_sigs_counter();
        let result = execute(Contract::FirstLine, observed, b"\n", budget, &grants);
        assert_eq!(collect_function_sigs_call_count(), 1);
        assert_eq!(result.err(), refusal);
    }
    let observed = capture(LINE);
    reset_collect_function_sigs_counter();
    let result = execute(
        Contract::FirstLine,
        observed,
        &[0; MAX_INPUT + 1],
        1,
        &grants,
    );
    assert_eq!(result.err(), Some(Failure::InputSize));
    assert_eq!(collect_function_sigs_call_count(), 0);
}

#[test]
fn complete_section_tuple_is_the_cache_precondition() {
    let cases = [
        (Contract::Echo, ECHO),
        (Contract::FirstLine, LINE),
        (Contract::FirstLine, ADVANCE),
    ];
    let mut changes = 0;
    for (contract, src) in cases {
        let obs = capture(src);
        let record = obs.artifact().expect("record");
        let stages = record.lowering_sections();
        let image = obs.compilation().wasm_inner.as_slice();
        let selected = select(contract, stages, image).expect("matches its own row");
        assert_eq!(selected.as_ptr(), image.as_ptr());
        for (i, stage) in stages.iter().enumerate() {
            let mut altered = stage.to_vec();
            for pos in 0..stage.len() {
                altered[pos] ^= 1;
                let mut changed = stages;
                changed[i] = &altered;
                assert_eq!(
                    select(contract, changed, changed[4]),
                    Err(Failure::UnknownImage)
                );
                altered[pos] ^= 1;
                changes += 1;
            }
            altered.push(0);
            let mut changed = stages;
            changed[i] = &altered;
            assert!(select(contract, changed, changed[4]).is_err());
        }
        for (_, other) in cases {
            if src == other {
                continue;
            }
            let other = capture(other).artifact().expect("other row");
            let fields = other.lowering_sections();
            assert!(select(contract, stages, fields[4]).is_err());
            for i in [0, 1, 2, 4] {
                let mut splice = stages;
                splice[i] = fields[i];
                assert!(select(contract, splice, splice[4]).is_err());
            }
        }
    }
    assert_eq!(changes, 9381);
}

#[test]
fn legacy_profile_and_fallback_selection_never_qualify() {
    for raw in [ECHO_WASM, LINE_WASM, ADVANCE_WASM] {
        check_binary(raw).expect("approved binary");
        let flip = |needle: &[u8], offset: usize| {
            let pos = raw
                .windows(needle.len())
                .position(|w| w == needle)
                .expect("edit location");
            let mut modified = raw.to_vec();
            modified[pos + offset] ^= 1;
            modified
        };
        let absent = &raw[..raw.len() - 57];
        assert_eq!(check_binary(absent), Err(Failure::HostProfile));
        assert_eq!(
            check_binary(&flip(HOST_PROFILE_SECTION.as_bytes(), 0)),
            Err(Failure::HostProfile)
        );
        assert_eq!(
            check_binary(&flip(&raw[raw.len() - 36..], 35)),
            Err(Failure::HostProfile)
        );
        let name = ENTRY_NAME.as_bytes();
        assert_eq!(check_binary(&flip(name, 0)), Err(Failure::UnknownImage));
        assert_eq!(
            check_binary(&flip(name, name.len() + 1)),
            Err(Failure::UnknownImage)
        );
        let trailing = [raw, &raw[raw.len() - 57..]].concat();
        assert!(check_binary(&trailing).is_err());
    }
    assert!(check_binary(b"(module)").is_err());
    assert!(check_binary(&[]).is_err());
}

#[test]
fn unsupported_source_and_wrong_contract_are_distinct_from_exhaustion() {
    for (c, src) in [
        (Contract::Echo, LINE),
        (Contract::Echo, ADVANCE),
        (Contract::FirstLine, ECHO),
        (Contract::FirstLine, OMIT),
        (Contract::FirstLine, EMPTY),
        (Contract::FirstLine, STUCK),
    ] {
        let obs = capture(src);
        assert!(obs.artifact().is_ok());
        assert_eq!(
            execute(c, obs, b"\n", 2, &IoGrants::none()).expect_err("wrong subject"),
            Failure::UnknownImage
        );
    }
    let legacy = observe("pilot.sigil", ECHO, &CompilerContext::default()).expect("legacy checks");
    assert_eq!(
        execute(Contract::Echo, legacy, &[], 0, &IoGrants::none()).expect_err("unbound"),
        Failure::Capture(CaptureError::HostProfile)
    );
    assert_eq!(
        execute(
            Contract::Echo,
            capture(ECHO),
            &[0; MAX_INPUT + 1],
            0,
            &IoGrants::none()
        )
        .expect_err("outside domain"),
        Failure::InputSize
    );
}

#[path = "../../../tests/support/functional_grants.rs"]
mod functional_grants;

pub(super) fn nonempty_grants() -> impl Iterator<Item = IoGrants> {
    functional_grants::grant_cases().into_iter().map(|(_, g)| g)
}

#[test]
fn every_grant_category_refuses_before_execution() {
    let review =
        Review::new(policy(Contract::Echo), capture(ECHO)).expect("echo meets the test policy");
    for g in nonempty_grants() {
        let observation = capture(ECHO);
        sigil_compiler::type_check::reset_collect_function_sigs_counter();
        assert_eq!(
            execute(Contract::Echo, observation, b"x", 1, &g).expect_err("nonempty grants"),
            Failure::Grants
        );
        assert_eq!(
            review.execute(request(ECHO, &review), b"x", 1, &g).err(),
            Some(Failure::Grants)
        );
        assert_eq!(
            sigil_compiler::type_check::collect_function_sigs_call_count(),
            0
        );
    }
}

fn policy(contract: Contract) -> Policy {
    Policy {
        contract,
        generation: 1,
        max_public_bytes: 4,
        max_budget: 5,
    }
}

fn request<'a>(source: &'a str, review: &'a Review) -> Candidate<'a> {
    Candidate {
        name: "pilot.sigil",
        source,
        companion: review.companion(),
    }
}

#[test]
fn companion_refuses_all_changed_bytes_lengths_and_missing_evidence() {
    use sigil_compiler::type_check::{
        collect_function_sigs_call_count, reset_collect_function_sigs_counter,
    };
    let review =
        Review::new(policy(Contract::Echo), capture(ECHO)).expect("echo meets the test policy");
    let bytes = review.companion();
    assert_eq!(bytes.len(), 189);
    let check = |companion: &[u8]| {
        review.execute(
            Candidate {
                companion,
                ..request(ECHO, &review)
            },
            b"x",
            0,
            &IoGrants::none(),
        )
    };
    reset_collect_function_sigs_counter();
    let mut changed = bytes.to_vec();
    for i in 0..bytes.len() {
        changed[i] ^= 1;
        assert_eq!(check(&changed).err(), Some(Failure::Companion));
        changed[i] ^= 1;
        assert_eq!(check(&bytes[..i]).err(), Some(Failure::Companion));
    }
    changed.push(0);
    assert_eq!(check(&changed).err(), Some(Failure::Companion));
    assert_eq!(check(&vec![0; 1 << 20]).err(), Some(Failure::Companion));
    assert_eq!(collect_function_sigs_call_count(), 0);
    for n in 1..=2 {
        assert_eq!(
            check(bytes)
                .expect("the intact companion permits echo")
                .output,
            b"x"
        );
        assert_eq!(collect_function_sigs_call_count(), n);
    }
}

#[test]
fn reviewed_program_binds_exact_source_contract_and_generation() {
    let p = policy(Contract::FirstLine);
    let review = Review::new(p, capture(LINE)).expect("first line meets the test policy");
    let none = IoGrants::none();
    let req = request(LINE, &review);
    let call = |candidate: Candidate<'_>| review.execute(candidate, b"a\nx", 5, &none);
    assert_eq!(
        call(req).expect("the original request is valid").output,
        b"a\n"
    );
    assert_eq!(
        call(Candidate {
            name: "other.sigil",
            ..req
        })
        .err(),
        Some(Failure::Subject)
    );
    let comment = format!("{LINE}\n// same instructions\n");
    assert_eq!(
        capture(&comment).compilation().wasm_inner,
        capture(LINE).compilation().wasm_inner
    );
    for source in [ADVANCE, comment.as_str()] {
        let other = Review::new(p, capture(source))
            .expect("the alternate source is independently reviewable");
        assert_ne!(review.companion(), other.companion());
        assert_eq!(
            call(request(source, &other)).err(),
            Some(Failure::Companion)
        );
        assert_eq!(call(request(source, &review)).err(), Some(Failure::Subject));
        assert_eq!(
            other
                .execute(request(source, &other), b"a\nx", 5, &none)
                .expect("the alternate request has its own approval")
                .output,
            b"a\n"
        );
    }
    for q in [
        Policy { generation: 2, ..p },
        Policy {
            max_public_bytes: 3,
            ..p
        },
        Policy { max_budget: 6, ..p },
    ] {
        let other = Review::new(q, capture(LINE)).expect("the changed policy covers the fixture");
        assert_eq!(
            other.execute(req, b"a\nx", 5, &none).err(),
            Some(Failure::Companion)
        );
        assert_eq!(call(request(LINE, &other)).err(), Some(Failure::Companion));
    }
    for wrong in [OMIT, ECHO, STUCK, EMPTY] {
        assert!(matches!(
            Review::new(p, capture(wrong)),
            Err(Failure::UnknownImage)
        ));
    }
    let secret = "module ex; fn f(x: bool @SecretCT) -> i64 @SecretCT {
        if x { return 1; } else { return 1; }
    }";
    let host = CompilerContext::with_host_profile(ephemeral_host_profile());
    let reject = observe("pilot.sigil", secret, &host)
        .err()
        .expect("secret-dependent branching must fail compilation");
    assert!(
        reject
            .diagnostics()
            .iter()
            .any(|d| d.code().as_str() == "T020")
    );
    assert_eq!(call(request(secret, &review)).err(), Some(Failure::Subject));
    let legacy = observe("pilot.sigil", LINE, &CompilerContext::default())
        .expect("ordinary compilation accepts the legacy host");
    assert!(matches!(
        Review::new(p, legacy),
        Err(Failure::Capture(CaptureError::HostProfile))
    ));
}

#[test]
fn reviewed_policy_enforces_the_whole_completion_domain() {
    let p = policy(Contract::FirstLine);
    for invalid in [
        Policy { generation: 0, ..p },
        Policy {
            max_public_bytes: 4097,
            max_budget: u64::MAX,
            ..p
        },
        Policy { max_budget: 4, ..p },
    ] {
        assert!(matches!(
            Review::new(invalid, capture(LINE)),
            Err(Failure::Policy)
        ));
    }
    let review =
        Review::new(p, capture(LINE)).expect("the test policy covers all four-byte inputs");
    let call = |input: &[u8], budget| {
        review.execute(request(LINE, &review), input, budget, &IoGrants::none())
    };
    assert_eq!(call(b"", 0).err(), Some(Failure::Policy));
    assert_eq!(
        call(b"", 1)
            .expect("one unit covers an empty input")
            .fuel_consumed,
        1
    );
    assert_eq!(call(b"abcde", 5).err(), Some(Failure::Policy));
    assert_eq!(call(b"abcd", 6).err(), Some(Failure::Policy));
    assert_eq!(
        call(b"abcd", 5)
            .expect("five units cover four bytes without LF")
            .output,
        b"abcd"
    );
    // Even if LF makes this run cheap, the preflight depends only on length.
    for input in [b"abcd", b"\nabc"] {
        assert_eq!(call(input, 4).err(), Some(Failure::Policy));
    }
    assert_eq!(
        call(b"\nabc", 5)
            .expect("the complete budget covers an early LF")
            .output,
        b"\n"
    );
    std::thread::scope(|scope| {
        for input in [b"\n123", b"2\n12", b"33\n1", b"4444"] {
            scope.spawn(move || {
                let result = call(input, 5).expect("each concurrent call has sufficient fuel");
                assert_eq!(
                    result.output,
                    input
                        .split_inclusive(|b| *b == 10)
                        .next()
                        .expect("the test input is nonempty")
                );
            });
        }
    });
}

#[test]
fn shared_code_preserves_entry_state_across_eviction_and_concurrency() {
    let g = IoGrants::none();
    for src in [LINE, ADVANCE, LINE] {
        let obs = capture(src);
        let raw = obs.compilation().wasm_inner.clone();
        let short = execute(Contract::FirstLine, obs, b"a\n", 1, &g).expect_err("one short");
        assert_eq!(short, Failure::FuelExhausted { consumed: 1 });
        let ordinary = execute_ephemeral(&raw, b"ordinary", 9, &g).expect("ordinary hit");
        assert_eq!(ordinary.output, b"ordinary");
        let exact = execute(Contract::FirstLine, capture(src), b"\nmore", 1, &g).expect("exact");
        assert_eq!((exact.output, exact.fuel_consumed), (vec![10], 1));
    }
    let sizes = [0, 1, 13, 255, 4095, 4096];
    let start = std::sync::Barrier::new(sizes.len());
    let jobs = sizes.map(|n| (n, capture(LINE)));
    std::thread::scope(|scope| {
        for (n, obs) in jobs {
            let input = vec![97; n];
            let grants = &g;
            let start = &start;
            scope.spawn(move || {
                start.wait();
                let success = execute(Contract::FirstLine, obs, &input, n as u64 + 1, grants)
                    .expect("separate store");
                assert_eq!(success.output, input);
                assert_eq!(success.fuel_consumed, n as u64 + 1);
            });
        }
    });
}

#[test]
fn only_the_unit_debit_is_callable_and_refusal_is_distinct() {
    let obs = capture(LINE);
    let record = obs.artifact().expect("record");
    let raw = select(
        Contract::FirstLine,
        record.lowering_sections(),
        &obs.compilation().wasm_inner,
    )
    .expect("reviewed image");
    check_binary(raw).expect("bound profile");
    let (engine, module) = engine_and_module(raw).expect("compiled");
    let linker = pilot_linker(&module).expect("restricted linker");
    let data = store_data(1, &IoGrants::none(), MAX_GUEST_MEMORY_BYTES);
    let mut store = Store::new(&engine, data);
    store.limiter(|s| &mut s.limits);
    store.set_fuel(MAX_WASM_FUEL).expect("fuel");
    // Invoke the actual bindings directly with correctly typed zero values.
    // No altered binary is instantiated by this test.
    let mut traps = 0;
    for import in module.imports().skip(1) {
        let f = linker
            .get(&mut store, import.module(), import.name())
            .expect("binding")
            .into_func()
            .expect("function");
        let ty = f.ty(&store);
        let args: Vec<_> = ty
            .params()
            .map(|t| wasmtime::Val::default_for_ty(&t).expect("numeric argument"))
            .collect();
        let mut returns = vec![wasmtime::Val::I32(0); ty.results().len()];
        assert!(f.call(&mut store, &args, &mut returns).is_err());
        traps += 1;
    }
    assert_eq!(traps, 7);
    let pay = linker
        .get(&mut store, "sigil", "fuel_decrement")
        .expect("fuel")
        .into_func()
        .expect("function")
        .typed::<i32, ()>(&store)
        .expect("unit");
    for bad in [0, -1, 2, i32::MAX] {
        assert!(pay.call(&mut store, bad).is_err());
        assert_eq!(store.data().fuel_remaining, 1);
        assert!(!store.data().fuel_exhausted);
    }
    pay.call(&mut store, 1).expect("last unit");
    assert_eq!(store.data().fuel_remaining, 0);
    assert!(!store.data().fuel_exhausted);
    assert!(pay.call(&mut store, 1).is_err());
    assert!(store.data().fuel_exhausted);
}
