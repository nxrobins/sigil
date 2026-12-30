//! Differential test driver for fixed Public fixtures. Standard input is
//! only compared against compiler output and is never executed. This program
//! cannot issue a verdict, load a certificate, or grant any external access.
#![forbid(unsafe_code)]

#[path = "../tests/support/functional_inputs.rs"]
mod functional_inputs;

use sigil_abi::host_contract::HOST_PROFILE_SECTION;
use sigil_compiler::{CompilerContext, functional};
#[cfg(feature = "functional-pilot")]
use sigil_runtime::ephemeral::pilot::{
    self, Contract, Failure,
    companion::{Candidate, Controller, Endpoint, Policy, Review},
};
use sigil_runtime::{IoGrants, ToolError, ephemeral_host_profile, execute_ephemeral};
use std::io::Read;
use wasmtime::{
    Caller, Config, Engine, Linker, Module, Store, StoreLimits, StoreLimitsBuilder, Val,
};

const CAP: u64 = 10_000_000_000;
const BASE: usize = 1024;
const PAGE: usize = 65536;
const MAX: usize = 4096;

fn launchable(bytes: &[u8], expected: &[u8], profile: &[u8]) -> bool {
    if bytes.len() > 512 || bytes != expected || !bytes.starts_with(b"\0asm") {
        return false;
    }
    let Ok(binary) = wat::parse_bytes(bytes) else {
        return false;
    };
    if binary.as_ref() != expected {
        return false;
    }
    let mut entry = false;
    let mut bound = false;
    for item in wasmparser::Parser::new(0).parse_all(&binary) {
        use wasmparser::Payload;
        match item {
            Ok(Payload::ExportSection(exports)) => {
                for item in exports {
                    let Ok(export) = item else { return false };
                    if export.kind == wasmparser::ExternalKind::Func {
                        if entry || export.name != "tool__tool_main" || export.index != 8 {
                            return false;
                        }
                        entry = true;
                    }
                }
            }
            Ok(Payload::CustomSection(c)) => {
                if bound
                    || c.name() != HOST_PROFILE_SECTION
                    || c.data() != profile
                    || c.range().end != bytes.len()
                {
                    return false;
                }
                bound = true;
            }
            Err(_) | Ok(Payload::StartSection { .. }) => return false,
            _ => {}
        }
    }
    entry && bound
}

struct Probe {
    limits: StoreLimits,
    remaining: u64,
    refused: bool,
    calls: Vec<u64>,
}

fn debit(mut caller: Caller<'_, Probe>, amount: i32) -> wasmtime::Result<()> {
    assert_eq!(amount, 1);
    let consumed = CAP - caller.get_fuel()?;
    let data = caller.data_mut();
    data.calls.push(consumed);
    if data.remaining == 0 {
        data.refused = true;
        return Err(wasmtime::Error::msg("unpaid debit"));
    }
    data.remaining -= 1;
    Ok(())
}

struct Fixture<'a> {
    bytes: &'a [u8],
    profile: &'a [u8],
    module: Module,
    echo: bool,
    #[cfg(feature = "functional-pilot")]
    source: &'a str,
    #[cfg(feature = "functional-pilot")]
    review: Review,
    #[cfg(feature = "functional-pilot")]
    deployed: Endpoint,
}

impl Fixture<'_> {
    fn compare(
        &self,
        input: &[u8],
        budget: u64,
        #[cfg(feature = "functional-pilot")] counts: &mut [[usize; 2]; 2],
    ) -> u64 {
        assert!(input.len() <= MAX);
        let index = input.iter().position(|b| *b == 10).unwrap_or(input.len());
        let cost = if self.echo { 0 } else { index as u64 + 1 };
        let n = if self.echo {
            input.len()
        } else {
            (index + 1).min(input.len())
        };
        let expected = &input[..n];
        let exhausted = budget < cost;
        // Exercise the existing runtime including its byte-keyed cache.
        let result = execute_ephemeral(self.bytes, input, budget, &IoGrants::default());
        if exhausted {
            assert!(
                matches!(result, Err(ToolError::FuelExhausted { consumed }) if consumed == budget)
            );
        } else {
            let result = result.unwrap();
            assert_eq!(result.output, expected);
            assert_eq!(result.fuel_consumed, cost);
        }

        // The ordinary call above warms the production cache. Each restricted
        // invocation consumes its own new compiler observation.
        #[cfg(feature = "functional-pilot")]
        {
            let ctx = CompilerContext::with_host_profile(ephemeral_host_profile());
            let obs = functional::observe("pilot.sigil", self.source, &ctx).unwrap();
            assert_eq!(obs.compilation().wasm_inner, self.bytes);
            let contract = if self.echo {
                Contract::Echo
            } else {
                Contract::FirstLine
            };
            let restricted = pilot::execute(contract, obs, input, budget, &IoGrants::none());
            if exhausted {
                assert_eq!(
                    restricted.unwrap_err(),
                    Failure::FuelExhausted { consumed: budget }
                );
            } else {
                let restricted = restricted.unwrap();
                assert_eq!(restricted.output, expected);
                assert_eq!(restricted.fuel_consumed, cost);
            }

            let req = Candidate {
                name: "pilot.sigil",
                source: self.source,
                companion: self.review.companion(),
            };
            let grants = IoGrants::none();
            let results = [
                self.review.execute(req, input, budget, &grants),
                self.deployed.execute(req, input, budget, &grants),
            ];
            // The operator requires completion for every input of this
            // length, including when this particular input has an early LF.
            for (result, counter) in results.into_iter().zip(counts) {
                if !self.echo && budget <= input.len() as u64 {
                    assert_eq!(result.unwrap_err(), Failure::Policy);
                    counter[1] += 1;
                } else {
                    let result = result.unwrap();
                    assert_eq!(result.output, expected);
                    assert_eq!(result.fuel_consumed, cost);
                    counter[0] += 1;
                }
            }
        }

        // Instrument a separate instance. The seven unused imports trap.
        // Bindings and all mutable resources are new on every call.
        let engine = self.module.engine();
        let mut linker = Linker::new(engine);
        linker.func_wrap("sigil", "fuel_decrement", debit).unwrap();
        linker
            .define_unknown_imports_as_traps(&self.module)
            .unwrap();
        let state = Probe {
            limits: StoreLimitsBuilder::new()
                .memory_size(16 * 1024 * 1024)
                .memories(1)
                .instances(1)
                .trap_on_grow_failure(true)
                .build(),
            remaining: budget,
            refused: false,
            calls: Vec::new(),
        };
        let mut store = Store::new(engine, state);
        store.limiter(|s| &mut s.limits);
        store.set_fuel(CAP).unwrap();
        let instance = linker.instantiate(&mut store, &self.module).unwrap();
        let init = CAP - store.get_fuel().unwrap();
        let memory = instance.get_memory(&mut store, "memory").unwrap();
        let global = instance.get_global(&mut store, "BUMP_PTR").unwrap();
        assert_eq!(global.get(&mut store).unwrap_i32(), BASE as i32);
        let zeros = [0; PAGE];
        assert_eq!(memory.data(&store), zeros);
        let end = BASE + input.len();
        global.set(&mut store, Val::I32(end as i32)).unwrap();
        memory.write(&mut store, BASE, input).unwrap();
        let entry = instance
            .get_typed_func::<(i64, i64), i64>(&mut store, "tool__tool_main")
            .unwrap();
        let result = entry.call(&mut store, (BASE as i64, input.len() as i64));
        let used = CAP - init - store.get_fuel().unwrap();
        assert_eq!(store.data().refused, exhausted);
        assert_eq!(store.data().remaining, budget.saturating_sub(cost));
        let attempts = cost.min(budget.saturating_add(1));
        assert_eq!(store.data().calls.len() as u64, attempts);
        for (i, charge) in store.data().calls.iter().enumerate() {
            assert_eq!(*charge, init + 9 + 33 * i as u64);
        }
        if exhausted {
            assert!(result.is_err());
            assert_eq!(used, 9 + 33 * budget);
        } else {
            let packed = result.unwrap();
            assert_eq!(packed, ((BASE as i64) << 32) + n as i64);
            assert_eq!(&memory.data(&store)[BASE..BASE + n], expected);
            let expected_cost = if self.echo {
                12
            } else {
                3 + 33 * index as u64 + if index == input.len() { 20 } else { 43 }
            };
            assert_eq!(used, expected_cost);
        }
        assert_eq!(global.get(&mut store).unwrap_i32(), end as i32);
        let page = memory.data(&store);
        assert_eq!(page.len(), PAGE);
        assert_eq!(&page[..BASE], &zeros[..BASE]);
        assert_eq!(&page[BASE..end], input);
        assert_eq!(&page[end..], &zeros[end..]);
        init
    }

    fn exercise(&self, candidate: &[u8]) {
        let mut count = 0;
        let mut initial = None;
        #[cfg(feature = "functional-pilot")]
        let mut counts = [[0, 0]; 2];
        for bytes in functional_inputs::inputs() {
            for budget in functional_inputs::budgets(&bytes, self.echo) {
                assert!(launchable(candidate, self.bytes, self.profile));
                let charge = self.compare(
                    &bytes,
                    budget,
                    #[cfg(feature = "functional-pilot")]
                    &mut counts,
                );
                assert_eq!(*initial.get_or_insert(charge), charge);
                count += 1;
            }
        }
        println!(
            "matched {count} fresh invocations, initialization charge {}",
            initial.unwrap()
        );
        #[cfg(feature = "functional-pilot")]
        {
            println!("matched {count} restricted invocations");
            for (path, [success, refused]) in ["reviewed", "deployed"].into_iter().zip(counts) {
                assert_eq!(success + refused, count);
                println!("{path} {success} completions and {refused} refusals");
            }
            let raw = self.review.companion();
            let hex: String = raw.iter().map(|x| format!("{x:02x}")).collect();
            println!("companion {hex}");
        }
    }
}

fn main() {
    let key = std::env::args().nth(1).unwrap();
    let source = match key.as_str() {
        "echo" => include_str!("../../../tools/task001_echo.sigil"),
        "line" => include_str!("../../../docs/formal/functional/fixtures/first_line.sigil"),
        "advance" => include_str!("../../../docs/formal/functional/pilot/advance_first.sigil"),
        _ => panic!("unknown fixture"),
    };
    let ctx = CompilerContext::with_host_profile(ephemeral_host_profile());
    let observation = functional::observe("pilot.sigil", source, &ctx).unwrap();
    let c = observation.compilation();
    assert!(c.capability_report.solver_verified && c.formal_security_report.model_version == 9);
    assert!(c.wasm_outer.is_none());
    if key == "echo" {
        assert_eq!(c.effects_required, ["Alloc"]);
    } else {
        assert!(c.effects_required.is_empty());
    }
    let bytes = c.wasm_inner.as_slice();
    let mut candidate = Vec::new();
    std::io::stdin()
        .take(513)
        .read_to_end(&mut candidate)
        .unwrap();
    let profile = ctx.host_requirement().unwrap().encode();
    assert!(
        launchable(&candidate, bytes, &profile),
        "different proof subject"
    );
    assert!(!launchable(b"(module)", b"(module)", &profile));
    let absent = &bytes[..bytes.len() - 57];
    assert!(!launchable(absent, absent, &profile));
    let mut stale = profile;
    stale[4] ^= 1;
    assert!(!launchable(bytes, bytes, &stale));
    let mut alias = bytes.to_vec();
    let at = alias
        .windows(15)
        .position(|w| w == b"tool__tool_main")
        .unwrap();
    alias[at] = b'x';
    assert!(!launchable(&alias, &alias, &profile));
    assert!(!launchable(&alias, bytes, &profile));
    let engine = Engine::new(Config::new().consume_fuel(true)).unwrap();
    let module = Module::from_binary(&engine, bytes).unwrap();
    #[cfg(feature = "functional-pilot")]
    let mut owner = Controller::new(0);
    #[cfg(feature = "functional-pilot")]
    let (review, deployed) = {
        let pending = owner.begin(1).unwrap();
        let policy = Policy {
            contract: if key == "echo" {
                Contract::Echo
            } else {
                Contract::FirstLine
            },
            generation: 1,
            max_public_bytes: MAX as u16,
            max_budget: u64::MAX,
        };
        let choose = || {
            Review::new(
                policy,
                functional::observe("pilot.sigil", source, &ctx).unwrap(),
            )
            .unwrap()
        };
        let mut certificate = sigil_compiler::certificate::CertificateJson::new(
            c.source_name.clone(),
            source,
            &c.wasm_inner,
            c.wasm_outer.as_deref(),
            c.primary_module_name().map(str::to_owned),
            c.module_names.clone(),
            &c.capability_report,
            &c.ownership_report,
            &c.formal_security_report,
            c.effects_required.clone(),
        );
        // The approval helper signs this exact representation of the
        // checked Public fixture. Omit only the three solver measurements.
        certificate.capability.z3_rlimit_consumed = None;
        certificate.capability.z3_cache_hits = 0;
        certificate.capability.z3_cache_misses = 0;
        let stable = serde_json::to_vec(&certificate).unwrap();
        assert!(!stable.is_empty() && stable.len() <= 65536);
        let message: String = stable.iter().map(|b| format!("{b:02x}")).collect();
        println!("v9 {message}");
        let review = choose();
        let handle = pending
            .install(choose(), review.companion(), certificate)
            .unwrap();
        (review, handle)
    };
    Fixture {
        bytes,
        profile: &profile,
        module,
        echo: key == "echo",
        #[cfg(feature = "functional-pilot")]
        source,
        #[cfg(feature = "functional-pilot")]
        review,
        #[cfg(feature = "functional-pilot")]
        deployed,
    }
    .exercise(&candidate);
}
