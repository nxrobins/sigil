//! Restricted execution for the three decoded-AIR pilot images.
//!
//! This opt-in path returns only an ordinary tool result. It cannot issue
//! a certificate or satisfy a request for security admission.
//! The caller supplies a solver-checked observation and an independent
//! contract choice. All inputs to the guest must be Public.

mod catalogue;
pub mod companion;
#[cfg(test)]
mod tests;

use super::{
    AllocBytes, EphemeralData, IoGrants, Linker, MAX_GUEST_MEMORY_BYTES, MAX_TOOL_OUTPUT_BYTES,
    MAX_WASM_FUEL, Store, ToolResult, WASM_PAGE_SIZE, alloc_from_bump, engine_and_module,
    link_ffi_imports, store_data,
};
use crate::{ephemeral_host_profile, host_contract::check_host_profile_requirement};
use catalogue::*;
use sigil_abi::host_contract::{HOST_PROFILE_SECTION, HostProfileRequirement};
use sigil_compiler::functional::{Artifact, CaptureError, Observation};
use wasmparser::{ExternalKind, Parser, Payload};

const MAX_INPUT: usize = 4096;
const BASE: usize = 1024;
const ENTRY_NAME: &str = "tool__tool_main";

const _: () = {
    assert!(MAX_GUEST_MEMORY_BYTES == 16 * 1024 * 1024);
    assert!(WASM_PAGE_SIZE == 65536 && BASE + MAX_INPUT <= WASM_PAGE_SIZE);
    assert!(MAX_TOOL_OUTPUT_BYTES == 5 * 1024 * 1024);
    assert!(MAX_WASM_FUEL == 10_000_000_000);
};

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Contract {
    Echo,
    FirstLine,
}

/// No raw host messages, source data or grants enter the error.
#[derive(Debug, PartialEq, Eq)]
pub enum Failure {
    Capture(CaptureError),
    Grants,
    InputSize,
    UnknownImage,
    HostProfile,
    Initialization,
    FuelExhausted { consumed: u64 },
    Engine,
    Result,
    Policy,
    Companion,
    Subject,
    Proof,
    Certificate,
    Generation,
    Persistence,
    Approval,
    Retired,
    Worker,
    Deadline,
    Busy,
}

type Result<T> = std::result::Result<T, Failure>;

/// Destructure exhaustively so a new grant category requires an explicit
/// decision. No incoming grant object is ever installed in the store.
fn no_grants(grants: &IoGrants) -> Result<()> {
    let IoGrants {
        net,
        fs,
        fs_write,
        kv,
        kv_write,
        time,
        random,
        z3,
        secret,
        caps,
    } = grants;
    // The pilot needs only the public fact of emptiness. Reject before
    // general validation can inspect any grant payload (e.g. a seed).
    let empty = net.is_empty()
        & fs.is_empty()
        & fs_write.is_empty()
        & kv.is_empty()
        & kv_write.is_empty()
        & time.is_empty()
        & random.is_empty()
        & z3.is_empty()
        & secret.is_empty()
        & caps.is_empty();
    if !empty {
        return Err(Failure::Grants);
    }
    grants.validate().map_err(|_| Failure::Grants)
}

fn preflight(public_input: &[u8], grants: &IoGrants) -> Result<()> {
    no_grants(grants)?;
    if public_input.len() > MAX_INPUT {
        return Err(Failure::InputSize);
    }
    Ok(())
}

/// Mirrors Wasm.Catalogue.matchesContract. Test every slice for equality
/// against the same row. The selection includes the inner ring, function
/// index 8 and exact declarations. Only the original compiler bytes run.
fn select<'a>(contract: Contract, stages: [&'a [u8]; 6], emitted: &'a [u8]) -> Result<&'a [u8]> {
    let [a0, a1, a2, selection, inner, outer] = stages;
    let row = |air: &[u8], metered: &[u8], wasm: &[u8]| {
        a0 == air
            && a1 == a0
            && a2 == metered
            && selection == ENTRY
            && inner == wasm
            && outer.is_empty()
    };
    let matched = match contract {
        Contract::Echo => row(ECHO_AIR, ECHO_A2, ECHO_WASM),
        Contract::FirstLine => {
            row(LINE_AIR, LINE_A2, LINE_WASM) || row(ADVANCE_AIR, ADVANCE_A2, ADVANCE_WASM)
        }
    };
    if !matched || emitted != inner {
        return Err(Failure::UnknownImage);
    }
    Ok(emitted)
}

/// Recheck even on a cache hit. The ordinary host also accepts legacy
/// unbound modules. The pilot requires the explicit final profile section.
fn check_binary(image: &[u8]) -> Result<()> {
    if image.len() > 512 || !image.starts_with(b"\0asm") {
        return Err(Failure::UnknownImage);
    }
    let binary = wat::parse_bytes(image).map_err(|_| Failure::UnknownImage)?;
    if binary.as_ref() != image {
        return Err(Failure::UnknownImage);
    }
    let profile = ephemeral_host_profile();
    let required = HostProfileRequirement {
        fingerprint: profile.fingerprint(),
    };
    let mut bound = false;
    let mut entry = false;
    for payload in Parser::new(0).parse_all(&binary) {
        match payload.map_err(|_| Failure::UnknownImage)? {
            Payload::CustomSection(s) => {
                if bound
                    || s.name() != HOST_PROFILE_SECTION
                    || s.data() != required.encode()
                    || s.range().end != image.len()
                {
                    return Err(Failure::HostProfile);
                }
                bound = true;
            }
            Payload::ExportSection(exports) => {
                for export in exports {
                    let e = export.map_err(|_| Failure::UnknownImage)?;
                    if e.kind == ExternalKind::Func {
                        if entry || e.name != ENTRY_NAME || e.index != 8 {
                            return Err(Failure::UnknownImage);
                        }
                        entry = true;
                    }
                }
            }
            Payload::StartSection { .. } => return Err(Failure::UnknownImage),
            _ => {}
        }
    }
    if !bound {
        return Err(Failure::HostProfile);
    }
    if !entry {
        return Err(Failure::UnknownImage);
    }
    check_host_profile_requirement(image, &profile).map_err(|_| Failure::HostProfile)
}

fn debit(mut caller: wasmtime::Caller<'_, EphemeralData>, amount: i32) -> wasmtime::Result<()> {
    if amount != 1 {
        return Err(wasmtime::Error::msg("non-unit pilot debit"));
    }
    let data = caller.data_mut();
    if data.fuel_remaining == 0 {
        data.fuel_exhausted = true;
        return Err(wasmtime::Error::msg("fuel exhausted"));
    }
    data.fuel_remaining -= 1;
    Ok(())
}

fn pilot_linker(module: &wasmtime::Module) -> Result<Linker<EphemeralData>> {
    let mut linker = Linker::new(module.engine());
    // Use the installed FFI provider whose complete profile was checked.
    // The catalogue imports no FFI function. Of the eight fixed SIGIL
    // imports, only the unit debit is callable. Trap the other seven.
    link_ffi_imports(&mut linker, &IoGrants::none()).map_err(|_| Failure::Initialization)?;
    linker
        .func_wrap("sigil", "fuel_decrement", debit)
        .map_err(|_| Failure::Initialization)?;
    linker
        .define_unknown_imports_as_traps(module)
        .map_err(|_| Failure::Initialization)?;
    Ok(linker)
}

/// Consume a compiler-issued observation once. Recompile and compare
/// all M1 sections, including v9, before accessing the module cache.
/// No path accepts raw Wasm, a serialized record or a verdict.
pub fn execute(
    contract: Contract,
    observation: Observation,
    public_input: &[u8],
    budget: u64,
    grants: &IoGrants,
) -> Result<ToolResult> {
    invoke(public_input, budget, grants, || {
        let installed =
            sigil_compiler::CompilerContext::with_host_profile(ephemeral_host_profile());
        let (fresh, record) = observation.reverify(&installed).map_err(Failure::Capture)?;
        Ok((contract, fresh, record))
    })
}

fn checked_image<'a>(
    contract: Contract,
    fresh: &'a Observation,
    record: &'a Artifact,
) -> Result<&'a [u8]> {
    let image = select(
        contract,
        record.lowering_sections(),
        &fresh.compilation().wasm_inner,
    )?;
    check_binary(image)?;
    Ok(image)
}

// One launch path. Resolve the subject once while the input and grants are
// borrowed. There is no retry or fallback when the reviewed path refuses.
fn invoke(
    public_input: &[u8],
    budget: u64,
    grants: &IoGrants,
    resolve: impl FnOnce() -> Result<(Contract, Observation, Artifact)>,
) -> Result<ToolResult> {
    preflight(public_input, grants)?;
    let (contract, fresh, record) = resolve()?;
    let image = checked_image(contract, &fresh, &record)?;
    // Exact full-byte cache key, exclusively immutable engine and module.
    let (engine, module) = engine_and_module(image).map_err(|_| Failure::Engine)?;
    let linker = pilot_linker(&module)?;
    let data = store_data(budget, &IoGrants::none(), MAX_GUEST_MEMORY_BYTES);
    let mut store = Store::new(&engine, data);
    store.limiter(|s| &mut s.limits);
    store.set_fuel(MAX_WASM_FUEL).map_err(|_| Failure::Engine)?;
    let instance = linker
        .instantiate(&mut store, &module)
        .map_err(|_| Failure::Initialization)?;
    let memory = instance
        .get_memory(&mut store, "memory")
        .ok_or(Failure::Initialization)?;
    let bump = instance
        .get_global(&mut store, "BUMP_PTR")
        .ok_or(Failure::Initialization)?;
    let entry = instance
        .get_typed_func::<(i64, i64), i64>(&mut store, ENTRY_NAME)
        .map_err(|_| Failure::Initialization)?;
    if store.get_fuel().ok() != Some(MAX_WASM_FUEL)
        || bump.get(&mut store).i32() != Some(BASE as i32)
        || memory.data_size(&store) != WASM_PAGE_SIZE
        || memory.data(&store).iter().any(|&b| b != 0)
    {
        return Err(Failure::Initialization);
    }
    let n = public_input.len();
    let ptr = alloc_from_bump(
        &memory,
        &bump,
        &mut store,
        AllocBytes::from_host_len(n as u32),
    )
    .map_err(|_| Failure::Initialization)?;
    if ptr as usize != BASE {
        return Err(Failure::Initialization);
    }
    memory
        .write(&mut store, BASE, public_input)
        .map_err(|_| Failure::Initialization)?;
    let call = entry.call(&mut store, (i64::from(ptr), n as i64));
    let remaining = store.get_fuel().map_err(|_| Failure::Engine)?;
    let consumed = MAX_WASM_FUEL
        .checked_sub(remaining)
        .ok_or(Failure::Engine)?;
    if consumed > 1 + 48 * (n as u64 + 1) {
        return Err(Failure::Engine);
    }
    // Check the same post-state on a refused debit as on a return.
    let end = BASE + n;
    let page = memory.data(&store);
    if page.len() != WASM_PAGE_SIZE
        || &page[BASE..end] != public_input
        || page[..BASE].iter().chain(&page[end..]).any(|&b| b != 0)
        || bump.get(&mut store).i32() != Some(end as i32)
    {
        return Err(Failure::Result);
    }
    let data = store.data();
    let paid = budget
        .checked_sub(data.fuel_remaining)
        .ok_or(Failure::Engine)?;
    let packed = match (call, data.fuel_exhausted) {
        (Err(_), true) if paid == budget => return Err(Failure::FuelExhausted { consumed: paid }),
        (Ok(v), false) => v,
        _ => return Err(Failure::Engine),
    };
    let len = (packed as u32) as usize;
    if packed >> 32 != BASE as i64 || len > n || len > MAX_TOOL_OUTPUT_BYTES {
        return Err(Failure::Result);
    }
    Ok(ToolResult {
        output: memory.data(&store)[BASE..BASE + len].to_vec(),
        fuel_consumed: paid,
    })
}
