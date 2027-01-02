//! Fresh compiler and guest execution. Private to the single-use worker binary.
use super::{Frame, Signed, VERSION, header, same};
use crate::{Config, Failure, MAX_FRAME, Result, hash, hex, process, scan::Scan};
use sigil_compiler::{CompilerContext, certificate::CertificateJson, functional};
use sigil_runtime::{IoGrants, ephemeral_host_profile, execute_ephemeral_with_entry_caps};
use std::io::{Read, Write};

struct Fresh {
    image: Vec<u8>,
    certificate: String,
    checker: String,
    csir: String,
}

// There is no supplied certificate parser and no path from a projection
// to execution. Only this invocation's ordinary compiler output can run.
fn compile(source: &str) -> Result<Fresh> {
    if !(1..=65536).contains(&source.len()) || !source.is_ascii() {
        return Err(Failure::Subject);
    }
    let context = CompilerContext::with_host_profile(ephemeral_host_profile());
    let obs =
        functional::observe("subject.sigil", source, &context).map_err(|_| Failure::Certificate)?;
    let c = obs.compilation();
    let r = &c.formal_security_report;
    let [file] = c.sources.files() else {
        return Err(Failure::Subject);
    };
    if !sigil_compiler::SOLVER_ENABLED
        || !c.capability_report.solver_verified
        || c.capability_report.z3_cache_hits != 0
        || c.source_name != "subject.sigil"
        || file.name() != c.source_name
        || file.text() != source
        || c.module_names != ["tool"]
        || !c.effects_required.is_empty()
        || !c.warnings.is_empty()
        || c.wasm_outer.is_some()
        || r.model_version != 9
        || r.checked_releases != 0
        || obs.before_desugaring() != &c.typed
        || obs.before_memory() != obs.before_fuel()
        || !matches!(sigil_compiler::tool_entry_capabilities(c),Ok(Some(caps)) if caps.is_empty())
    {
        return Err(Failure::Certificate);
    }
    let csir = obs.project().map_err(|_| Failure::Certificate)?;
    if csir.len() > 1048576
        || hex(&hash(&csir)) != r.csir_fingerprint
        || sigil_formal_bridge::verify_v9(&csir) != Ok(0)
    {
        return Err(Failure::Certificate);
    }
    let mut cert = CertificateJson::new(
        c.source_name.clone(),
        source,
        &c.wasm_inner,
        None,
        c.primary_module_name().map(str::to_owned),
        c.module_names.clone(),
        &c.capability_report,
        &c.ownership_report,
        r,
        c.effects_required.clone(),
    );
    if cert.schema_version != 9 || cert.formal.is_none() {
        return Err(Failure::Certificate);
    }
    cert.capability.z3_rlimit_consumed = None;
    cert.capability.z3_cache_hits = 0;
    cert.capability.z3_cache_misses = 0;
    let bytes = serde_json::to_vec(&cert).map_err(|_| Failure::Certificate)?;
    if bytes.len() > 65536 {
        return Err(Failure::Certificate);
    }
    restricted(&c.wasm_inner)?;
    Ok(Fresh {
        image: c.wasm_inner.clone(),
        certificate: hex(&hash(&bytes)),
        checker: r.checker_source_fingerprint.clone(),
        csir: r.csir_fingerprint.clone(),
    })
}

fn restricted(image: &[u8]) -> Result<()> {
    use sigil_abi::host_contract::{HOST_PROFILE_SECTION, HostProfileRequirement};
    use wasmparser::{ExternalKind, Operator as Op, Parser, Payload, Validator, WasmFeatures};
    if image.len() > 4096 {
        return Err(Failure::UnknownImage);
    }
    Validator::new_with_features(
        WasmFeatures::WASM1 | WasmFeatures::BULK_MEMORY | WasmFeatures::REFERENCE_TYPES,
    )
    .validate_all(image)
    .map_err(|_| Failure::UnknownImage)?;
    let mut bound = false;
    let mut entry = false;
    let mut bodies = 0;
    let requirement = HostProfileRequirement {
        fingerprint: ephemeral_host_profile().fingerprint(),
    };
    for p in Parser::new(0).parse_all(image) {
        match p.map_err(|_| Failure::UnknownImage)? {
            Payload::CustomSection(s) => {
                if bound
                    || s.name() != HOST_PROFILE_SECTION
                    || s.data() != requirement.encode()
                    || s.range().end != image.len()
                {
                    return Err(Failure::HostProfile);
                }
                bound = true;
            }
            Payload::ExportSection(exports) => {
                for e in exports {
                    let e = e.map_err(|_| Failure::UnknownImage)?;
                    if e.kind == ExternalKind::Func {
                        if entry || e.name != "tool__tool_main" || e.index != 8 {
                            return Err(Failure::UnknownImage);
                        }
                        entry = true;
                    }
                }
            }
            Payload::CodeSectionEntry(body) => {
                bodies += 1;
                for op in body
                    .get_operators_reader()
                    .map_err(|_| Failure::UnknownImage)?
                {
                    match op.map_err(|_| Failure::UnknownImage)? {
                        Op::I32Const { .. }
                        | Op::I64Const { .. }
                        | Op::LocalSet { .. }
                        | Op::LocalGet { .. }
                        | Op::I64Add
                        | Op::I64Sub
                        | Op::I64Mul
                        | Op::I64Eq
                        | Op::I64Ne
                        | Op::I64LtS
                        | Op::I64GtS
                        | Op::I64LeS
                        | Op::I64GeS
                        | Op::I32Eqz
                        | Op::I32Eq
                        | Op::I32Ne
                        | Op::I32WrapI64
                        | Op::I32Load8U { .. }
                        | Op::I64ExtendI32U
                        | Op::If { .. }
                        | Op::Else
                        | Op::End
                        | Op::Loop { .. }
                        | Op::Block { .. }
                        | Op::Br { .. }
                        | Op::BrIf { .. }
                        | Op::Return
                        | Op::Call { function_index: 0 } => {}
                        _ => return Err(Failure::UnknownImage),
                    }
                }
            }
            Payload::StartSection { .. } | Payload::DataSection(_) => {
                return Err(Failure::UnknownImage);
            }
            _ => {}
        }
    }
    if !entry || !bound || bodies != 1 {
        return Err(Failure::UnknownImage);
    }
    Ok(())
}

fn handle(raw: &[u8]) -> Result<Vec<u8>> {
    let frame: Frame<Signed> =
        serde_json::from_slice(raw.strip_prefix(VERSION).ok_or(Failure::Worker)?)
            .map_err(|_| Failure::Worker)?;
    let signed = frame.signed;
    let cfg = Config::parse(&signed.descriptor)?;
    cfg.approval(&signed.descriptor, &signed.signature)?;
    if hex(&hash(signed.source.as_bytes())) != cfg.source
        || hex(&hash(signed.spec.as_bytes())) != cfg.spec
    {
        return Err(Failure::Subject);
    }
    let scan = Scan::parse(&signed.spec)?;
    let fresh = compile(&signed.source)?;
    if cfg.certificate != fresh.certificate
        || cfg.checker != fresh.checker
        || cfg.csir != fresh.csir
        || cfg.wasm != hex(&hash(&fresh.image))
    {
        return Err(Failure::Certificate);
    }
    let mut response = header(raw);
    if let Some((input, budget)) = frame.call {
        if cfg.route == "serve" && budget != cfg.budget {
            return Err(Failure::Policy);
        }
        let expected = scan.expected(&input, budget, &cfg)?;
        let result =
            execute_ephemeral_with_entry_caps(&fresh.image, &input, budget, &IoGrants::none(), &[])
                .map_err(|_| Failure::Engine)?;
        same(&expected, &result)?;
        response.extend(result.fuel_consumed.to_be_bytes());
        response.extend((result.output.len() as u32).to_be_bytes());
        response.extend(result.output);
    }
    Ok(response)
}

#[cfg_attr(
    not(sigil_protected_worker),
    expect(dead_code, reason = "entry only for the worker binary")
)]
pub(crate) fn run() -> Result<()> {
    #[cfg(all(target_os = "macos", sigil_protected_worker))]
    if !sigil_darwin_memory::enforce() {
        return Err(Failure::Worker);
    }
    process::restrict().map_err(|_| Failure::Worker)?;
    let mut input = Vec::new();
    std::io::stdin()
        .take(MAX_FRAME as u64 + 1)
        .read_to_end(&mut input)
        .map_err(|_| Failure::Worker)?;
    if input.len() > MAX_FRAME {
        return Err(Failure::Worker);
    }
    let options: Vec<_> = std::env::args_os().skip(1).collect();
    let output = match options.as_slice() {
        [] => {
            let cwd = std::env::current_dir().map_err(|_| Failure::Worker)?;
            if std::env::current_exe().map_err(|_| Failure::Worker)? != cwd.join("worker") {
                return Err(Failure::Worker);
            }
            handle(&input)?
        }
        [arg] if arg == "--describe" => {
            // Installation tooling may request only a stable certificate
            // digest for a fresh compilation. No invocation or approval.
            let verified = compile(std::str::from_utf8(&input).map_err(|_| Failure::Subject)?)?;
            verified.certificate.into_bytes()
        }
        _ => return Err(Failure::Worker),
    };
    std::io::stdout()
        .lock()
        .write_all(&output)
        .map_err(|_| Failure::Worker)
}
