//! Offline, one-way observations of ordinary Public compilation. No execution,
//! certificate input, policy changes, or user-selected host profile.
#![forbid(unsafe_code)]
use serde_json::{Value, json};
use sha2::{Digest, Sha256};
use sigil_compiler::{
    CompilerContext,
    air::{AirFunctionKind, AirLabelContract, AirProgram, AirValueKind},
    ast::{Item, Ring, TaintLabel, Visibility},
    compiler_context::HostContractProfile,
    functional,
    source::SourceFile,
    typed_ast::TypedProgram,
};
use std::io::{self, Read, Write};
use wasmparser::{
    BlockType, ConstExpr, DataKind, ElementItems, ElementKind, Encoding, ExternalKind, MemArg,
    Operator, Parser, Payload, RefType, TableInit, TypeRef, ValType, Validator, WasmFeatures,
};
type Check<T> = Result<T, &'static str>;

fn require(ok: bool, reason: &'static str) -> Check<()> {
    if ok { Ok(()) } else { Err(reason) }
}

fn hex(bytes: &[u8]) -> String {
    bytes.iter().map(|b| format!("{b:02x}")).collect()
}

fn digest(bytes: impl AsRef<[u8]>) -> String {
    hex(&Sha256::digest(bytes))
}

fn ty(t: ValType) -> Check<&'static str> {
    match t {
        ValType::I32 => Ok("i32"),
        ValType::I64 => Ok("i64"),
        _ => Err("guest type"),
    }
}

fn init(e: ConstExpr<'_>) -> Check<u32> {
    let mut r = e.get_operators_reader();
    let Ok(Operator::I32Const { value }) = r.read() else {
        return Err("constant expression");
    };
    require(
        matches!(r.read(), Ok(Operator::End)) && r.eof(),
        "constant expression",
    )?;
    value.try_into().map_err(|_| "negative address")
}

fn memory(name: &str, m: MemArg) -> Check<Value> {
    require(m.memory == 0, "address space")?;
    Ok(json!([name, m.align, m.offset]))
}

fn op(o: Operator<'_>) -> Check<Value> {
    use Operator::*;
    Ok(match o {
        Block {
            blockty: BlockType::Empty,
        } => json!(["block"]),
        Loop {
            blockty: BlockType::Empty,
        } => json!(["loop"]),
        If {
            blockty: BlockType::Empty,
        } => json!(["if"]),
        Br { relative_depth } => json!(["br", relative_depth]),
        BrIf { relative_depth } => json!(["br_if", relative_depth]),
        BrTable { targets } => json!([
            "br_table",
            targets
                .targets()
                .collect::<Result<Vec<_>, _>>()
                .map_err(|_| "branch table")?,
            targets.default()
        ]),
        Call { function_index } => {
            require(
                function_index == 0 || function_index >= 8 || function_index == 4,
                "host call",
            )?;
            json!(["call", function_index])
        }
        CallIndirect {
            type_index,
            table_index,
        } => json!(["call_indirect", type_index, table_index]),
        LocalGet { local_index } => json!(["local.get", local_index]),
        LocalSet { local_index } => json!(["local.set", local_index]),
        LocalTee { local_index } => json!(["local.tee", local_index]),
        GlobalGet { global_index } => json!(["global.get", global_index]),
        GlobalSet { global_index } => json!(["global.set", global_index]),
        I32Const { value } => json!(["i32.const", value]),
        I64Const { value } => json!(["i64.const", value]),
        MemorySize { mem } => json!(["memory.size", mem]),
        MemoryGrow { mem } => json!(["memory.grow", mem]),
        MemoryCopy { dst_mem, src_mem } => json!(["memory.copy", dst_mem, src_mem]),
        MemoryFill { mem } => json!(["memory.fill", mem]),
        Unreachable => json!(["unreachable"]),
        Nop => json!(["nop"]),
        Drop => json!(["drop"]),
        Select => json!(["select"]),
        Return => json!(["return"]),
        Else => json!(["else"]),
        End => json!(["end"]),
        I32WrapI64 => json!(["i32.wrap_i64"]),
        I64ExtendI32S => json!(["i64.extend_i32_s"]),
        I64ExtendI32U => json!(["i64.extend_i32_u"]),
        I32Eqz => json!(["i32.eqz"]),
        I32Eq => json!(["i32.eq"]),
        I32Ne => json!(["i32.ne"]),
        I32LtS => json!(["i32.lt_s"]),
        I32LtU => json!(["i32.lt_u"]),
        I32LeS => json!(["i32.le_s"]),
        I32LeU => json!(["i32.le_u"]),
        I32GtS => json!(["i32.gt_s"]),
        I32GtU => json!(["i32.gt_u"]),
        I32GeS => json!(["i32.ge_s"]),
        I32GeU => json!(["i32.ge_u"]),
        I32Add => json!(["i32.add"]),
        I32Sub => json!(["i32.sub"]),
        I32Mul => json!(["i32.mul"]),
        I32DivS => json!(["i32.div_s"]),
        I32DivU => json!(["i32.div_u"]),
        I32RemS => json!(["i32.rem_s"]),
        I32RemU => json!(["i32.rem_u"]),
        I32And => json!(["i32.and"]),
        I32Or => json!(["i32.or"]),
        I32Xor => json!(["i32.xor"]),
        I32Shl => json!(["i32.shl"]),
        I32ShrS => json!(["i32.shr_s"]),
        I32ShrU => json!(["i32.shr_u"]),
        I32Rotl => json!(["i32.rotl"]),
        I32Rotr => json!(["i32.rotr"]),
        I32Clz => json!(["i32.clz"]),
        I32Ctz => json!(["i32.ctz"]),
        I32Popcnt => json!(["i32.popcnt"]),
        I64Eqz => json!(["i64.eqz"]),
        I64Eq => json!(["i64.eq"]),
        I64Ne => json!(["i64.ne"]),
        I64LtS => json!(["i64.lt_s"]),
        I64LtU => json!(["i64.lt_u"]),
        I64LeS => json!(["i64.le_s"]),
        I64LeU => json!(["i64.le_u"]),
        I64GtS => json!(["i64.gt_s"]),
        I64GtU => json!(["i64.gt_u"]),
        I64GeS => json!(["i64.ge_s"]),
        I64GeU => json!(["i64.ge_u"]),
        I64Add => json!(["i64.add"]),
        I64Sub => json!(["i64.sub"]),
        I64Mul => json!(["i64.mul"]),
        I64DivS => json!(["i64.div_s"]),
        I64DivU => json!(["i64.div_u"]),
        I64RemS => json!(["i64.rem_s"]),
        I64RemU => json!(["i64.rem_u"]),
        I64And => json!(["i64.and"]),
        I64Or => json!(["i64.or"]),
        I64Xor => json!(["i64.xor"]),
        I64Shl => json!(["i64.shl"]),
        I64ShrS => json!(["i64.shr_s"]),
        I64ShrU => json!(["i64.shr_u"]),
        I64Rotl => json!(["i64.rotl"]),
        I64Rotr => json!(["i64.rotr"]),
        I64Clz => json!(["i64.clz"]),
        I64Ctz => json!(["i64.ctz"]),
        I64Popcnt => json!(["i64.popcnt"]),
        I32Load { memarg } => memory("i32.load", memarg)?,
        I32Store { memarg } => memory("i32.store", memarg)?,
        I32Load8U { memarg } => memory("i32.load8_u", memarg)?,
        I32Load8S { memarg } => memory("i32.load8_s", memarg)?,
        I32Load16U { memarg } => memory("i32.load16_u", memarg)?,
        I32Load16S { memarg } => memory("i32.load16_s", memarg)?,
        I32Store8 { memarg } => memory("i32.store8", memarg)?,
        I32Store16 { memarg } => memory("i32.store16", memarg)?,
        I64Load { memarg } => memory("i64.load", memarg)?,
        I64Store { memarg } => memory("i64.store", memarg)?,
        I64Load8U { memarg } => memory("i64.load8_u", memarg)?,
        I64Load8S { memarg } => memory("i64.load8_s", memarg)?,
        I64Load16U { memarg } => memory("i64.load16_u", memarg)?,
        I64Load16S { memarg } => memory("i64.load16_s", memarg)?,
        I64Store8 { memarg } => memory("i64.store8", memarg)?,
        I64Store16 { memarg } => memory("i64.store16", memarg)?,
        I64Load32U { memarg } => memory("i64.load32_u", memarg)?,
        I64Load32S { memarg } => memory("i64.load32_s", memarg)?,
        I64Store32 { memarg } => memory("i64.store32", memarg)?,
        _ => return Err("unsupported instruction"),
    })
}

fn parse<T>(v: wasmparser::Result<T>) -> Check<T> {
    v.map_err(|_| "binary framing")
}

fn decode(bytes: &[u8], air: &AirProgram, profile: &[u8]) -> Check<Value> {
    let features = WasmFeatures::WASM1 | WasmFeatures::BULK_MEMORY | WasmFeatures::REFERENCE_TYPES;
    Validator::new_with_features(features)
        .validate_all(bytes)
        .map_err(|_| "guest validation")?;
    let n = air.functions.len();
    require((1..=1024).contains(&n), "guest function count")?;
    let mut expected_exports = vec![
        json!(["memory", "memory", 0]),
        json!(["BUMP_PTR", "global", 0]),
    ];
    for (i, f) in air.functions.iter().enumerate() {
        require(f.ring == Ring::Inner, "guest ring")?;
        if f.security.externally_callable
            && !f.export_name.starts_with('$')
            && f.kind != AirFunctionKind::Closure
        {
            expected_exports.push(json!([f.export_name, "func", 8 + i]));
        }
    }
    let mut types = vec![];
    let mut imports = vec![];
    let mut indices = vec![];
    let mut functions = vec![];
    let mut exports = vec![];
    let mut elements = vec![];
    let mut globals = vec![];
    let mut data = vec![];
    let mut bump = 0;
    let mut data_end = 1024;
    let mut sections = vec![];
    for item in Parser::new(0).parse_all(bytes) {
        let payload = parse(item)?;
        if let Some((id, _)) = payload.as_section() {
            sections.push(id)
        }
        match payload {
            Payload::Version {
                num: 1,
                encoding: Encoding::Module,
                ..
            }
            | Payload::End(_) => {}
            Payload::TypeSection(reader) => {
                for f in reader.into_iter_err_on_gc_types() {
                    let f = parse(f)?;
                    let ts = |a: &[ValType]| a.iter().copied().map(ty).collect::<Check<Vec<_>>>();
                    types.push(json!([ts(f.params())?, ts(f.results())?]));
                }
            }
            Payload::ImportSection(reader) => {
                for imp in reader.into_imports() {
                    let imp = parse(imp)?;
                    let TypeRef::Func(index) = imp.ty else {
                        return Err("guest import");
                    };
                    imports.push(json!([imp.module, imp.name, index]));
                }
                let abi = [
                    ("fuel_decrement", "i", ""),
                    ("send", "iiii", ""),
                    ("ask", "iiiil", "l"),
                    ("spawn", "iiiii", "i"),
                    ("alloc", "i", "i"),
                    ("cap_restrict", "ii", "i"),
                    ("cap_split", "il", "i"),
                    ("cap_mint", "", "i"),
                ];
                let sig = |s: &str| {
                    s.chars()
                        .map(|c| if c == 'i' { "i32" } else { "i64" })
                        .collect::<Vec<_>>()
                };
                require(
                    imports.len() == abi.len() && types.len() >= 8 + n,
                    "guest ABI",
                )?;
                for (i, (name, args, results)) in abi.iter().enumerate() {
                    require(
                        imports[i] == json!(["sigil", name, i])
                            && types[i] == json!([sig(args), sig(results)]),
                        "guest ABI",
                    )?;
                }
            }
            Payload::FunctionSection(reader) => {
                for ix in reader {
                    indices.push(parse(ix)?);
                }
                require(
                    indices.iter().copied().eq(8..8 + n as u32),
                    "function indices",
                )?;
            }
            Payload::TableSection(reader) => {
                require(reader.count() == 1, "table count")?;
                for t in reader {
                    let t = parse(t)?;
                    require(
                        matches!(t.init, TableInit::RefNull)
                            && t.ty.element_type == RefType::FUNCREF
                            && !t.ty.table64
                            && !t.ty.shared
                            && t.ty.initial == n as u64
                            && t.ty.maximum == Some(t.ty.initial),
                        "guest table",
                    )?;
                }
            }
            Payload::MemorySection(reader) => {
                require(reader.count() == 1, "memory count")?;
                for m in reader {
                    let m = parse(m)?;
                    require(
                        m.initial == 1
                            && m.maximum.is_none()
                            && !m.memory64
                            && !m.shared
                            && m.page_size_log2.is_none(),
                        "guest memory",
                    )?;
                }
            }
            Payload::GlobalSection(reader) => {
                require(reader.count() == 1, "global count")?;
                for g in reader {
                    let g = parse(g)?;
                    bump = init(g.init_expr)?;
                    require(
                        g.ty.content_type == ValType::I32
                            && g.ty.mutable
                            && !g.ty.shared
                            && (1024..=65536).contains(&bump)
                            && bump % 8 == 0,
                        "guest bump",
                    )?;
                    globals.push(json!(["i32", true, bump]));
                }
            }
            Payload::ExportSection(reader) => {
                for e in reader {
                    let e = parse(e)?;
                    let kind = match e.kind {
                        ExternalKind::Memory => "memory",
                        ExternalKind::Global => "global",
                        ExternalKind::Func => "func",
                        _ => return Err("guest export"),
                    };
                    exports.push(json!([e.name, kind, e.index]));
                }
                require(exports == expected_exports, "export indices")?;
            }
            Payload::ElementSection(reader) => {
                require(reader.count() == 1, "element count")?;
                for segment in reader {
                    let segment = parse(segment)?;
                    let ElementKind::Active {
                        table_index,
                        offset_expr,
                    } = segment.kind
                    else {
                        return Err("element mode");
                    };
                    require(
                        table_index.unwrap_or(0) == 0 && init(offset_expr)? == 0,
                        "element anchor",
                    )?;
                    let ElementItems::Functions(fs) = segment.items else {
                        return Err("element type");
                    };
                    for f in fs {
                        elements.push(parse(f)?);
                    }
                    require(elements == indices, "table indices")?;
                }
            }
            Payload::CodeSectionStart { count, .. } => require(count as usize == n, "code count")?,
            Payload::CodeSectionEntry(body) => {
                let mut locals = vec![];
                for entry in parse(body.get_locals_reader())? {
                    let (count, t) = parse(entry)?;
                    require(locals.len() + count as usize <= 65536, "guest locals")?;
                    locals.extend(std::iter::repeat_n(ty(t)?, count as usize));
                }
                let mut code = vec![];
                for o in parse(body.get_operators_reader())? {
                    code.push(op(parse(o)?)?);
                }
                functions
                    .push(json!({"type":indices[functions.len()],"locals":locals,"code":code}));
            }
            Payload::DataSection(reader) => {
                for d in reader {
                    let d = parse(d)?;
                    let DataKind::Active {
                        memory_index: 0,
                        offset_expr,
                    } = d.kind
                    else {
                        return Err("guest data mode");
                    };
                    let at = init(offset_expr)?;
                    require(
                        at >= data_end && at as usize + d.data.len() <= bump as usize,
                        "guest data bounds",
                    )?;
                    data_end = at + d.data.len() as u32;
                    data.push(json!([at, hex(d.data)]));
                }
            }
            Payload::CustomSection(s) => require(
                s.name() == "sigil.host-profile"
                    && s.data() == profile
                    && s.range().end == bytes.len(),
                "guest profile",
            )?,
            _ => return Err("guest section"),
        }
    }
    require(
        (sections == [1, 2, 3, 4, 5, 6, 7, 9, 10, 0]
            || sections == [1, 2, 3, 4, 5, 6, 7, 9, 10, 11, 0])
            && functions.len() == n,
        "guest section order",
    )?;
    Ok(json!({
        "types": types,
        "imports": imports,
        "functions": functions,
        "exports": exports,
        "table": [n, n],
        "elements": elements,
        "memory": [1, null],
        "globals": globals,
        "data": data,
        "profile": hex(profile),
    }))
}

fn public(t: &TypedProgram) -> bool {
    t.modules.iter().all(|m| {
        m.ring == Ring::Inner
            && !m.trusted
            && m.externs.is_empty()
            && m.functions.iter().all(|f| {
                !f.ret_flow
                    && f.ret_taint == TaintLabel::Public
                    && f.params
                        .iter()
                        .chain(&f.captures)
                        .all(|p| p.taint == TaintLabel::Public && !p.flow)
            })
    })
}

fn air_digest(a: &AirProgram) -> String {
    // AIR deliberately omits security and source metadata from its snapshot Debug.
    let metadata: Vec<_> = a
        .functions
        .iter()
        .map(|f| {
            (
                &f.security,
                f.def_span,
                &f.debug_spans,
                &f.block_static_multiplicity,
            )
        })
        .collect();
    digest(format!("{a:?} {metadata:?}"))
}

fn checked_context() -> Check<CompilerContext> {
    let profile = include_str!("../../../docs/formal/functional/host-v1.hex").trim();
    let bytes = (0..profile.len())
        .step_by(2)
        .map(|i| u8::from_str_radix(&profile[i..i + 2], 16).unwrap())
        .collect::<Vec<_>>();
    let host = HostContractProfile::decode(&bytes).map_err(|_| "host profile")?;
    require(
        host.identity() == "sigil-ephemeral-solver"
            && host.revision() == 1
            && hex(&host.fingerprint())
                == "9e91afc1add69d84af577110ccc02c50f661e81887df977c386c959761b7743b",
        "host profile",
    )?;
    Ok(CompilerContext::with_host_profile(host))
}

fn capture() -> Check<Value> {
    require(std::env::args_os().len() == 1, "unexpected arguments")?;
    let mut source = String::new();
    io::stdin()
        .lock()
        .take(65537)
        .read_to_string(&mut source)
        .map_err(|_| "source bytes")?;
    require(
        (1..=65536).contains(&source.len()) && source.is_ascii(),
        "source size",
    )?;
    let context = checked_context()?;
    use sigil_compiler::lexer::{TokenKind, lex};
    let input = SourceFile::new("subject.sigil", &source);
    let (tokens, errors) = lex(&input);
    require(
        errors.is_empty()
            && tokens.windows(2).all(|p| {
                !matches!(p[0].kind, TokenKind::At)
                    || matches!(&p[1].kind, TokenKind::Ident(s) if s=="Public")
            }),
        "annotation",
    )?;
    let observed =
        functional::observe("subject.sigil", &source, &context).map_err(|_| "ordinary check")?;
    let c = observed.compilation();
    let r = &c.formal_security_report;
    // Result shortcuts and ? cause an ordinary, hermetic compiler include.
    // Compare every byte to the checkout too, and refuse all other additions.
    let file = match c.sources.files() {
        [file] => file,
        [result, file]
            if result.name() == sigil_compiler::ambient_stdlib::STDLIB_RESULT_PATH
                && result.text() == include_str!("../../../stdlib/sigil/result.sigil") =>
        {
            file
        }
        _ => return Err("source count"),
    };
    require(
        c.source_name == "subject.sigil"
            && file.name() == c.source_name
            && file.text() == source
            && !c.module_names.is_empty()
            && sigil_compiler::SOLVER_ENABLED
            && c.capability_report.solver_verified
            && c.warnings.is_empty()
            && r.model_version == 9
            && r.checked_releases == 0
            && c.wasm_outer.is_none()
            && c.wasm_inner.len() <= 262144,
        "security profile",
    )?;
    require(
        sigil_compiler::tool_entry_capabilities(c)
            .map_err(|_| "entry")?
            .is_none_or(|caps| caps.is_empty()),
        "unexpected grants",
    )?;
    require(
        public(observed.before_desugaring()) && public(&c.typed),
        "Public guest",
    )?;
    for f in &observed.before_memory().functions {
        let m = &f.security;
        // The packed tool ABI keeps its existing Internal host boundary.
        let result = if f.name == "tool::tool_main" {
            TaintLabel::Internal
        } else {
            TaintLabel::Public
        };
        require(
            m.state_contracts.is_empty()
                && m.actor_operations.is_empty()
                && m.return_contract == AirLabelContract::Concrete(result)
                && m.value_contracts.values().all(|l| {
                    matches!(
                        l,
                        AirLabelContract::Inferred | AirLabelContract::Concrete(TaintLabel::Public)
                    )
                })
                && f.value_kinds
                    .values()
                    .all(|k| matches!(k, AirValueKind::Copy | AirValueKind::Linear)),
            "guest metadata",
        )?;
    }
    // The compiler reports even discharged effects from the original AST.
    // Account for them explicitly, without treating a marker or public
    // effect requirement as a local handler.
    for name in &c.effects_required {
        if name == "Alloc" {
            continue;
        }
        require(
            name.starts_with("Local")
                && c.typed.modules.iter().flat_map(|m| &m.functions).any(|f| {
                    !f.externally_callable
                        && f.params
                            .iter()
                            .any(|p| p.name.starts_with(&format!("$ev${name}$")))
                })
                && c.typed
                    .effect_ops
                    .get(name)
                    .is_some_and(|ops| !ops.is_empty())
                && c.ast.modules.iter().flat_map(|m| &m.items).any(
                    |i| matches!(i, Item::EffectDecl(e) if e.name==*name && !e.ops.is_empty()),
                ),
            "effect row",
        )?;
    }
    for f in c.typed.modules.iter().flat_map(|m| &m.functions) {
        for id in &f.effects.effects {
            let name = c
                .typed
                .effect_registry
                .name_of(*id)
                .ok_or("unknown effect")?;
            require(
                name == "Alloc"
                    || (!f.externally_callable
                        && f.params
                            .iter()
                            .any(|p| p.name.starts_with(&format!("$ev${name}$")))),
                "effect evidence",
            )?;
        }
    }
    let mut interfaces = Vec::new();
    for m in &c.ast.modules {
        require(!m.trusted && m.ring == Ring::Inner, "module profile")?;
        let mut exports = vec![];
        let mut uses = vec![];
        for item in &m.items {
            match item {
                Item::ActorDef(_) | Item::CapTypeDef(_) | Item::ExternFnDecl(_) => {
                    return Err("authority declaration");
                }
                Item::FnDef(f) if f.visibility == Visibility::Public => exports.push(&f.name),
                Item::UseDecl(u) => uses.push(json!([
                    u.path.display_name(),
                    u.visibility == Visibility::Public
                ])),
                _ => {}
            }
        }
        interfaces.push(json!({
            "name": m.name,
            "public": m.visibility == Visibility::Public,
            "uses": uses,
            "exports": exports,
        }));
    }
    let csir = observed.project().map_err(|_| "CSIR projection")?;
    require(
        csir.len() <= 1048576
            && digest(&csir) == r.csir_fingerprint
            && sigil_formal_bridge::verify_v9(&csir) == Ok(0),
        "linked security",
    )?;
    let normal = sigil_compiler::compile_project_with_context(
        vec![input],
        None,
        Default::default(),
        &context,
    )
    .map_err(|_| "project check")?;
    require(
        normal.module_names == c.module_names
            && normal.ast == c.ast
            && normal.typed == c.typed
            && normal.air == c.air
            && normal.wasm_inner == c.wasm_inner
            && normal.wasm_outer.is_none()
            && normal.formal_security_report.csir_fingerprint == r.csir_fingerprint
            && normal.capability_report.solver_verified
            && normal.fuel_budget == c.fuel_budget
            && normal.effects_required == c.effects_required
            && normal.warnings.is_empty(),
        "project correspondence",
    )?;
    let mut d = observed.before_desugaring().clone();
    sigil_compiler::effect_desugar::desugar_effect_handlers(&mut d);
    require(d == c.typed, "handler replay")?;
    let a0 = sigil_compiler::air::lower_checked(&d).map_err(|_| "AIR lowering")?;
    require(a0 == *observed.before_memory(), "AIR replay")?;
    let (a1, memory) = sigil_compiler::memory::lower(a0);
    require(
        a1 == *observed.before_fuel() && memory == c.memory_report,
        "memory replay",
    )?;
    let (a2, fuel) = sigil_compiler::fuel::insert(a1);
    require(a2 == c.air && fuel == c.fuel_plan, "fuel replay")?;
    let mut output = sigil_compiler::wasm::emit(&a2);
    let profile = context.host_requirement().ok_or("guest profile")?.encode();
    require(profile.len() == 36, "profile framing")?;
    output
        .inner
        .extend_from_slice(b"\x00\x37\x12sigil.host-profile");
    output.inner.extend_from_slice(&profile);
    require(
        output.outer.is_none() && output.inner == c.wasm_inner,
        "guest replay",
    )?;
    let wasm = decode(&c.wasm_inner, &a2, &profile)?;
    Ok(json!({
        "source": digest(source),
        "modules": c.module_names,
        "interfaces": interfaces,
        "effects": c.effects_required,
        "typed": digest(format!("{:?}",observed.before_desugaring())),
        "desugared": digest(format!("{:?}",c.typed)),
        "a0": air_digest(observed.before_memory()),
        "a1": air_digest(observed.before_fuel()),
        "a2": air_digest(&a2),
        "inner": hex(&c.wasm_inner),
        "outer": null,
        "csir": hex(&csir),
        "checker": r.checker_source_fingerprint,
        "lean": r.lean_toolchain,
        "fuel_budget": c.fuel_budget,
        "wasm": wasm,
    }))
}

fn main() -> Check<()> {
    std::panic::set_hook(Box::new(|_| {}));
    let raw = serde_json::to_vec(&capture()?).map_err(|_| "serialization")?;
    require(raw.len() <= 4 * 1024 * 1024, "output size")?;
    io::stdout().lock().write_all(&raw).map_err(|_| "output")
}

#[cfg(test)]
mod tests {
    use super::*;

    // Feed well-typed but mismatched binaries to the decoder in-process. There is
    // deliberately no CLI mode that accepts caller-provided Wasm or AIR.
    #[test]
    fn layout_and_profile_controls() {
        let ctx = checked_context().unwrap();
        let p = ctx.host_requirement().unwrap().encode();
        let c = sigil_compiler::compile_project_with_context(
            vec![SourceFile::new(
                "subject.sigil",
                include_str!("examples/buffer.source"),
            )],
            None,
            Default::default(),
            &ctx,
        )
        .unwrap();
        let bytes = &c.wasm_inner;
        let sections = Parser::new(0)
            .parse_all(bytes)
            .map(Result::unwrap)
            .filter_map(|s| s.as_section())
            .collect::<std::collections::BTreeMap<_, _>>();
        let decode_one = |b: &[u8]| decode(b, &c.air, &p);
        let decoded = decode_one(bytes).unwrap();
        assert_eq!(decoded["elements"], json!([8, 9]));
        assert_eq!(decoded["memory"], json!([1, null]));
        let elements = sections[&9].start;
        let memory = sections[&5].start;
        assert_eq!(
            bytes[sections[&9].clone()],
            [1, 2, 0, 65, 0, 11, 0, 2, 8, 9]
        );
        assert_eq!(bytes[sections[&5].clone()], [1, 0, 1]);
        for (position, reason) in [
            (elements + 4, "element anchor"),
            (elements + 8, "table indices"),
            (memory + 2, "guest memory"),
            (sections[&2].start + 2, "guest ABI"),
            (sections[&7].start + 2, "export indices"),
            (bytes.len() - 1, "guest profile"),
        ] {
            let mut bad = bytes.clone();
            bad[position] ^= if position == memory + 2 { 3 } else { 1 };
            assert_eq!(decode_one(&bad), Err(reason));
        }
        let mut extra = bytes.clone();
        extra.extend_from_slice(&[0, 2, 1, b'x']);
        assert_eq!(decode_one(&extra), Err("guest profile"));
        assert!(decode_one(&bytes[..bytes.len() - 57]).is_err());
        assert!(decode_one(&bytes[..bytes.len() - 1]).is_err());
    }

    #[test]
    fn no_start_or_extra_custom_sections() {
        let ctx = checked_context().unwrap();
        let profile = ctx.host_requirement().unwrap().encode();
        let c = sigil_compiler::compile_project_with_context(
            vec![SourceFile::new(
                "subject.sigil",
                include_str!("examples/propagate.source"),
            )],
            None,
            Default::default(),
            &ctx,
        )
        .unwrap();
        let bytes = &c.wasm_inner;
        let end = Parser::new(0)
            .parse_all(bytes)
            .map(Result::unwrap)
            .find_map(|s| match s {
                Payload::ExportSection(reader) => Some(reader.range().end),
                _ => None,
            })
            .unwrap();
        // Slot 8 is result__init with type [] -> []. The added start is valid
        // WebAssembly and must still be refused as a change of the invocation.
        for (insert, reason) in [
            (&[8u8, 1, 8][..], "guest section"),
            (&[0u8, 5, 4, b'n', b'a', b'm', b'e'][..], "guest profile"),
        ] {
            let bad = [&bytes[..end], insert, &bytes[end..]].concat();
            assert_eq!(decode(&bad, &c.air, &profile), Err(reason));
        }
    }

    #[test]
    fn no_extra_host_authority() {
        for function_index in [1, 2, 3, 5, 6, 7] {
            assert_eq!(op(Operator::Call { function_index }), Err("host call"));
        }
        assert_eq!(
            op(Operator::I64Const { value: i64::MIN }),
            Ok(json!(["i64.const", i64::MIN]))
        );
        assert_eq!(
            op(Operator::I32Const { value: -17 }),
            Ok(json!(["i32.const", -17]))
        );
    }
}
