//! Inert observations for the closed Public contract grammar. This program never
//! accepts a compiler snapshot or a proof as input. Build only via build.py.
use serde_json::{Value, json};
use sha2::{Digest, Sha256};
use sigil_compiler::{
    CompilerContext,
    air::*,
    ast::{BinaryOp, Item, Literal, Mutability, Ring, TaintLabel, Visibility},
    compiler_context::HostContractProfile,
    functional,
    type_check::Type,
    typed_ast::*,
};
use std::{
    collections::BTreeMap,
    io::{self, Read, Write},
};

type Check<T> = Result<T, &'static str>;

fn require(ok: bool, reason: &'static str) -> Check<()> {
    if ok { Ok(()) } else { Err(reason) }
}

fn op(o: BinaryOp) -> Check<&'static str> {
    Ok(match o {
        BinaryOp::Add => "+",
        BinaryOp::Sub => "-",
        BinaryOp::Mul => "*",
        BinaryOp::Lt => "<",
        BinaryOp::Gt => ">",
        BinaryOp::LtEq => "<=",
        BinaryOp::GtEq => ">=",
        BinaryOp::Eq => "==",
        BinaryOp::NotEq => "!=",
        BinaryOp::LogicalAnd => "&&",
        BinaryOp::LogicalOr => "||",
        _ => return Err("unsupported operator"),
    })
}

fn ty(t: &Type) -> Check<Value> {
    Ok(match t {
        Type::I64 => json!("i64"),
        Type::Bool => json!("bool"),
        Type::IntLit(n) => json!(["lit", n]),
        _ => return Err("unsupported type"),
    })
}

fn term(e: &TypedExpr, depth: usize) -> Check<Value> {
    // The ordinary checker may attach branch facts to immutable local reads.
    // The functional projection consumes no such assumption. Its own guards
    // are reconstructed from syntax. User-declared refinements are excluded.
    if let Some(facts) = &e.refinement {
        let TypedExprKind::Local(name) = &e.kind else {
            return Err("unsupported refinement");
        };
        require(
            facts.iter().all(|f| {
                &f.field == name && matches!(f.rhs, sigil_compiler::ast::RefinementRhs::Literal(_))
            }),
            "unsupported local refinement",
        )?;
    }
    require(depth <= 64, "depth")?;
    let term = match &e.kind {
        TypedExprKind::Literal(Literal::Int(n)) => json!(n),
        TypedExprKind::Literal(Literal::Bool(b)) => json!(b),
        TypedExprKind::Local(name) => json!(name),
        TypedExprKind::Binary(b) => json!([
            op(b.op)?,
            term(&b.lhs, depth + 1)?,
            term(&b.rhs, depth + 1)?
        ]),
        TypedExprKind::Intrinsic(i) if i.kind == TypedIntrinsicKind::Load8 && i.args.len() == 1 => {
            json!(["load8", term(&i.args[0], depth + 1)?])
        }
        TypedExprKind::Call(c) => json!([
            "call",
            c.callee,
            c.args
                .iter()
                .map(|a| term(a, depth + 1))
                .collect::<Check<Vec<_>>>()?
        ]),
        _ => return Err("unsupported typed expression"),
    };
    Ok(json!([ty(&e.ty)?, term]))
}

fn block(b: &TypedBlock, depth: usize) -> Check<Value> {
    require(
        depth <= 64 && b.statements.len() <= 1024,
        "typed block boundary",
    )?;
    let mut statements = vec![];
    for stmt in &b.statements {
        let term = |e| term(e, depth + 1);
        statements.push(match stmt {
            TypedStmt::Let(l) if l.taint.is_none() => {
                json!(["let", l.name, l.mutable, ty(&l.ty)?, term(&l.value)?])
            }
            TypedStmt::Assign(a) if a.op.is_none() => {
                json!(["set", term(&a.place)?, term(&a.value)?])
            }
            TypedStmt::Return(r) => {
                json!(["return", term(r.value.as_ref().ok_or("missing result")?)?])
            }
            TypedStmt::If(i) => json!([
                "if",
                term(&i.condition)?,
                block(&i.then_branch, depth + 1)?,
                block(&i.else_branch, depth + 1)?
            ]),
            TypedStmt::While(w) => {
                json!(["while", term(&w.condition)?, block(&w.body, depth + 1)?])
            }
            _ => return Err("unsupported typed statement"),
        })
    }
    Ok(json!([b.guaranteed_return, statements]))
}

fn typed(p: &TypedProgram) -> Check<Value> {
    let [m] = p.modules.as_slice() else {
        return Err("module count");
    };
    require(
        m.name == "tool"
            && !m.trusted
            && m.ring == Ring::Inner
            && m.def_id.0 == 0
            && m.externs.is_empty()
            && p.records.is_empty()
            && p.enums.is_empty()
            && p.effect_ops.is_empty()
            && p.instance_homes.is_empty()
            && p.effect_registry.names().eq(["FFI", "Unsafe"])
            && p.effect_registry.lookup("FFI") == Some(0)
            && p.effect_registry.lookup("Unsafe") == Some(1),
        "module profile",
    )?;
    require((1..=9).contains(&m.functions.len()), "function count")?;
    let mut functions = vec![];
    for f in &m.functions {
        require(
            f.kind == TypedFunctionKind::ModuleFunction
                && f.captures.is_empty()
                && f.ret == Type::I64
                && f.ret_taint == TaintLabel::Public
                && !f.ret_flow
                && f.effects.effects.is_empty(),
            "function profile",
        )?;
        require(
            (1..=4).contains(&f.params.len())
                && f.params.iter().all(|v| {
                    v.ty == Type::I64
                        && !v.flow
                        && v.taint == TaintLabel::Public
                        && v.mutability == Mutability::Default
                }),
            "parameter profile",
        )?;
        functions.push(json!({"name":f.name,"export":f.export_name,"public":f.externally_callable,
            "params": f.params.iter().map(|v|&v.name).collect::<Vec<_>>(),"body":block(&f.body,0)?}));
    }
    Ok(json!(functions))
}

fn instruction(s: &AirStmt, p: &AirProgram) -> Check<Value> {
    use AirStmt::*;
    Ok(match s {
        Assign { dst, val } => match val {
            AirValue::IntLit(n) => json!(["const", dst.0, n]),
            AirValue::BoolLit(b) => json!(["bool", dst.0, b]),
            AirValue::Var(v) => json!(["copy", dst.0, v.0]),
            AirValue::Binary { lhs, op: o, rhs } => json!([op(*o)?, dst.0, lhs.0, rhs.0]),
            _ => return Err("unsupported AIR operand"),
        },
        IntrinsicLoad8 { dst, ptr } => json!(["load8", dst.0, ptr.0]),
        Call {
            dst: Some(dst),
            func,
            args,
        } => json!([
            "call",
            dst.0,
            p.functions.get(func.0 as usize).ok_or("call target")?.name,
            args.iter().map(|v| v.0).collect::<Vec<_>>()
        ]),
        FuelDecrement { amount } => json!(["fuel", amount]),
        _ => return Err("unsupported AIR statement"),
    })
}

fn air(p: &AirProgram) -> Check<Value> {
    let mut functions = vec![];
    require((1..=9).contains(&p.functions.len()), "AIR functions")?;
    for f in &p.functions {
        require(
            f.ring == Ring::Inner
                && f.kind == AirFunctionKind::ModuleFunction
                && f.entry_block == BlockId(0)
                && f.ret == AirType::I64
                && f.locals.len() <= 1024
                && (1..=256).contains(&f.blocks.len()),
            "AIR profile",
        )?;
        let meta = &f.security;
        let mut types = vec![];
        for (id, t) in f.params.iter().chain(&f.locals) {
            let label = if types.len() < f.params.len() {
                AirLabelContract::Concrete(TaintLabel::Public)
            } else {
                AirLabelContract::Inferred
            };
            require(
                id.0 as usize == types.len()
                    && f.value_kinds.get(id) == Some(&AirValueKind::Copy)
                    && meta.value_contracts.get(id) == Some(&label),
                "AIR locals",
            )?;
            types.push(match t {
                AirType::I64 => "i64",
                AirType::Bool => "bool",
                _ => return Err("AIR type"),
            });
        }
        let mut blocks = vec![];
        let mut policies = BTreeMap::new();
        let mut sorted: Vec<_> = f.blocks.iter().collect();
        sorted.sort_by_key(|b| b.id);
        for b in sorted {
            require(
                b.id.0 as usize == blocks.len() && b.stmts.len() <= 1024,
                "AIR block",
            )?;
            let mut records = b
                .stmts
                .iter()
                .map(|s| instruction(s, p))
                .collect::<Check<Vec<_>>>()?;
            use AirTerminator::*;
            records.push(match &b.terminator {
                Return(Some(v)) => json!(["return", v.0]),
                Jump(target) => json!(["jump", target.0]),
                Loop {
                    cond,
                    body_block,
                    exit_block,
                } => {
                    policies.insert(b.id, AirPolicyClass::Loop);
                    json!(["loop", cond.0, body_block.0, exit_block.0])
                }
                Branch {
                    cond,
                    then_block,
                    else_block,
                    merge_block,
                } => {
                    policies.insert(b.id, AirPolicyClass::Branch);
                    json!([
                        "branch",
                        cond.0,
                        then_block.0,
                        else_block.0,
                        merge_block.map(|v| v.0)
                    ])
                }
                _ => return Err("unsupported AIR exit"),
            });
            blocks.push(records);
        }
        let result = if f.name == "tool::tool_main" {
            TaintLabel::Internal
        } else {
            TaintLabel::Public
        };
        require(
            meta.control_policy == policies
                && meta.value_contracts.len() == types.len()
                && f.value_kinds.len() == types.len()
                && meta.return_contract == AirLabelContract::Concrete(result)
                && meta.actor_operations.is_empty()
                && meta.abortive_transfer_blocks.is_empty()
                && meta.semantic_unreachable_blocks.is_empty()
                && meta.state_contracts.is_empty(),
            "AIR security metadata",
        )?;
        functions.push(
            json!({"name":f.name,"export":f.export_name,"public":meta.externally_callable,
            "params":f.params.len(),"types":types,"blocks":blocks}),
        );
    }
    Ok(json!(functions))
}

fn hex(bytes: &[u8]) -> String {
    bytes.iter().map(|b| format!("{b:02x}")).collect()
}

fn capture() -> Check<Value> {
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
    let context = CompilerContext::with_host_profile(host);
    let observed =
        functional::observe("subject.sigil", &source, &context).map_err(|_| "ordinary check")?;
    let c = observed.compilation();
    let r = &c.formal_security_report;
    let [file] = c.sources.files() else {
        return Err("source count");
    };
    require(
        c.source_name == "subject.sigil"
            && file.name() == c.source_name
            && file.text() == source
            && c.module_names == ["tool"]
            && sigil_compiler::SOLVER_ENABLED
            && c.capability_report.solver_verified
            && c.effects_required.is_empty()
            && c.warnings.is_empty()
            && r.model_version == 9
            && r.checked_releases == 0
            && c.wasm_outer.is_none()
            && c.wasm_inner.len() <= 65536,
        "security profile",
    )?;
    let [m] = c.ast.modules.as_slice() else {
        return Err("source module");
    };
    for (idx, item) in m.items.iter().enumerate() {
        let Item::FnDef(f) = item else {
            return Err("nonfunction");
        };
        require(
            (f.visibility == Visibility::Public) == (idx + 1 == m.items.len())
                && f.effects.is_none()
                && f.type_params.is_empty()
                && f.param_refinements.is_empty()
                && f.return_refinement.is_none()
                && !f.ret_flow
                && f.ret_taint.is_none()
                && f.region_outlives.is_empty(),
            "declarations",
        )?;
    }
    require(
        sigil_compiler::tool_entry_capabilities(c)
            .map_err(|_| "entry")?
            .is_none_or(|caps| caps.is_empty()),
        "unexpected grants",
    )?;
    require(
        observed.before_desugaring() == &c.typed
            && observed.before_memory() == observed.before_fuel(),
        "nonidentity lowering",
    )?;
    use wasmparser::{Validator, WasmFeatures};
    let features = WasmFeatures::WASM1 | WasmFeatures::BULK_MEMORY | WasmFeatures::REFERENCE_TYPES;
    Validator::new_with_features(features)
        .validate_all(&c.wasm_inner)
        .map_err(|_| "guest validation")?;
    let csir = observed.project().map_err(|_| "CSIR projection")?;
    require(
        csir.len() <= 1048576
            && hex(&Sha256::digest(&csir)) == r.csir_fingerprint
            && sigil_formal_bridge::verify_v9(&csir) == Ok(0),
        "linked security",
    )?;
    Ok(
        json!({"source":source,"typed":typed(observed.before_desugaring())?,"desugared":typed(&c.typed)?,
        "a0":air(observed.before_memory())?,"a1":air(observed.before_fuel())?,"a2":air(&c.air)?,
        "inner":hex(&c.wasm_inner),"outer":null,"csir":hex(&csir),"checker":r.checker_source_fingerprint,
        "lean":r.lean_toolchain,"fuel_budget":c.fuel_budget}),
    )
}

fn main() -> Check<()> {
    let raw = serde_json::to_vec(&capture()?).map_err(|_| "serialization")?;
    require(raw.len() <= 4 * 1024 * 1024, "output size")?;
    io::stdout().lock().write_all(&raw).map_err(|_| "output")
}
