//! Offline negative witness. No launch path, admission key or certificate override.
use sigil_compiler::{
    CompileLimits, CompilerContext,
    air::{
        self, AirFunctionKind, AirProgram, AirStmt as S, AirTerminator as T, AirType as A,
        AirValue as V, BlockId, VarId,
    },
    ast::{
        BinaryOp, Expr, Item, Literal, Mutability, ParamKind, RefinementOp, RefinementRhs, Ring,
        Stmt, TaintLabel, TypeExpr, Visibility,
    },
    compiler_context::HostContractProfile,
    functional::{self, CaptureError},
    type_check::Type,
    typed_ast::*,
};
use std::io::{self, Write};

fn bare(t: &TypeExpr, name: &str) {
    assert!(
        t.path.segments == [name]
            && t.path.type_args.is_empty()
            && t.ref_kind.is_none()
            && t.deadline.is_empty()
            && t.fn_type.is_none()
            && t.array_type.is_none()
            && t.tuple_type.is_none()
    );
}

// The generic declaration is gone from T. Check the projection and explicit
// instance in the parsed tree separately. Parsing and name resolution are trusted.
fn generic(items: &[Item]) {
    let [
        Item::FnDef(id),
        Item::FnDef(digit),
        Item::FnDef(pair),
        Item::FnDef(entry),
    ] = items
    else {
        panic!("tool module")
    };
    assert_eq!(
        [
            id.name.as_str(),
            digit.name.as_str(),
            pair.name.as_str(),
            entry.name.as_str()
        ],
        ["identity", "digit", "pair", "tool_main"]
    );
    for f in [id, digit, pair, entry] {
        assert_eq!(
            f.visibility,
            if f.name == "tool_main" {
                Visibility::Public
            } else {
                Visibility::Private
            }
        );
        assert!(
            f.param_refinements.is_empty()
                && f.return_refinement.is_none()
                && f.region_outlives.is_empty()
                && f.ret_taint.is_none()
                && !f.ret_flow
        );
        if f.name != "identity" {
            assert!(f.type_params.is_empty());
        }
        if f.name == "tool_main" {
            assert_eq!(f.effects.as_ref().unwrap(), &["Alloc"])
        } else {
            assert!(f.effects.is_none());
        }
    }
    let [var] = id.type_params.as_slice() else {
        panic!("one type parameter")
    };
    assert!(var.name == "T" && var.bounds.is_empty() && var.kind == ParamKind::Star);
    let [param] = id.params.as_slice() else {
        panic!("one argument")
    };
    assert!(
        param.name == "x"
            && param.taint.is_none()
            && !param.flow
            && param.region.is_none()
            && param.mutability == Mutability::Default
    );
    bare(&param.ty, "T");
    bare(id.return_type.as_ref().unwrap(), "T");
    let [Stmt::Return(ret)] = id.body.statements.as_slice() else {
        panic!("projection")
    };
    let Some(Expr::Path(x)) = &ret.value else {
        panic!("local")
    };
    assert!(x.path.segments == ["x"] && x.path.type_args.is_empty());
    let [_, _, Stmt::Return(r)] = pair.body.statements.as_slice() else {
        panic!("pair")
    };
    let Some(Expr::ResultCtor(ok)) = &r.value else {
        panic!("Ok")
    };
    assert!(ok.is_ok);
    let Expr::Binary(add) = ok.value.as_ref() else {
        panic!("add")
    };
    let Expr::Binary(mul) = add.lhs.as_ref() else {
        panic!("mul")
    };
    let Expr::Call(call) = mul.lhs.as_ref() else {
        panic!("instance")
    };
    let [t] = call.callee.type_args.as_slice() else {
        panic!("concrete type")
    };
    let [Expr::Path(arg)] = call.args.as_slice() else {
        panic!("argument")
    };
    assert!(
        call.callee.segments == ["identity"]
            && arg.path.segments == ["high"]
            && arg.path.type_args.is_empty()
    );
    bare(t, "i64");
}
fn role(name: &str) -> u64 {
    [
        "result::init",
        "tool::identity__i64",
        "tool::digit",
        "tool::pair",
        "tool::tool_main",
    ]
    .iter()
    .position(|s| *s == name)
    .unwrap() as u64
}
fn local(name: &str) -> u64 {
    ["x", "a", "b", "high", "low", "p", "n", "r", "v", "e", "out"]
        .iter()
        .position(|s| *s == name)
        .unwrap() as u64
}
fn op(b: BinaryOp) -> u64 {
    match b {
        BinaryOp::Add => 2,
        BinaryOp::Mul => 3,
        BinaryOp::Sub => 4,
        BinaryOp::Lt => 5,
        BinaryOp::Gt => 6,
        BinaryOp::Eq => 7,
        _ => panic!("op"),
    }
}
fn result() -> Type {
    Type::Named("Result".into(), vec![Type::I64, Type::I64])
}

fn expr(e: &TypedExpr, o: &mut Vec<u64>, depth: u32) {
    assert!(depth < 12);
    let sub = |x: &TypedExpr, o: &mut Vec<u64>| expr(x, o, depth + 1);
    assert!(e.refinement.is_none() || matches!(e.kind, TypedExprKind::Local(_)));
    let ty = match &e.kind {
        TypedExprKind::Literal(Literal::Int(n)) => {
            o.extend([0, (*n).try_into().unwrap()]);
            Type::I64
        }
        TypedExprKind::Local(x) => {
            let mut n = 0;
            if let Some(c) = &e.refinement {
                assert!(x == "x" && (1..=2).contains(&c.len()));
                for (i, a) in c.iter().enumerate() {
                    assert!(
                        a.field == "x"
                            && (if i == 0 {
                                a.op == RefinementOp::Ge
                                    && matches!(a.rhs, RefinementRhs::Literal(48))
                            } else {
                                a.op == RefinementOp::Le
                                    && matches!(a.rhs, RefinementRhs::Literal(57))
                            })
                    );
                }
                n = c.len() as u64;
            }
            o.extend([1, local(x), n]);
            if x == "r" { result() } else { Type::I64 }
        }
        TypedExprKind::Binary(b) => {
            o.push(op(b.op));
            sub(&b.lhs, o);
            sub(&b.rhs, o);
            if op(b.op) >= 5 { Type::Bool } else { Type::I64 }
        }
        TypedExprKind::Call(c) => {
            let id = role(&c.callee);
            assert!((1..=3).contains(&id) && c.args.len() == if id == 3 { 2 } else { 1 });
            o.extend([8, id]);
            for a in &c.args {
                sub(a, o)
            }
            if id == 1 { Type::I64 } else { result() }
        }
        TypedExprKind::ResultCtor(r) => {
            o.extend([9, r.is_ok as u64]);
            sub(&r.value, o);
            // Both constructor arms are fully contextualized at this site.
            result()
        }
        TypedExprKind::Try(t) => {
            o.push(10);
            sub(&t.value, o);
            Type::I64
        }
        TypedExprKind::Intrinsic(i) => {
            let id = match i.kind {
                TypedIntrinsicKind::Load8 => 11,
                TypedIntrinsicKind::Alloc => 12,
                TypedIntrinsicKind::Store8 => 13,
                _ => panic!("intrinsic"),
            };
            assert_eq!(i.args.len(), if id == 13 { 2 } else { 1 });
            o.push(id);
            for a in &i.args {
                sub(a, o)
            }
            if id == 13 { Type::Unit } else { Type::I64 }
        }
        _ => panic!("typed expression"),
    };
    assert_eq!(e.ty, ty);
}
fn body(b: &TypedBlock, o: &mut Vec<u64>, depth: u32) {
    assert!(depth < 6 && b.guaranteed_return && (1..=3).contains(&b.statements.len()));
    o.push(b.statements.len() as u64);
    for s in &b.statements {
        match s {
            TypedStmt::Return(r) => {
                o.push(20);
                expr(r.value.as_ref().unwrap(), o, 0);
            }
            TypedStmt::Let(l) => {
                assert!(!l.mutable && l.taint.is_none() && l.ty == l.value.ty);
                o.extend([21, local(&l.name)]);
                expr(&l.value, o, 0);
            }
            TypedStmt::If(i) => {
                o.push(22);
                expr(&i.condition, o, 0);
                body(&i.then_branch, o, depth + 1);
                body(&i.else_branch, o, depth + 1);
            }
            TypedStmt::Match(m) => {
                o.push(23);
                expr(&m.scrutinee, o, 0);
                assert_eq!(m.arms.len(), 2);
                for a in &m.arms {
                    let TypedPattern::EnumVariant {
                        type_name,
                        variant,
                        bindings,
                    } = &a.pattern
                    else {
                        panic!("arm")
                    };
                    let [(x, ty)] = bindings.as_slice() else {
                        panic!("binding")
                    };
                    assert!(type_name == "Result" && a.guard.is_none() && *ty == Type::I64);
                    o.extend([
                        match variant.as_str() {
                            "Ok" => 0,
                            "Err" => 1,
                            _ => panic!("variant"),
                        },
                        local(x),
                    ]);
                    body(&a.body, o, depth + 1);
                }
            }
            TypedStmt::Expr(s) => {
                o.push(24);
                expr(&s.expr, o, 0);
            }
            _ => panic!("typed statement"),
        }
    }
}
fn typed(p: &TypedProgram) -> Vec<u64> {
    assert!(
        p.modules.len() == 2
            && p.records.is_empty()
            && p.enums.len() == 1
            && p.effect_ops.is_empty()
    );
    assert!(p.effect_registry.names().eq(["FFI", "Unsafe"]));
    let (vars, arms) = p.enums.get("Result").unwrap();
    assert_eq!(vars, &["T", "E"]);
    assert_eq!(
        arms,
        &[
            ("Ok".into(), vec![Type::Generic("T".into())]),
            ("Err".into(), vec![Type::Generic("E".into())])
        ]
    );
    let mut o = vec![100, 0, 1];
    for m in &p.modules {
        assert!(m.ring == Ring::Inner && !m.trusted);
        o.extend([
            match m.name.as_str() {
                "result" => 0,
                "tool" => 1,
                _ => panic!("module"),
            },
            m.def_id.0 as u64,
            m.functions.len() as u64,
        ]);
        for f in &m.functions {
            let id = role(&f.name);
            assert_eq!(
                f.kind,
                if id == 0 {
                    TypedFunctionKind::ModuleInit
                } else {
                    TypedFunctionKind::ModuleFunction
                }
            );
            assert!(f.externally_callable == matches!(id, 0 | 4) && f.captures.is_empty());
            assert_eq!(
                f.export_name,
                if id == 1 {
                    "identity__i64".into()
                } else {
                    f.name.replace("::", "__")
                }
            );
            assert!(
                f.ret_taint == TaintLabel::Public && !f.ret_flow && f.effects.effects.is_empty()
            );
            assert_eq!(f.params.len(), [0, 1, 1, 2, 2][id as usize]);
            assert_eq!(
                f.ret,
                match id {
                    0 => Type::Unit,
                    2 | 3 => result(),
                    _ => Type::I64,
                }
            );
            o.push(id);
            for a in &f.params {
                assert!(
                    a.ty == Type::I64
                        && !a.flow
                        && a.taint == TaintLabel::Public
                        && a.mutability == Mutability::Default
                );
                o.push(local(&a.name));
            }
            if id == 0 {
                assert!(!f.body.guaranteed_return && f.body.statements.is_empty());
            } else {
                body(&f.body, &mut o, 0);
            }
        }
    }
    o
}

fn slot(t: A) -> u64 {
    match t {
        A::I64 => 0,
        A::Bool => 1,
        A::Ptr => 2,
        A::I32 => 3,
        A::Unit => 4,
        _ => panic!("slot"),
    }
}
fn projection(p: &AirProgram) -> Vec<u64> {
    assert_eq!(p.functions.len(), 5);
    let mut o = vec![200];
    let v = |x: &VarId| u64::from(x.0);
    let block = |x: &BlockId| u64::from(x.0);
    for f in &p.functions {
        let id = role(&f.name);
        assert_eq!(f.entry_block, BlockId(0));
        assert_eq!(
            f.export_name,
            if id == 1 {
                "identity__i64".into()
            } else {
                f.name.replace("::", "__")
            }
        );
        assert_eq!(
            f.kind,
            if id == 0 {
                AirFunctionKind::ModuleInit
            } else {
                AirFunctionKind::ModuleFunction
            }
        );
        assert_eq!(f.ring, Ring::Inner);
        o.extend([
            id,
            f.params.len() as u64,
            slot(f.ret),
            (f.params.len() + f.locals.len()) as u64,
        ]);
        for (n, (x, t)) in f.params.iter().chain(&f.locals).enumerate() {
            assert_eq!(v(x), n as u64);
            o.push(slot(*t));
        }
        o.push(f.blocks.len() as u64);
        for b in &f.blocks {
            o.extend([block(&b.id), b.stmts.len() as u64]);
            for s in &b.stmts {
                match s {
                    S::Assign { dst, val } => match val {
                        V::IntLit(n) => o.extend([0, v(dst), (*n).try_into().unwrap()]),
                        V::BoolLit(tag) => o.extend([1, v(dst), *tag as u64]),
                        V::Binary { lhs, op: b, rhs } => o.extend([op(*b), v(dst), v(lhs), v(rhs)]),
                        V::RecordConstruct { fields } => {
                            let [(a, t), (b, x)] = fields.as_slice() else {
                                panic!("fields")
                            };
                            assert!(a == "tag" && b == "value");
                            o.extend([8, v(dst), v(t), v(x)]);
                        }
                        _ => panic!("value"),
                    },
                    S::Call {
                        dst: Some(d),
                        func,
                        args,
                    } => {
                        o.extend([9, v(d), func.0 as u64, args.len() as u64]);
                        o.extend(args.iter().map(v));
                    }
                    S::ResultTry { dst, src } => o.extend([10, v(dst), v(src)]),
                    S::IntrinsicLoad8 { dst, ptr } => o.extend([11, v(dst), v(ptr)]),
                    S::IntrinsicAlloc {
                        dst,
                        size,
                        persistent: false,
                    } => o.extend([12, v(dst), v(size)]),
                    S::IntrinsicStore8 { ptr, val } => o.extend([13, v(ptr), v(val)]),
                    S::FuelDecrement { amount } => o.extend([14, *amount as u64]),
                    S::BumpAlloc {
                        dst,
                        size_bytes,
                        align,
                        persistent: false,
                    } => o.extend([15, v(dst), *size_bytes as u64, *align as u64]),
                    S::StoreField {
                        base_ptr,
                        offset,
                        val,
                        ty,
                    } => o.extend([16, v(base_ptr), *offset as u64, v(val), slot(*ty)]),
                    S::LoadField {
                        dst,
                        base_ptr,
                        offset,
                        ty,
                    } => o.extend([17, v(dst), v(base_ptr), *offset as u64, slot(*ty)]),
                    _ => panic!("AIR statement"),
                }
            }
            match &b.terminator {
                T::Return(None) => o.push(20),
                T::Return(Some(x)) => o.extend([21, v(x)]),
                T::Jump(x) => o.extend([22, block(x)]),
                T::Dispatch { start, exit } => o.extend([23, block(start), block(exit)]),
                T::Branch {
                    cond,
                    then_block,
                    else_block,
                    merge_block,
                } => o.extend([
                    24,
                    v(cond),
                    block(then_block),
                    block(else_block),
                    merge_block.as_ref().map_or(0, |b| 1 + block(b)),
                ]),
                _ => panic!("terminator"),
            }
        }
    }
    o
}

fn main() {
    let source = std::fs::read_to_string("proofs/lean/Fallible/pair.sigil").unwrap();
    let raw = std::fs::read_to_string("docs/formal/functional/host-v1.hex").unwrap();
    let hex = raw.trim();
    let bytes = (0..hex.len())
        .step_by(2)
        .map(|i| u8::from_str_radix(&hex[i..i + 2], 16).unwrap())
        .collect::<Vec<_>>();
    let ctx = CompilerContext::with_host_profile(HostContractProfile::decode(&bytes).unwrap());
    let limits = CompileLimits::default();
    assert!(source.len() <= limits.max_source_bytes);
    let fresh =
        sigil_compiler::compile_tool_with_limits_and_context(&source, &limits, &ctx).unwrap();
    assert!(fresh.solver_verified && fresh.wasm_outer.is_none());
    let mut out = io::stdout().lock();
    writeln!(out, "{}", sigil_compiler::package::compiler_identity_hash()).unwrap();
    // The two labels straddle stdlib/sigil/result.sigil in source order.
    // Neither label is read from a certificate.
    for (i, path) in ["tool.sigil", "<inline>"].iter().enumerate() {
        let obs = functional::observe(path, &source, &ctx).unwrap();
        let c = obs.compilation();
        let ordinary = sigil_compiler::compile_named_module_with_context(
            *path,
            &source,
            Default::default(),
            &ctx,
        )
        .unwrap();
        assert_eq!(obs.source(), source);
        assert_eq!(c.typed, ordinary.typed);
        assert_eq!(c.air, ordinary.air);
        assert_eq!(c.wasm_inner, ordinary.wasm_inner);
        assert_eq!(c.wasm_outer, ordinary.wasm_outer);
        assert_eq!(c.effects_required, ordinary.effects_required);
        assert_eq!(c.fuel_plan, ordinary.fuel_plan);
        assert_eq!(c.formal_security_report, ordinary.formal_security_report);
        assert_eq!(
            c.formal_security_report == fresh.formal_security_report,
            i == 1
        );
        assert_eq!(c.wasm_inner == fresh.wasm_inner, i == 1);
        assert_eq!(obs.before_desugaring(), &c.typed);
        assert_eq!(obs.before_memory(), &air::lower(&c.typed));
        assert!(
            c.wasm_outer.is_none()
                && c.capability_report.solver_verified
                && ordinary.capability_report.solver_verified
        );
        assert_eq!(c.effects_required, ["Alloc"]);
        assert_eq!(
            (
                c.fuel_budget,
                c.fuel_plan.inserted_sites,
                c.fuel_plan.is_workload_ceiling
            ),
            (320, 4, true)
        );
        assert_eq!(c.ast.modules.len(), 2);
        let m = &c.ast.modules[1 - i];
        assert!(m.name == "tool" && !m.trusted && m.ring == Ring::Inner);
        generic(&m.items);
        assert_eq!(c.formal_security_report.model_version, 9);
        assert_eq!(obs.artifact().unwrap_err(), CaptureError::Entry);
        let csir = obs.project().unwrap();
        assert_eq!(sigil_formal_bridge::verify_v9(&csir), Ok(0));
        writeln!(out, "{path} {}", c.formal_security_report.csir_fingerprint).unwrap();
        for row in [
            typed(obs.before_desugaring()),
            typed(&c.typed),
            projection(obs.before_memory()),
            projection(obs.before_fuel()),
            projection(&c.air),
        ] {
            assert!(row.len() <= 1024);
            writeln!(out, "{row:?}").unwrap();
        }
        for data in [&csir, &c.wasm_inner] {
            assert!(!data.is_empty() && data.len() <= 4 << 20);
            out.write_all(&(data.len() as u32).to_le_bytes()).unwrap();
            out.write_all(data).unwrap();
        }
    }
}
