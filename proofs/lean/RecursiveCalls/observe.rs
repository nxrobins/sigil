//! Read-only projection of the recursive parity example for offline replay.
use sigil_compiler::{
    CompilerContext,
    air::{
        self, AirFunction, AirFunctionKind, AirStmt, AirTerminator, AirType, AirValue, BlockId,
        VarId,
    },
    ast::{
        BinaryOp, Item, Literal, Mutability, RefinementOp, RefinementRhs, Ring, TaintLabel,
        Visibility,
    },
    compiler_context::HostContractProfile,
    functional::{self, CaptureError},
    type_check::Type,
    typed_ast::*,
};
use std::io::{self, Write};

fn binary(op: BinaryOp) -> u64 {
    match op {
        BinaryOp::Add => 2,
        BinaryOp::Mul => 3,
        BinaryOp::Sub => 12,
        BinaryOp::Eq => 13,
        _ => panic!("binary"),
    }
}

fn local(x: &str) -> u64 {
    match x {
        "x" => 0,
        "p" => 1,
        "n" => 2,
        "a" => 3,
        _ => panic!("local"),
    }
}

fn expr(e: &TypedExpr, out: &mut Vec<u64>, depth: u32) {
    assert!(depth < 12);
    assert_eq!(
        e.ty,
        match &e.kind {
            TypedExprKind::Binary(b) if b.op == BinaryOp::Eq => Type::Bool,
            _ => Type::I64,
        }
    );
    assert!(e.refinement.is_none() || matches!(e.kind, TypedExprKind::Local(_)));
    match &e.kind {
        TypedExprKind::Literal(Literal::Int(n)) => out.extend([0, *n as u64]),
        TypedExprKind::Local(x) => {
            if let Some(rules) = &e.refinement {
                let [rule] = rules.as_slice() else {
                    panic!("clause")
                };
                assert!(
                    x == "x"
                        && rule.field == *x
                        && rule.op == RefinementOp::Ne
                        && matches!(rule.rhs, RefinementRhs::Literal(0))
                );
            }
            out.extend([1, local(x), e.refinement.is_some() as u64]);
        }
        TypedExprKind::Binary(b) => {
            out.push(binary(b.op));
            expr(&b.lhs, out, depth + 1);
            expr(&b.rhs, out, depth + 1);
        }
        TypedExprKind::Call(c) => {
            let id = match c.callee.as_str() {
                "tool::even" => 0,
                "tool::odd" => 1,
                _ => panic!("callee"),
            };
            assert_eq!(c.args.len(), 1);
            out.extend([19, id]);
            expr(&c.args[0], out, depth + 1);
        }
        TypedExprKind::Intrinsic(i) => {
            assert!(matches!(i.kind, TypedIntrinsicKind::Load8) && i.args.len() == 1);
            out.push(6);
            expr(&i.args[0], out, depth + 1);
        }
        _ => panic!("typed expression"),
    }
}

fn body(b: &TypedBlock, out: &mut Vec<u64>, depth: u32) {
    assert!(depth <= 1 && b.guaranteed_return && (1..=2).contains(&b.statements.len()));
    out.push(b.statements.len() as u64);
    for stmt in &b.statements {
        match stmt {
            TypedStmt::If(i) => {
                out.push(26);
                expr(&i.condition, out, 0);
                body(&i.then_branch, out, depth + 1);
                body(&i.else_branch, out, depth + 1);
            }
            TypedStmt::Return(r) => {
                out.push(28);
                expr(r.value.as_ref().unwrap(), out, 0);
            }
            TypedStmt::Let(l) => {
                assert!(!l.mutable && l.ty == Type::I64 && l.taint.is_none());
                out.extend([20, local(&l.name)]);
                expr(&l.value, out, 0);
            }
            _ => panic!("statement"),
        }
    }
}

const ROLES: [&str; 3] = ["even", "odd", "tool_main"];

fn typed(p: &TypedProgram) -> Vec<u64> {
    let [m] = p.modules.as_slice() else {
        panic!("module")
    };
    assert!(m.name == "tool" && !m.trusted && m.ring == Ring::Inner && m.def_id.0 == 0);
    assert!(p.records.is_empty() && p.enums.is_empty() && p.effect_ops.is_empty());
    assert!(p.effect_registry.names().eq(["FFI", "Unsafe"]));
    assert_eq!(m.functions.len(), 3);
    let mut out = vec![0x52544301];
    for (index, f) in m.functions.iter().enumerate() {
        let name = ROLES[index];
        assert!(
            f.kind == TypedFunctionKind::ModuleFunction && f.externally_callable == (index == 2)
        );
        assert_eq!(f.name, format!("tool::{name}"));
        assert_eq!(f.export_name, format!("tool__{name}"));
        assert!(
            f.captures.is_empty()
                && f.params.len() == 1 + usize::from(index == 2)
                && f.effects.effects.is_empty()
        );
        assert!(f.ret == Type::I64 && f.ret_taint == TaintLabel::Public && !f.ret_flow);
        out.push(index as u64);
        for param in &f.params {
            assert!(param.ty == Type::I64 && param.taint == TaintLabel::Public && !param.flow);
            assert_eq!(param.mutability, Mutability::Default);
            out.push(local(&param.name));
        }
        body(&f.body, &mut out, 0);
    }
    assert!(out.len() <= 512);
    out
}

fn air_words(f: &AirFunction, index: usize) -> Vec<u64> {
    let name = ROLES[index];
    let arity = 1 + usize::from(index == 2);
    assert_eq!(f.entry_block, BlockId(0));
    assert_eq!(f.export_name, format!("tool__{name}"));
    assert_eq!(f.name, format!("tool::{name}"));
    assert_eq!(f.kind, AirFunctionKind::ModuleFunction);
    assert_eq!(f.ring, Ring::Inner);
    assert_eq!(f.params.len(), arity);
    assert!(f.params.iter().all(|(_, ty)| *ty == AirType::I64));
    assert_eq!(f.ret, AirType::I64);
    assert!(f.locals.len() + arity <= 256 && f.blocks.len() == 3);
    let mut out = vec![0x43444101, arity as u64, (f.locals.len() + arity) as u64];
    for (n, (v, ty)) in f.params.iter().chain(&f.locals).enumerate() {
        assert_eq!(v.0 as usize, n);
        out.push(match ty {
            AirType::I64 => 0,
            AirType::Bool => 1,
            _ => panic!("slot"),
        });
    }
    out.push(f.blocks.len() as u64);
    let id = |v: &VarId| u64::from(v.0);
    for (n, b) in f.blocks.iter().enumerate() {
        assert_eq!(b.id.0 as usize, n);
        assert!(b.stmts.len() <= 256);
        out.push(b.stmts.len() as u64 + 1);
        for s in &b.stmts {
            out.extend(match s {
                AirStmt::Assign { dst, val } => match val {
                    AirValue::IntLit(n) => [0, id(dst), *n as u64, 0, 0],
                    AirValue::Binary { op, lhs, rhs } => {
                        [binary(*op), id(dst), id(lhs), id(rhs), 0]
                    }
                    _ => panic!("value"),
                },
                AirStmt::Call {
                    dst: Some(d),
                    func,
                    args,
                } => {
                    let [a] = args.as_slice() else {
                        panic!("arity")
                    };
                    [19, id(d), func.0.into(), id(a), 0]
                }
                AirStmt::IntrinsicLoad8 { dst, ptr } => [6, id(dst), id(ptr), 0, 0],
                AirStmt::FuelDecrement { amount } => [11, (*amount).into(), 0, 0, 0],
                _ => panic!("operation"),
            });
        }
        out.extend(match &b.terminator {
            AirTerminator::Return(Some(x)) => [7, id(x), 0, 0, 0],
            AirTerminator::Branch {
                cond,
                then_block,
                else_block,
                merge_block: None,
            } => [10, id(cond), then_block.0.into(), else_block.0.into(), 0],
            _ => panic!("exit"),
        });
    }
    assert!(out.len() <= 512);
    out
}

fn main() {
    let path = "proofs/lean/RecursiveCalls/parity.sigil";
    let source = std::fs::read_to_string(path).unwrap();
    let raw = std::fs::read_to_string("docs/formal/functional/host-v1.hex").unwrap();
    let hex = raw.trim();
    let bytes = (0..hex.len())
        .step_by(2)
        .map(|i| u8::from_str_radix(&hex[i..i + 2], 16).unwrap())
        .collect::<Vec<_>>();
    let ctx = CompilerContext::with_host_profile(HostContractProfile::decode(&bytes).unwrap());
    let obs = functional::observe(path, &source, &ctx).unwrap();
    let c = obs.compilation();
    let ordinary =
        sigil_compiler::compile_named_module_with_context(path, &source, Default::default(), &ctx)
            .unwrap();
    assert_eq!(obs.source(), source);
    assert_eq!(c.typed, ordinary.typed);
    assert_eq!(c.air, ordinary.air);
    assert_eq!(c.wasm_inner, ordinary.wasm_inner);
    assert_eq!(c.wasm_outer, ordinary.wasm_outer);
    assert_eq!(c.effects_required, ordinary.effects_required);
    assert_eq!(c.fuel_plan, ordinary.fuel_plan);
    assert_eq!(c.formal_security_report, ordinary.formal_security_report);
    assert_eq!(obs.before_desugaring(), &c.typed);
    assert_eq!(obs.before_memory(), &air::lower(&c.typed));
    assert_eq!(obs.before_memory(), obs.before_fuel());
    assert!(
        c.wasm_outer.is_none()
            && c.capability_report.solver_verified
            && ordinary.capability_report.solver_verified
    );
    assert!(c.effects_required.is_empty());
    assert_eq!(
        (
            c.fuel_budget,
            c.fuel_plan.inserted_sites,
            c.fuel_plan.is_workload_ceiling
        ),
        (152, 3, false)
    );
    let [m] = c.ast.modules.as_slice() else {
        panic!("module")
    };
    assert!(m.name == "tool" && !m.trusted && m.ring == Ring::Inner && m.items.len() == 3);
    for (i, item) in m.items.iter().enumerate() {
        let Item::FnDef(f) = item else { panic!("item") };
        assert_eq!(f.name, ROLES[i]);
        assert!(
            f.effects.is_none()
                && f.visibility
                    == if i == 2 {
                        Visibility::Public
                    } else {
                        Visibility::Private
                    }
        );
    }
    assert_eq!(c.formal_security_report.model_version, 9);
    assert_eq!(obs.artifact().unwrap_err(), CaptureError::Effect);
    let csir = obs.project().unwrap();
    assert_eq!(sigil_formal_bridge::verify_v9(&csir), Ok(0));
    // Validate both typed trees before writing any witness bytes.
    let (t, d) = (typed(obs.before_desugaring()), typed(&c.typed));
    println!("{}", sigil_compiler::package::compiler_identity_hash());
    println!("{}", c.formal_security_report.csir_fingerprint);
    println!("{t:?}");
    println!("{d:?}");
    for p in [obs.before_memory(), obs.before_fuel(), &c.air] {
        assert_eq!(p.functions.len(), 3);
        for (i, f) in p.functions.iter().enumerate() {
            println!("{:?}", air_words(f, i));
        }
    }
    let mut out = io::stdout().lock();
    for data in [&csir, &c.wasm_inner] {
        assert!(!data.is_empty() && data.len() <= 4 << 20);
        out.write_all(&(data.len() as u32).to_le_bytes()).unwrap();
        out.write_all(data).unwrap();
    }
}
