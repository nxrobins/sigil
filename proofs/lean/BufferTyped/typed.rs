//! Syntax projection of the same immutable buffer observation.
//! The tagged words describe syntax only. No grant or pilot record is produced.
use sigil_compiler::{
    ast::{
        BinaryOp, Item, Literal, Mutability, RefinementOp, RefinementRhs, Ring, TaintLabel,
        Visibility,
    },
    functional::Observation,
    type_check::Type,
    typed_ast::*,
};

fn ident(s: &str) -> u64 {
    [
        "input_ptr",
        "input_len",
        "out_ptr",
        "i",
        "src",
        "b",
        "bins_ptr",
        "zero_i",
        "slot",
        "c0",
        "c1",
        "c2",
        "c3",
        "out_i",
        "byte",
        "count",
        "k",
    ]
    .iter()
    .position(|&name| name == s)
    .expect("unknown local") as u64
}

// A binary operator's result type follows from its tag. Every argument
// in this subset is an i64. No effect is hidden inside a pure operand.
fn expr(out: &mut Vec<u64>, e: &TypedExpr, flag: bool, depth: u32) {
    assert!(depth < 32);
    assert!(e.refinement.is_none() || matches!(e.kind, TypedExprKind::Local(_)));
    assert_eq!(e.ty, if flag { Type::Bool } else { Type::I64 });
    match &e.kind {
        TypedExprKind::Literal(Literal::Int(v)) if !flag => out.extend([0, *v as u64]),
        TypedExprKind::Local(x) if !flag => {
            out.extend([1, ident(x)]);
            let clauses = e.refinement.as_deref().unwrap_or_default();
            assert_eq!(e.refinement.is_some(), !clauses.is_empty());
            assert!(clauses.len() <= 8);
            out.push(clauses.len() as u64);
            for clause in clauses {
                assert_eq!(&clause.field, x);
                let RefinementRhs::Literal(n) = clause.rhs else {
                    panic!("bound")
                };
                let tag = match clause.op {
                    RefinementOp::Lt => 4,
                    RefinementOp::Ge => 16,
                    RefinementOp::Le => 17,
                    RefinementOp::Gt => 18,
                    _ => panic!("comparison"),
                };
                out.extend([tag, n as u64]);
            }
        }
        TypedExprKind::Binary(b) => {
            out.push(match (flag, &b.op) {
                (false, BinaryOp::Add) => 2,
                (false, BinaryOp::Mul) => 3,
                (false, BinaryOp::Sub) => 12,
                (true, BinaryOp::Lt) => 4,
                (true, BinaryOp::GtEq) => 16,
                (true, BinaryOp::LtEq) => 17,
                _ => panic!("unsupported binary expression"),
            });
            expr(out, &b.lhs, false, depth + 1);
            expr(out, &b.rhs, false, depth + 1);
        }
        _ => panic!("unsupported pure expression"),
    }
}

fn body(out: &mut Vec<u64>, b: &TypedBlock, depth: u32) {
    assert!(depth < 16 && b.statements.len() <= 64);
    assert_eq!(b.guaranteed_return, depth == 0);
    assert!(depth != 0 || !b.statements.is_empty());
    for (i, stmt) in b.statements.iter().enumerate() {
        assert_eq!(
            matches!(stmt, TypedStmt::Return(_)),
            depth == 0 && i + 1 == b.statements.len()
        );
        match stmt {
            TypedStmt::Let(l) => {
                assert!(l.taint.is_none() && l.ty == Type::I64);
                let e = &l.value;
                assert!(e.refinement.is_none() && e.ty == Type::I64);
                if let TypedExprKind::Intrinsic(a) = &e.kind {
                    assert!(!l.mutable && a.args.len() == 1);
                    let code = match a.kind {
                        TypedIntrinsicKind::Alloc => 23,
                        TypedIntrinsicKind::Load8 => 24,
                        _ => panic!("unsupported binding"),
                    };
                    out.extend([code, ident(&l.name)]);
                    expr(out, &a.args[0], false, 0);
                } else {
                    out.extend([if l.mutable { 21 } else { 20 }, ident(&l.name)]);
                    expr(out, e, false, 0);
                }
            }
            TypedStmt::Assign(a) => {
                assert!(a.op.is_none() && a.place.refinement.is_none());
                assert_eq!(a.place.ty, Type::IntLit(0));
                let TypedExprKind::Local(x) = &a.place.kind else {
                    panic!("assignment target")
                };
                out.extend([22, ident(x)]);
                expr(out, &a.value, false, 0);
            }
            TypedStmt::Expr(s) => {
                assert!(s.expr.refinement.is_none() && s.expr.ty == Type::Unit);
                let TypedExprKind::Intrinsic(a) = &s.expr.kind else {
                    panic!("expression")
                };
                assert!(a.kind == TypedIntrinsicKind::Store8 && a.args.len() == 2);
                out.push(25);
                expr(out, &a.args[0], false, 0);
                expr(out, &a.args[1], false, 0);
            }
            TypedStmt::If(i) => {
                out.push(26);
                expr(out, &i.condition, true, 0);
                body(out, &i.then_branch, depth + 1);
                body(out, &i.else_branch, depth + 1);
            }
            TypedStmt::While(w) => {
                out.push(27);
                expr(out, &w.condition, true, 0);
                body(out, &w.body, depth + 1);
            }
            TypedStmt::Return(r) => {
                out.push(28);
                expr(out, r.value.as_ref().unwrap(), false, 0);
            }
            _ => panic!("unsupported statement"),
        }
    }
    if depth != 0 {
        out.push(29);
    }
}

fn encode(p: &TypedProgram) -> Vec<u64> {
    let [m] = p.modules.as_slice() else {
        panic!("module")
    };
    let [f] = m.functions.as_slice() else {
        panic!("function")
    };
    assert!(m.name == "tool" && !m.trusted && m.ring == Ring::Inner && m.def_id.0 == 0);
    assert!(f.kind == TypedFunctionKind::ModuleFunction && f.externally_callable);
    assert!(f.name == "tool::tool_main" && f.export_name == "tool__tool_main");
    assert!(f.captures.is_empty() && f.params.len() == 2);
    assert!(f.ret == Type::I64 && f.ret_taint == TaintLabel::Public && !f.ret_flow);
    assert!(p.records.is_empty() && p.enums.is_empty() && p.effect_ops.is_empty());
    assert!(f.effects.effects.is_empty() && p.effect_registry.names().eq(["FFI", "Unsafe"]));
    assert_eq!(p.effect_registry.lookup("FFI"), Some(0));
    assert_eq!(p.effect_registry.lookup("Unsafe"), Some(1));
    let mut out = vec![0x42545901];
    for (i, v) in f.params.iter().enumerate() {
        assert!(v.ty == Type::I64 && v.taint == TaintLabel::Public && !v.flow);
        assert_eq!(v.mutability, Mutability::Default);
        assert_eq!(ident(&v.name), i as u64);
        out.push(i as u64);
    }
    body(&mut out, &f.body, 0);
    assert!(out.len() <= 2048);
    out
}

pub fn emit(obs: &Observation) {
    let c = obs.compilation();
    let [m] = c.ast.modules.as_slice() else {
        panic!("AST module")
    };
    let [Item::FnDef(f)] = m.items.as_slice() else {
        panic!("AST entry")
    };
    assert!(m.name == "tool" && !m.trusted && m.ring == Ring::Inner);
    assert!(f.name == "tool_main" && f.visibility == Visibility::Public);
    assert!(f.type_params.is_empty() && f.param_refinements.is_empty());
    assert!(f.return_refinement.is_none() && f.region_outlives.is_empty());
    assert!(matches!(f.effects.as_deref(), Some([name]) if name == "Alloc"));
    assert_eq!(c.effects_required, ["Alloc"]);
    for p in [obs.before_desugaring(), &c.typed] {
        println!("{:?}", encode(p));
    }
}
