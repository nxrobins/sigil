//! Restricted typed capture with a conservative check of local path clauses.
//! A reassignment invalidates every previously learned fact about that name.
use sigil_compiler::{
    ast::{
        BinaryOp, Item, Literal, Mutability, RefinementOp as Pred, RefinementRhs, Ring, TaintLabel,
        Visibility,
    },
    functional::Observation,
    type_check::Type,
    typed_ast::*,
};

type Fact = (String, Pred, i64);
type Facts = Vec<Fact>;

fn ident(out: &mut Vec<u64>, s: &str) {
    assert!(!s.is_empty() && s.len() <= 64 && s.is_ascii());
    out.push(s.len() as u64);
    out.extend(s.bytes().map(u64::from));
}

fn test(e: &TypedExpr, yes: bool) -> Option<Fact> {
    let TypedExprKind::Binary(b) = &e.kind else {
        return None;
    };
    let (TypedExprKind::Local(x), TypedExprKind::Literal(Literal::Int(n))) =
        (&b.lhs.kind, &b.rhs.kind)
    else {
        return None;
    };
    let (pos, neg) = match b.op {
        BinaryOp::Lt => (Pred::Lt, Pred::Ge),
        BinaryOp::GtEq => (Pred::Ge, Pred::Lt),
        BinaryOp::Gt => (Pred::Gt, Pred::Le),
        BinaryOp::LtEq => (Pred::Le, Pred::Gt),
        BinaryOp::Eq => (Pred::Eq, Pred::Ne),
        _ => return None,
    };
    Some((x.clone(), if yes { pos } else { neg }, *n))
}

struct Writer<'a> {
    callee: &'a str,
    main: bool,
    out: Vec<u64>,
}

impl Writer<'_> {
    fn expr(&mut self, e: &TypedExpr, facts: &Facts, depth: u32) {
        assert!(depth < 32);
        assert!(e.refinement.is_none() || matches!(e.kind, TypedExprKind::Local(_)));
        match e.ty {
            Type::I64 => self.out.push(0),
            Type::Bool => self.out.push(1),
            Type::Unit => self.out.push(2),
            Type::IntLit(n) => self.out.extend([3, n as u64]),
            _ => panic!("type"),
        }
        match &e.kind {
            TypedExprKind::Literal(Literal::Int(n)) => self.out.extend([0, *n as u64]),
            TypedExprKind::Local(x) => {
                self.out.push(1);
                ident(&mut self.out, x);
                let clauses = e.refinement.as_deref().unwrap_or_default();
                assert_eq!(e.refinement.is_some(), !clauses.is_empty());
                self.out.push(clauses.len() as u64);
                for rule in clauses {
                    assert_eq!(&rule.field, x);
                    let RefinementRhs::Literal(value) = rule.rhs else {
                        panic!("bound")
                    };
                    assert!(
                        facts.contains(&(x.clone(), rule.op, value)),
                        "stale local path refinement"
                    );
                    let tag = match rule.op {
                        Pred::Lt => 4,
                        Pred::Eq => 13,
                        Pred::Ge => 16,
                        Pred::Le => 17,
                        Pred::Gt => 18,
                        Pred::Ne => 20,
                    };
                    self.out.extend([tag, value as u64]);
                }
            }
            TypedExprKind::Binary(b) => {
                self.out.push(match b.op {
                    BinaryOp::Add => 2,
                    BinaryOp::Mul => 3,
                    BinaryOp::Lt => 4,
                    BinaryOp::Div => 5,
                    BinaryOp::Sub => 12,
                    BinaryOp::Eq => 13,
                    BinaryOp::GtEq => 16,
                    BinaryOp::LtEq => 17,
                    BinaryOp::Gt => 18,
                    _ => panic!("unsupported binary"),
                });
                self.expr(&b.lhs, facts, depth + 1);
                self.expr(&b.rhs, facts, depth + 1);
            }
            TypedExprKind::Call(c) => {
                assert!(self.main && c.callee == self.callee && c.args.len() == 1);
                self.out.push(19);
                self.expr(&c.args[0], facts, depth + 1);
            }
            TypedExprKind::Intrinsic(i) => {
                assert!(self.main);
                let (tag, n) = match i.kind {
                    TypedIntrinsicKind::Load8 => (6, 1),
                    TypedIntrinsicKind::Alloc => (14, 1),
                    TypedIntrinsicKind::Store8 => (15, 2),
                    _ => panic!("intrinsic"),
                };
                self.out.push(tag);
                assert_eq!(i.args.len(), n);
                for arg in &i.args {
                    self.expr(arg, facts, depth + 1)
                }
            }
            _ => panic!("expression"),
        }
    }

    fn body(&mut self, b: &TypedBlock, mut facts: Facts, depth: u32) -> Facts {
        assert!(depth < 32 && b.statements.len() <= 128);
        self.out
            .extend([b.statements.len() as u64, b.guaranteed_return as u64]);
        for stmt in &b.statements {
            match stmt {
                TypedStmt::Let(l) => {
                    assert!(l.taint.is_none() && l.ty == Type::I64);
                    self.out.push(if l.mutable { 21 } else { 20 });
                    ident(&mut self.out, &l.name);
                    self.expr(&l.value, &facts, 0);
                    facts.retain(|r| r.0 != l.name);
                }
                TypedStmt::Assign(a) => {
                    assert!(a.op.is_none());
                    let TypedExprKind::Local(x) = &a.place.kind else {
                        panic!("assignment")
                    };
                    self.out.push(22);
                    self.expr(&a.place, &facts, 0);
                    self.expr(&a.value, &facts, 0);
                    // DBC-0a now drops the mutable fact in the compiler. For
                    // the negative control, replay that stale clause against
                    // the same validator immediately after the assignment.
                    let stale = x == "scale"
                        && matches!(&a.value.kind, TypedExprKind::Binary(b) if b.op == BinaryOp::Div)
                        && std::env::args().nth(2).as_deref() == Some("--stale-fact");
                    if stale {
                        assert!(facts.contains(&(x.clone(), Pred::Ne, 1)));
                    }
                    facts.retain(|r| &r.0 != x);
                    if stale {
                        let mut read = a.place.clone();
                        read.refinement = Some(vec![sigil_compiler::ast::RefinementClause {
                            field: x.clone(),
                            op: Pred::Ne,
                            rhs: RefinementRhs::Literal(1),
                            span: read.span,
                        }]);
                        self.expr(&read, &facts, 0);
                        panic!("stale fact accepted");
                    }
                }
                TypedStmt::Expr(s) => {
                    self.out.push(25);
                    self.expr(&s.expr, &facts, 0);
                }
                TypedStmt::If(i) => {
                    self.out.push(26);
                    self.expr(&i.condition, &facts, 0);
                    let mut pos = facts.clone();
                    let mut neg = facts.clone();
                    pos.extend(test(&i.condition, true));
                    neg.extend(test(&i.condition, false));
                    let left = self.body(&i.then_branch, pos, depth + 1);
                    let right = self.body(&i.else_branch, neg, depth + 1);
                    facts.retain(|f| left.contains(f) && right.contains(f));
                }
                TypedStmt::While(w) => {
                    // Never carry a pre-loop bound through an unchecked back edge.
                    self.out.push(27);
                    facts.clear();
                    self.expr(&w.condition, &facts, 0);
                    self.body(
                        &w.body,
                        test(&w.condition, true).into_iter().collect(),
                        depth + 1,
                    );
                }
                TypedStmt::Return(r) => {
                    self.out.push(28);
                    self.expr(r.value.as_ref().unwrap(), &facts, 0);
                }
                _ => panic!("statement"),
            }
        }
        facts
    }
}

fn encode(p: &TypedProgram, callee: &str) -> Vec<u64> {
    let [m] = p.modules.as_slice() else {
        panic!("module")
    };
    assert!(m.name == "tool" && !m.trusted && m.ring == Ring::Inner && m.def_id.0 == 0);
    assert!(p.records.is_empty() && p.enums.is_empty() && p.effect_ops.is_empty());
    assert!(p.effect_registry.names().eq(["FFI", "Unsafe"]));
    let full = format!("tool::{callee}");
    let [helper, entry] = m.functions.as_slice() else {
        panic!("functions")
    };
    let mut writer = Writer {
        callee: &full,
        main: false,
        out: vec![0x43445401],
    };
    for (main, f, name) in [(false, helper, callee), (true, entry, "tool_main")] {
        assert!(f.kind == TypedFunctionKind::ModuleFunction && f.externally_callable == main);
        assert_eq!(f.name, format!("tool::{name}"));
        assert_eq!(f.export_name, format!("tool__{name}"));
        assert!(
            f.captures.is_empty()
                && f.params.len() == 1 + usize::from(main)
                && f.effects.effects.is_empty()
        );
        assert!(f.ret == Type::I64 && f.ret_taint == TaintLabel::Public && !f.ret_flow);
        assert!(f.body.guaranteed_return);
        writer.main = main;
        ident(&mut writer.out, name);
        for param in &f.params {
            assert!(param.ty == Type::I64 && param.taint == TaintLabel::Public && !param.flow);
            assert_eq!(param.mutability, Mutability::Default);
            ident(&mut writer.out, &param.name);
        }
        writer.body(&f.body, Vec::new(), 0);
    }
    assert!(writer.out.len() <= 8192);
    writer.out
}

pub fn capture(o: &Observation, callee: &str) -> (Vec<u64>, Vec<u64>) {
    let c = o.compilation();
    let [m] = c.ast.modules.as_slice() else {
        panic!("AST module")
    };
    let [Item::FnDef(h), Item::FnDef(f)] = m.items.as_slice() else {
        panic!("AST functions")
    };
    assert!(m.name == "tool" && !m.trusted && m.ring == Ring::Inner);
    assert!(h.name == callee && h.visibility == Visibility::Private && h.effects.is_none());
    assert!(f.name == "tool_main" && f.visibility == Visibility::Public);
    assert!(matches!(f.effects.as_deref(),Some([name]) if name=="Alloc"));
    (
        encode(o.before_desugaring(), callee),
        encode(&c.typed, callee),
    )
}
