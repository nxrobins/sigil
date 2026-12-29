//! Typed and desugared encodings for the expression research subjects.
//! The kernel checks lexical scope and path clauses against the control graph.
use sigil_compiler::{
    ast::{
        Item, Literal, Mutability, RefinementOp as Pred, RefinementRhs, Ring, TaintLabel,
        Visibility,
    },
    functional::Observation,
    type_check::Type,
    typed_ast::*,
};

fn ident(out: &mut Vec<u64>, s: &str) {
    assert!(!s.is_empty() && s.len() <= 64 && s.is_ascii());
    out.push(s.len() as u64);
    out.extend(s.bytes().map(u64::from));
}

#[derive(Default)]
struct Writer {
    out: Vec<u64>,
}

impl Writer {
    fn expr(&mut self, e: &TypedExpr, depth: u32) {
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
                self.out.push(super::binary(&b.op));
                self.expr(&b.lhs, depth + 1);
                self.expr(&b.rhs, depth + 1);
            }
            TypedExprKind::Intrinsic(i) => {
                let (tag, n) = match i.kind {
                    TypedIntrinsicKind::Load8 => (6, 1),
                    TypedIntrinsicKind::Alloc => (14, 1),
                    TypedIntrinsicKind::Store8 => (15, 2),
                    _ => panic!("intrinsic"),
                };
                self.out.push(tag);
                assert_eq!(i.args.len(), n);
                for arg in &i.args {
                    self.expr(arg, depth + 1)
                }
            }
            _ => panic!("expression"),
        }
    }

    fn body(&mut self, b: &TypedBlock, depth: u32) {
        assert!(depth < 32 && b.statements.len() <= 128);
        self.out
            .extend([b.statements.len() as u64, b.guaranteed_return as u64]);
        for stmt in &b.statements {
            match stmt {
                TypedStmt::Let(l) => {
                    assert!(l.taint.is_none() && l.ty == Type::I64);
                    self.out.push(if l.mutable { 21 } else { 20 });
                    ident(&mut self.out, &l.name);
                    self.expr(&l.value, 0);
                }
                TypedStmt::Assign(a) => {
                    assert!(a.op.is_none());
                    let TypedExprKind::Local(_) = &a.place.kind else {
                        panic!("assignment")
                    };
                    self.out.push(22);
                    self.expr(&a.place, 0);
                    self.expr(&a.value, 0);
                }
                TypedStmt::Expr(s) => {
                    self.out.push(25);
                    self.expr(&s.expr, 0);
                }
                TypedStmt::If(i) => {
                    self.out.push(26);
                    self.expr(&i.condition, 0);
                    self.body(&i.then_branch, depth + 1);
                    self.body(&i.else_branch, depth + 1);
                }
                TypedStmt::While(w) => {
                    self.out.push(27);
                    self.expr(&w.condition, 0);
                    self.body(&w.body, depth + 1);
                }
                TypedStmt::Return(r) => {
                    self.out.push(28);
                    self.expr(r.value.as_ref().unwrap(), 0);
                }
                _ => panic!("statement"),
            }
        }
    }
}

fn encode(p: &TypedProgram) -> Vec<u64> {
    let [m] = p.modules.as_slice() else {
        panic!("module")
    };
    assert!(m.name == "tool" && !m.trusted && m.ring == Ring::Inner && m.def_id.0 == 0);
    assert!(p.records.is_empty() && p.enums.is_empty() && p.effect_ops.is_empty());
    assert!(p.effect_registry.names().eq(["FFI", "Unsafe"]));
    let [f] = m.functions.as_slice() else {
        panic!("functions")
    };
    assert!(f.kind == TypedFunctionKind::ModuleFunction && f.externally_callable);
    assert_eq!(f.name, "tool::tool_main");
    assert_eq!(f.export_name, "tool__tool_main");
    assert!(f.captures.is_empty() && f.params.len() == 2 && f.effects.effects.is_empty());
    assert!(f.ret == Type::I64 && f.ret_taint == TaintLabel::Public && !f.ret_flow);
    assert!(f.body.guaranteed_return);
    let mut writer = Writer::default();
    writer.out.push(0x45585401);
    ident(&mut writer.out, &f.name);
    for param in &f.params {
        assert!(param.ty == Type::I64 && param.taint == TaintLabel::Public && !param.flow);
        assert_eq!(param.mutability, Mutability::Default);
        ident(&mut writer.out, &param.name);
    }
    writer.body(&f.body, 0);
    assert!(writer.out.len() <= 8192);
    writer.out
}

pub fn dump(o: &Observation) {
    let c = o.compilation();
    let [m] = c.ast.modules.as_slice() else {
        panic!("AST module")
    };
    let [Item::FnDef(f)] = m.items.as_slice() else {
        panic!("AST functions")
    };
    assert!(m.name == "tool" && !m.trusted && m.ring == Ring::Inner);
    assert!(f.name == "tool_main" && f.visibility == Visibility::Public);
    assert!(matches!(f.effects.as_deref(),Some([name]) if name=="Alloc"));
    println!("{:?}", encode(o.before_desugaring()));
    println!("{:?}", encode(&c.typed));
}
