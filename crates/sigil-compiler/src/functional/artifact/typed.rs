//! Prefix coding of the closed typed fragment. Names are length-prefixed
//! UTF-8. Fixed fields (Public parameters, no captures etc.) are checked,
//! never inferred by a consumer from a certificate.
use super::{
    CaptureError::{Effect, Entry, Limit, Unsupported},
    EXPORT, Result, sized,
};
use crate::{
    Compilation,
    ast::{BinaryOp, Item, Literal, Mutability, Ring, TaintLabel, Visibility},
    type_check::Type,
    typed_ast::*,
};

pub(super) fn effect(c: &Compilation) -> Result<u8> {
    let [module] = c.ast.modules.as_slice() else {
        return Err(Entry);
    };
    let [Item::FnDef(f)] = module.items.as_slice() else {
        return Err(Effect);
    };
    if f.name != "tool_main"
        || f.visibility != Visibility::Public
        || !f.type_params.is_empty()
        || !f.param_refinements.is_empty()
        || f.return_refinement.is_some()
        || !f.region_outlives.is_empty()
    {
        return Err(Entry);
    }
    // Inspect original names, before any missing registry entry can be
    // mistaken for purity. v1 recognizes exactly one inert marker. Actual
    // allocation instructions and external calls remain excluded.
    match f.effects.as_deref() {
        None if c.effects_required.is_empty() => Ok(0),
        Some([]) if c.effects_required.is_empty() => Ok(1),
        Some([s]) if s == "Alloc" && c.effects_required == ["Alloc"] => Ok(2),
        _ => Err(Effect),
    }
}

pub(super) fn encode(p: &TypedProgram) -> Result<Vec<u8>> {
    let [m] = p.modules.as_slice() else {
        return Err(Entry);
    };
    let [f] = m.functions.as_slice() else {
        return Err(Entry);
    };
    if m.name != "tool"
        || m.trusted
        || m.ring != Ring::Inner
        || m.def_id.0 != 0
        || f.kind != TypedFunctionKind::ModuleFunction
        || !f.externally_callable
        || !f.captures.is_empty()
        || f.params.len() != 2
        || f.name != "tool::tool_main"
        || f.export_name != EXPORT
        || f.ret != Type::I64
        || f.ret_taint != TaintLabel::Public
        || f.ret_flow
        || !p.records.is_empty()
        || !p.enums.is_empty()
    {
        return Err(Entry);
    }
    if !p.effect_ops.is_empty()
        || !f.effects.effects.is_empty()
        || !p.effect_registry.names().eq(["FFI", "Unsafe"])
        || p.effect_registry.lookup("FFI") != Some(0)
        || p.effect_registry.lookup("Unsafe") != Some(1)
    {
        return Err(Effect);
    }
    let mut b = vec![1];
    for param in &f.params {
        if param.ty != Type::I64
            || param.flow
            || param.taint != TaintLabel::Public
            || param.mutability != Mutability::Default
        {
            return Err(Entry);
        }
        sized(&mut b, param.name.as_bytes())?;
    }
    block(&mut b, &f.body, 0)?;
    Ok(b)
}

fn ty(b: &mut Vec<u8>, t: &Type) -> Result<()> {
    match t {
        Type::I64 => b.push(0),
        Type::Bool => b.push(1),
        Type::IntLit(n) => {
            b.push(2);
            b.extend_from_slice(&n.to_le_bytes());
        }
        _ => return Err(Unsupported("typed value")),
    }
    Ok(())
}

fn expression(b: &mut Vec<u8>, e: &TypedExpr, depth: u32) -> Result<()> {
    if depth > 64 {
        return Err(Limit);
    }
    if e.refinement.is_some() {
        return Err(Unsupported("typed refinement"));
    }
    ty(b, &e.ty)?;
    match &e.kind {
        TypedExprKind::Literal(Literal::Int(n)) => {
            b.push(0);
            b.extend_from_slice(&n.to_le_bytes());
        }
        TypedExprKind::Local(name) => {
            b.push(1);
            sized(b, name.as_bytes())?;
        }
        TypedExprKind::Binary(bin) => {
            b.push(match bin.op {
                BinaryOp::Add => 2,
                BinaryOp::Mul => 3,
                BinaryOp::Lt => 4,
                BinaryOp::Eq => 5,
                _ => return Err(Unsupported("typed binary operator")),
            });
            expression(b, &bin.lhs, depth + 1)?;
            expression(b, &bin.rhs, depth + 1)?;
        }
        TypedExprKind::Intrinsic(i) if i.kind == TypedIntrinsicKind::Load8 && i.args.len() == 1 => {
            b.push(6);
            expression(b, &i.args[0], depth + 1)?;
        }
        _ => return Err(Unsupported("typed expression")),
    }
    Ok(())
}

fn block(b: &mut Vec<u8>, body: &TypedBlock, depth: u32) -> Result<()> {
    if depth > 64 || body.statements.len() > 1024 {
        return Err(Limit);
    }
    b.push(body.guaranteed_return.into());
    b.extend_from_slice(&(body.statements.len() as u32).to_le_bytes());
    for s in &body.statements {
        match s {
            TypedStmt::Let(l) if l.taint.is_none() => {
                b.extend([0, l.mutable.into()]);
                sized(b, l.name.as_bytes())?;
                ty(b, &l.ty)?;
                expression(b, &l.value, depth + 1)?;
            }
            TypedStmt::Assign(a) if a.op.is_none() => {
                b.push(1);
                expression(b, &a.place, depth + 1)?;
                expression(b, &a.value, depth + 1)?;
            }
            TypedStmt::If(i) => {
                b.push(2);
                expression(b, &i.condition, depth + 1)?;
                block(b, &i.then_branch, depth + 1)?;
                block(b, &i.else_branch, depth + 1)?;
            }
            TypedStmt::While(w) => {
                b.push(3);
                expression(b, &w.condition, depth + 1)?;
                block(b, &w.body, depth + 1)?;
            }
            TypedStmt::Return(r) => {
                b.push(4);
                expression(b, r.value.as_ref().ok_or(Entry)?, depth + 1)?;
            }
            _ => return Err(Unsupported("typed statement")),
        }
    }
    Ok(())
}
