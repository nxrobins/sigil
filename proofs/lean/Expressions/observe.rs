//! Research-only AIR for the expression interpreter and Wasm emitter.
//! No artifact can be constructed from these sections.
#[path = "../ExpressionTyped/typed.rs"]
mod typed;
use sigil_compiler::{
    CompilerContext,
    air::{self, AirFunctionKind, AirProgram, AirStmt, AirTerminator, AirType, AirValue, BlockId},
    ast::{BinaryOp, Ring},
    compiler_context::HostContractProfile,
    functional::{self, CaptureError},
};
use std::io::{self, Write};

fn binary(op: &BinaryOp) -> u64 {
    match op {
        BinaryOp::Add => 2,
        BinaryOp::Mul => 3,
        BinaryOp::Lt => 4,
        BinaryOp::Div => 5,
        BinaryOp::Sub => 12,
        BinaryOp::Eq => 13,
        BinaryOp::Gt => 18,
        BinaryOp::BitAnd => 20,
        BinaryOp::BitOr => 21,
        BinaryOp::Shr => 22,
        BinaryOp::Mod => 23,
        _ => panic!("unexpected operator"),
    }
}

fn words(p: &AirProgram) -> Vec<u64> {
    let [f] = p.functions.as_slice() else {
        panic!("extra function")
    };
    assert_eq!(f.entry_block, BlockId(0));
    assert_eq!(f.name, "tool::tool_main");
    assert_eq!(f.export_name, "tool__tool_main");
    assert_eq!(f.ring, Ring::Inner);
    assert_eq!(f.kind, AirFunctionKind::ModuleFunction);
    assert!(matches!(
        f.params.as_slice(),
        [(_, AirType::I64), (_, AirType::I64)]
    ));
    assert_eq!(f.ret, AirType::I64);
    assert!(f.locals.len() <= 254 && (1..=64).contains(&f.blocks.len()));
    let mut data = vec![0x45585001, (2 + f.locals.len()) as u64];
    for (index, (var, ty)) in f.params.iter().chain(&f.locals).enumerate() {
        assert_eq!(index, var.0 as usize);
        data.push(match ty {
            AirType::I64 => 0,
            AirType::Bool => 1,
            AirType::Unit => 2,
            _ => panic!("unsupported slot type"),
        });
    }
    let mut blocks = f.blocks.iter().collect::<Vec<_>>();
    blocks.sort_by_key(|b| b.id);
    data.push(blocks.len() as u64);
    for (index, b) in blocks.into_iter().enumerate() {
        assert_eq!(index, b.id.0 as usize);
        assert!(b.stmts.len() < 1024);
        data.push((1 + b.stmts.len()) as u64);
        for stmt in &b.stmts {
            data.extend(match stmt {
                AirStmt::Assign { dst, val } => match val {
                    AirValue::IntLit(w) => [0, dst.0.into(), *w as u64, 0, 0],
                    AirValue::Var(x) => [1, dst.0.into(), x.0.into(), 0, 0],
                    AirValue::Binary { op, lhs, rhs } => {
                        [binary(op), dst.0.into(), lhs.0.into(), rhs.0.into(), 0]
                    }
                    _ => panic!("unexpected expression"),
                },
                AirStmt::IntrinsicLoad8 { dst, ptr } => [6, dst.0.into(), ptr.0.into(), 0, 0],
                AirStmt::IntrinsicStore8 { ptr, val } => [15, ptr.0.into(), val.0.into(), 0, 0],
                AirStmt::IntrinsicAlloc {
                    dst,
                    size,
                    persistent: false,
                } => [14, dst.0.into(), size.0.into(), 0, 0],
                AirStmt::FuelDecrement { amount } => [11, (*amount).into(), 0, 0, 0],
                _ => panic!("unexpected operation"),
            });
        }
        data.extend(match &b.terminator {
            AirTerminator::Return(Some(x)) => [7, x.0.into(), 0, 0, 0],
            AirTerminator::Jump(k) => [8, k.0.into(), 0, 0, 0],
            AirTerminator::Loop {
                cond,
                body_block,
                exit_block,
            } => [
                9,
                cond.0.into(),
                body_block.0.into(),
                exit_block.0.into(),
                0,
            ],
            AirTerminator::Branch {
                cond,
                then_block,
                else_block,
                merge_block,
            } => [
                10,
                cond.0.into(),
                then_block.0.into(),
                else_block.0.into(),
                merge_block.map_or(0, |k| u64::from(k.0) + 1),
            ],
            _ => panic!("unexpected terminator"),
        });
    }
    assert!(data.len() <= 8192);
    data
}

fn main() {
    let path = match std::env::args().nth(1).as_deref() {
        Some("interpret") => "proofs/lean/Expressions/interpret.sigil",
        Some("compile") => "proofs/lean/Expressions/compile.sigil",
        _ => panic!("unknown subject"),
    };
    let source = std::fs::read_to_string(path).unwrap();
    let host = std::fs::read_to_string("docs/formal/functional/host-v1.hex").unwrap();
    let bytes = (0..host.trim().len())
        .step_by(2)
        .map(|i| u8::from_str_radix(&host[i..i + 2], 16).unwrap())
        .collect::<Vec<_>>();
    let ctx = CompilerContext::with_host_profile(HostContractProfile::decode(&bytes).unwrap());
    let obs = functional::observe(path, &source, &ctx).unwrap();
    let c = obs.compilation();
    let ordinary =
        sigil_compiler::compile_named_module_with_context(path, &source, Default::default(), &ctx)
            .unwrap();
    for item in [c, &ordinary] {
        assert!(item.capability_report.solver_verified && item.wasm_outer.is_none());
        assert_eq!(item.effects_required, ["Alloc"]);
        assert_eq!(item.formal_security_report.model_version, 9);
    }
    assert_eq!(obs.source(), source);
    assert_eq!(obs.before_desugaring(), &c.typed);
    assert_eq!(obs.before_memory(), &air::lower(&c.typed));
    assert_eq!(obs.before_memory(), obs.before_fuel());
    assert_eq!(c.typed, ordinary.typed);
    assert_eq!(c.air, ordinary.air);
    assert_eq!(c.fuel_plan, ordinary.fuel_plan);
    assert_eq!(c.wasm_inner, ordinary.wasm_inner);
    assert_eq!(c.formal_security_report, ordinary.formal_security_report);
    assert_eq!(
        obs.artifact().unwrap_err(),
        CaptureError::Unsupported("AirType::Unit")
    );
    let csir = obs.project().unwrap();
    assert_eq!(sigil_formal_bridge::verify_v9(&csir), Ok(0));
    typed::dump(&obs);
    println!("{}", sigil_compiler::package::compiler_identity_hash());
    println!("{}", c.formal_security_report.csir_fingerprint);
    for stage in [obs.before_memory(), obs.before_fuel(), &c.air] {
        println!("{:?}", words(stage));
    }
    let mut out = io::stdout().lock();
    for bytes in [&csir, &c.wasm_inner] {
        assert!(!bytes.is_empty() && bytes.len() <= 4 << 20);
        out.write_all(&(bytes.len() as u32).to_le_bytes()).unwrap();
        out.write_all(bytes).unwrap();
    }
}
