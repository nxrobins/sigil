//! Offline projection for the four Base64 examples. No launch path.
mod typed;
use sigil_compiler::{
    CompilerContext,
    air::{
        self, AirFunction, AirFunctionKind, AirProgram, AirStmt, AirTerminator, AirType, AirValue,
        BlockId, VarId,
    },
    ast::{BinaryOp, Ring},
    compiler_context::HostContractProfile,
    functional::{self, CaptureError},
};
use std::io::{self, Write};

fn op(stmt: &AirStmt) -> [u64; 5] {
    let id = |v: &VarId| u64::from(v.0);
    match stmt {
        AirStmt::Assign { dst, val } => match val {
            AirValue::IntLit(n) => [0, id(dst), *n as u64, 0, 0],
            AirValue::Var(x) => [1, id(dst), id(x), 0, 0],
            AirValue::Binary { op, lhs, rhs } => {
                let tag = match op {
                    BinaryOp::Div => 5,
                    BinaryOp::Eq => 13,
                    BinaryOp::Gt => 18,
                    BinaryOp::Add => 2,
                    BinaryOp::Mul => 3,
                    BinaryOp::Lt => 4,
                    BinaryOp::Sub => 12,
                    BinaryOp::GtEq => 16,
                    BinaryOp::LtEq => 17,
                    _ => panic!("unsupported operator"),
                };
                [tag, id(dst), id(lhs), id(rhs), 0]
            }
            _ => panic!("unsupported value"),
        },
        AirStmt::Call {
            dst: Some(dst),
            func,
            args,
        } => {
            let [arg] = args.as_slice() else {
                panic!("expected unary helper")
            };
            [19, id(dst), func.0.into(), id(arg), 0]
        }
        AirStmt::IntrinsicLoad8 { dst, ptr } => [6, id(dst), id(ptr), 0, 0],
        AirStmt::FuelDecrement { amount } => [11, (*amount).into(), 0, 0, 0],
        AirStmt::IntrinsicAlloc {
            dst,
            size,
            persistent: false,
        } => [14, id(dst), id(size), 0, 0],
        AirStmt::IntrinsicStore8 { ptr, val } => [15, id(ptr), id(val), 0, 0],
        _ => panic!("unsupported statement"),
    }
}

fn words(f: &AirFunction, name: &str, arity: usize) -> Vec<u64> {
    assert_eq!(f.entry_block, BlockId(0));
    assert_eq!(f.export_name, format!("tool__{name}"));
    assert_eq!(f.name, format!("tool::{name}"));
    assert_eq!(f.kind, AirFunctionKind::ModuleFunction);
    assert_eq!(f.ring, Ring::Inner);
    assert_eq!(f.params.len(), arity);
    assert!(f.params.iter().all(|(_, ty)| *ty == AirType::I64));
    assert_eq!(f.ret, AirType::I64);
    assert!(f.locals.len() + arity <= 256 && (1..=64).contains(&f.blocks.len()));
    let mut result = vec![0x43444101, arity as u64, (f.locals.len() + arity) as u64];
    for (n, (v, ty)) in f.params.iter().chain(&f.locals).enumerate() {
        assert_eq!(v.0 as usize, n);
        result.push(match ty {
            AirType::I64 => 0,
            AirType::Bool => 1,
            AirType::Unit => 2,
            _ => panic!("unsupported slot"),
        });
    }
    let mut blocks: Vec<_> = f.blocks.iter().collect();
    blocks.sort_by_key(|b| b.id);
    result.push(blocks.len() as u64);
    for (n, block) in blocks.into_iter().enumerate() {
        assert_eq!(block.id.0 as usize, n);
        assert!(block.stmts.len() < 1024);
        result.push(block.stmts.len() as u64 + 1);
        for s in &block.stmts {
            result.extend(op(s));
        }
        result.extend(match &block.terminator {
            AirTerminator::Return(Some(x)) => [7, x.0.into(), 0, 0, 0],
            AirTerminator::Jump(b) => [8, b.0.into(), 0, 0, 0],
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
                merge_block.map_or(0, |b| u64::from(b.0) + 1),
            ],
            _ => panic!("unsupported terminator"),
        });
    }
    assert!(result.len() <= 8192);
    result
}

fn project(p: &AirProgram, name: &str) {
    let [helper, entry] = p.functions.as_slice() else {
        panic!("function table")
    };
    println!("{:?}", words(helper, name, 1));
    println!("{:?}", words(entry, "tool_main", 2));
}

fn main() {
    let key = std::env::args().nth(1).unwrap();
    let (path, callee) = match key.as_str() {
        "encode" => ("tools/task017_base64.sigil", "base64_char"),
        "stream_encode" => ("proofs/lean/Codec/stream_encode.sigil", "symbol"),
        "decode" => ("proofs/lean/Codec/decode.sigil", "index_of"),
        "stream_decode" => ("proofs/lean/Codec/stream_decode.sigil", "value_of"),
        _ => panic!("unknown codec"),
    };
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
    assert_eq!(c.effects_required, ["Alloc"]);
    assert_eq!(c.formal_security_report.model_version, 9);
    assert_eq!(obs.artifact().unwrap_err(), CaptureError::Effect);
    let csir = obs.project().unwrap();
    assert_eq!(sigil_formal_bridge::verify_v9(&csir), Ok(0));
    // Validate both typed trees before writing any witness bytes.
    let (t, d) = typed::capture(&obs, callee);
    println!("{}", sigil_compiler::package::compiler_identity_hash());
    println!("{}", c.formal_security_report.csir_fingerprint);
    println!("{t:?}");
    println!("{d:?}");
    for p in [obs.before_memory(), obs.before_fuel(), &c.air] {
        project(p, callee)
    }
    let mut out = io::stdout().lock();
    for data in [&csir, &c.wasm_inner] {
        assert!(!data.is_empty() && data.len() <= 4 << 20);
        out.write_all(&(data.len() as u32).to_le_bytes()).unwrap();
        out.write_all(data).unwrap();
    }
}
