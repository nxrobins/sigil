//! Export compiler-produced records for independent Lean replay. Synthetic
//! Public fixtures only. Never reads or overwrites external artifacts.
#[path = "../tests/support/functional_profile.rs"]
mod profile;

use sigil_compiler::{
    air::{AirFunctionKind, AirStmt, AirTerminator, AirType, AirValue, BlockId, VarId},
    ast::{BinaryOp, Ring},
    functional::{self, CaptureError},
};
use std::io::Write;

// Neither subtraction nor division belongs to the v1 profile. Preserve the
// refusal and send only the actual one-block A0 instructions of the two
// negative controls to a separate diagnostic check. No bundle is issued.
fn rejected_arithmetic(observed: &functional::Observation) -> Vec<u8> {
    assert_eq!(
        observed.artifact().unwrap_err(),
        CaptureError::Unsupported("BinaryOp::Sub")
    );
    let c = observed.compilation();
    assert!(c.capability_report.solver_verified && c.formal_security_report.model_version == 9);
    assert!(c.effects_required.is_empty() && c.wasm_outer.is_none());
    let [f] = observed.before_memory().functions.as_slice() else {
        panic!("expected one function")
    };
    assert_eq!(f.kind, AirFunctionKind::ModuleFunction);
    assert_eq!(f.ring, Ring::Inner);
    assert_eq!(f.export_name, "tool__tool_main");
    assert_eq!(
        f.params,
        [(VarId(0), AirType::I64), (VarId(1), AirType::I64)]
    );
    assert_eq!(f.ret, AirType::I64);
    assert_eq!(f.entry_block, BlockId(0));
    let [block] = f.blocks.as_slice() else {
        panic!("expected straight-line arithmetic")
    };
    assert_eq!(block.id, BlockId(0));
    let n = f.locals.len() + 2;
    assert!((4..=5).contains(&n) && block.stmts.len() <= 3);
    let mut words = vec![1, n as u64];
    for (index, (id, ty)) in f.params.iter().chain(&f.locals).enumerate() {
        assert_eq!(id.0 as usize, index);
        assert_eq!(*ty, AirType::I64);
        words.push(0);
    }
    words.extend([1, block.stmts.len() as u64 + 1]);
    for op in &block.stmts {
        let AirStmt::Assign { dst, val } = op else {
            panic!("expected assignment")
        };
        let x = u64::from(dst.0);
        words.extend(match val {
            AirValue::IntLit(v) => [0, x, *v as u64, 0, 0],
            AirValue::Binary { lhs, op, rhs } => {
                let tag = match op {
                    BinaryOp::Sub => 12,
                    BinaryOp::Div => 13,
                    _ => panic!("expected subtraction or signed division"),
                };
                [tag, x, lhs.0.into(), rhs.0.into(), 0]
            }
            _ => panic!("unknown diagnostic operand"),
        });
    }
    let AirTerminator::Return(Some(v)) = &block.terminator else {
        panic!("expected an explicit return")
    };
    words.extend([7, v.0.into(), 0, 0, 0]);
    words.into_iter().flat_map(u64::to_le_bytes).collect()
}

fn main() {
    let args: Vec<_> = std::env::args().skip(1).collect();
    #[cfg(feature = "json")]
    if args == ["compiler-identity"] {
        println!("{}", sigil_compiler::package::compiler_identity_hash());
        return;
    }
    let source = match args.first().map(String::as_str) {
        Some("echo") => profile::ECHO,
        Some("line") => profile::LINE,
        Some("omit") => profile::OMIT,
        Some("advance") => {
            include_str!("../../../docs/formal/functional/pilot/advance_first.sigil")
        }
        Some("stuck") => include_str!("../../../docs/formal/functional/fixtures/stuck.sigil"),
        Some("empty") => include_str!("../../../docs/formal/functional/fixtures/empty.sigil"),
        Some("error") => include_str!("../../../docs/formal/functional/fixtures/error.sigil"),
        Some("trap") => include_str!("../../../docs/formal/functional/fixtures/trap.sigil"),
        _ => panic!("unknown pilot"),
    };
    let observed = functional::observe("pilot.sigil", source, &profile::profile()).unwrap();
    if args.get(1).map(String::as_str) == Some("rejected") {
        std::io::stdout()
            .lock()
            .write_all(&rejected_arithmetic(&observed))
            .unwrap();
        return;
    }
    let artifact = observed.artifact().unwrap();
    let replay = observed.replay(artifact.bytes()).unwrap();
    let output = match args.get(1).map(String::as_str) {
        Some("air") => replay.air_bytes(),
        Some("bundle") => replay.bytes(),
        _ => panic!("expected air or bundle"),
    };
    std::io::stdout().lock().write_all(output).unwrap();
}
