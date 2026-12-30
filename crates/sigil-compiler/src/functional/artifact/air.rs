//! Small exact AIR language shared with proofs/lean/Functional. Block and
//! local IDs are dense. The host owns one immutable input region. There
//! are no other allocation, store, call or capability operations.
use super::{
    CaptureError::{self, Entry, SecuritySubject, Unsupported},
    EXPORT, Result,
};
use crate::{
    air::*,
    ast::{BinaryOp, Ring, TaintLabel},
};
use std::collections::BTreeMap;

// [tag, a, b, c, d]. Unused fields must be zero. Branch d encodes
// optional merge as 0 or id+1. Integers are two's-complement bit patterns.
pub(super) type Record = [u64; 5];

pub(super) struct Image {
    pub types: Vec<u64>,
    pub blocks: Vec<Vec<Record>>,
}

fn statement(stmt: &AirStmt, metered: bool) -> Result<Record> {
    use AirStmt::*;
    match stmt {
        Assign { dst, val } => {
            let x = u64::from(dst.0);
            Ok(match val {
                AirValue::IntLit(n) => [0, x, *n as u64, 0, 0],
                AirValue::Var(v) => [1, x, v.0.into(), 0, 0],
                AirValue::Binary { lhs, op, rhs } => {
                    let tag = match op {
                        BinaryOp::Add => 2,
                        BinaryOp::Mul => 3,
                        BinaryOp::Lt => 4,
                        BinaryOp::Eq => 5,
                        BinaryOp::Sub => return Err(Unsupported("BinaryOp::Sub")),
                        BinaryOp::Div => return Err(Unsupported("BinaryOp::Div")),
                        BinaryOp::Mod => return Err(Unsupported("BinaryOp::Mod")),
                        BinaryOp::Shl => return Err(Unsupported("BinaryOp::Shl")),
                        BinaryOp::Shr => return Err(Unsupported("BinaryOp::Shr")),
                        BinaryOp::BitAnd => return Err(Unsupported("BinaryOp::BitAnd")),
                        BinaryOp::BitOr => return Err(Unsupported("BinaryOp::BitOr")),
                        BinaryOp::LogicalAnd => return Err(Unsupported("BinaryOp::LogicalAnd")),
                        BinaryOp::LogicalOr => return Err(Unsupported("BinaryOp::LogicalOr")),
                        BinaryOp::LtEq => return Err(Unsupported("BinaryOp::LtEq")),
                        BinaryOp::Gt => return Err(Unsupported("BinaryOp::Gt")),
                        BinaryOp::GtEq => return Err(Unsupported("BinaryOp::GtEq")),
                        BinaryOp::NotEq => return Err(Unsupported("BinaryOp::NotEq")),
                    };
                    [tag, x, lhs.0.into(), rhs.0.into(), 0]
                }
                AirValue::FloatLit(_) => return Err(Unsupported("AirValue::FloatLit")),
                AirValue::BoolLit(_) => return Err(Unsupported("AirValue::BoolLit")),
                AirValue::StrLit(_) => return Err(Unsupported("AirValue::StrLit")),
                AirValue::UnitLit => return Err(Unsupported("AirValue::UnitLit")),
                AirValue::RecordConstruct { .. } => {
                    return Err(Unsupported("AirValue::RecordConstruct"));
                }
            })
        }
        IntrinsicLoad8 { dst, ptr } => Ok([6, dst.0.into(), ptr.0.into(), 0, 0]),
        FuelDecrement { amount } if metered => Ok([11, (*amount).into(), 0, 0, 0]),
        // Exhaustive matching makes every extension a review decision.
        other => Err(Unsupported(unsupported_name(other))),
    }
}

fn unsupported_name(stmt: &AirStmt) -> &'static str {
    macro_rules! names {
        ($($item:ident),+ $(,)?) => {
            match stmt { $(AirStmt::$item { .. } => concat!("AirStmt::", stringify!($item))),+ }
        };
    }
    names!(
        Assign,
        StoreField,
        LoadField,
        StateRead,
        StateWrite,
        SecurityRelease,
        Call,
        FuelDecrement,
        MessageSend,
        MessageAsk,
        ResultTry,
        OptionTry,
        ArrayOrSliceContains,
        StrBytesEq,
        SliceOptionElem,
        SpawnActor,
        CapRestrict,
        CapSplit,
        CapDraw,
        CapMint,
        SlotNew,
        SlotPut,
        SlotTake,
        SerializeMessage,
        DeserializeMessage,
        PromoteBytes,
        BumpAlloc,
        IntrinsicAlloc,
        IntrinsicLoad8,
        IntrinsicStore8,
        IntrinsicCtEq,
        IntrinsicCtSelect,
        IntrinsicCtLt,
        LoadDynamic,
        StoreDynamic,
        TrapIf,
        WrapI64,
        ExtendU32,
        SignExtendI32,
        CallIndirect,
        GrantBegin,
        GrantEnd,
        Borrow,
        ExternCall,
        RegionBegin,
        RegionEnd
    )
}

impl Image {
    pub(super) fn new(program: &AirProgram, metered: bool) -> Result<Self> {
        let [f] = program.functions.as_slice() else {
            return Err(Entry);
        };
        if f.entry_block != BlockId(0)
            || f.export_name != EXPORT
            || f.name != "tool::tool_main"
            || f.kind != AirFunctionKind::ModuleFunction
            || f.ring != Ring::Inner
            || f.params != [(VarId(0), AirType::I64), (VarId(1), AirType::I64)]
            || f.ret != AirType::I64
        {
            return Err(Entry);
        }
        let meta = &f.security;
        if f.locals.len() > 254
            || f.blocks.is_empty()
            || f.blocks.len() > 64
            || f.blocks.iter().map(|b| b.stmts.len() + 1).sum::<usize>() > 1024
        {
            return Err(CaptureError::Limit);
        }
        let mut types = Vec::new();
        for (id, ty) in f.params.iter().chain(&f.locals) {
            if id.0 as usize != types.len() {
                return Err(Unsupported("noncanonical local ID"));
            }
            types.push(match ty {
                AirType::I64 => 0,
                AirType::Bool => 1,
                AirType::Unit => return Err(Unsupported("AirType::Unit")),
                AirType::I32 => return Err(Unsupported("AirType::I32")),
                AirType::U32 => return Err(Unsupported("AirType::U32")),
                AirType::U64 => return Err(Unsupported("AirType::U64")),
                AirType::F64 => return Err(Unsupported("AirType::F64")),
                AirType::Ptr => return Err(Unsupported("AirType::Ptr")),
            });
            let label = if id.0 < 2 {
                AirLabelContract::Concrete(TaintLabel::Public)
            } else {
                AirLabelContract::Inferred
            };
            if f.value_kinds.get(id) != Some(&AirValueKind::Copy)
                || meta.value_contracts.get(id) != Some(&label)
            {
                return Err(SecuritySubject);
            }
        }
        let mut blocks = Vec::new();
        let mut policies = BTreeMap::new();
        let mut sorted: Vec<_> = f.blocks.iter().collect();
        sorted.sort_by_key(|b| b.id);
        for block in sorted {
            if block.id.0 as usize != blocks.len() {
                return Err(Unsupported("noncanonical block ID"));
            }
            let mut ops = block
                .stmts
                .iter()
                .map(|s| statement(s, metered))
                .collect::<Result<Vec<_>>>()?;
            use AirTerminator::*;
            ops.push(match &block.terminator {
                Return(Some(v)) => [7, v.0.into(), 0, 0, 0],
                Jump(b) => [8, b.0.into(), 0, 0, 0],
                Loop {
                    cond,
                    body_block,
                    exit_block,
                } => {
                    policies.insert(block.id, AirPolicyClass::Loop);
                    [
                        9,
                        cond.0.into(),
                        body_block.0.into(),
                        exit_block.0.into(),
                        0,
                    ]
                }
                Branch {
                    cond,
                    then_block,
                    else_block,
                    merge_block,
                } => {
                    policies.insert(block.id, AirPolicyClass::Branch);
                    [
                        10,
                        cond.0.into(),
                        then_block.0.into(),
                        else_block.0.into(),
                        merge_block.map_or(0, |b| u64::from(b.0) + 1),
                    ]
                }
                Return(None) => return Err(Unsupported("AirTerminator::Return without value")),
                Dispatch { .. } => return Err(Unsupported("AirTerminator::Dispatch")),
                Unreachable => return Err(Unsupported("AirTerminator::Unreachable")),
            });
            blocks.push(ops);
        }
        if !meta.externally_callable
            || meta.control_policy != policies
            || meta.value_contracts.len() != types.len()
            || f.value_kinds.len() != types.len()
            || meta.return_contract != AirLabelContract::Concrete(TaintLabel::Internal)
            || !meta.actor_operations.is_empty()
            || !meta.abortive_transfer_blocks.is_empty()
            || !meta.semantic_unreachable_blocks.is_empty()
            || !meta.state_contracts.is_empty()
        {
            return Err(SecuritySubject);
        }
        let this = Self { types, blocks };
        this.validate()?;
        Ok(this)
    }

    fn validate(&self) -> Result<()> {
        let var = |id: u64, ty| self.types.get(id as usize) == Some(&ty);
        let block = |id: u64| id < self.blocks.len() as u64;
        for &[op, x, y, z, m] in self.blocks.iter().flatten() {
            let ok = match op {
                0 => var(x, 0),
                1 | 6 => var(x, 0) && var(y, 0),
                2..=5 => var(x, u64::from(op >= 4)) && var(y, 0) && var(z, 0),
                7 => var(x, 0),
                8 => block(x),
                9 | 10 => var(x, 1) && block(y) && block(z) && m <= self.blocks.len() as u64,
                11 => x > 0,
                _ => false,
            };
            if !ok || (op <= 6 && x < 2) {
                return Err(Unsupported("AIR operand type or target"));
            }
        }
        Ok(())
    }

    pub(super) fn encode(&self) -> Vec<u8> {
        let mut words = vec![1, self.types.len() as u64];
        words.extend(&self.types);
        words.push(self.blocks.len() as u64);
        for block in &self.blocks {
            words.push(block.len() as u64);
            words.extend(block.iter().flatten());
        }
        words.into_iter().flat_map(u64::to_le_bytes).collect()
    }
}
