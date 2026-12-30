//! v1 accepts a single layout. Compare the complete declaration bytes
//! (including ordered imports) and profile, then check the instruction
//! subset in the one variable section. No instantiation or execution.
use super::{
    CaptureError::{Malformed, Unsupported},
    Result,
};
use sigil_abi::host_contract::HostProfileRequirement;
use wasmparser::{Operator::*, Parser, Payload, ValType, Validator, WasmFeatures};

pub(super) const HOST: [u8; 32] = [
    0x9e, 0x91, 0xaf, 0xc1, 0xad, 0xd6, 0x9d, 0x84, 0xaf, 0x57, 0x71, 0x10, 0xcc, 0xc0, 0x2c, 0x50,
    0xf6, 0x61, 0xe8, 0x18, 0x87, 0xdf, 0x97, 0x7c, 0x38, 0x6c, 0x95, 0x97, 0x61, 0xb7, 0x74, 0x3b,
];

// Reviewed M0 binary fragments. Shared by echo and first-line, independent
// of the emitter's code and the host import constants it consumes.
const DECLARATIONS: &[&[u8]] = &[
    // Header
    b"\x00asm\x01\x00\x00\x00",
    // Function types 0..8. Type 8 is (i64, i64) -> i64.
    b"\x019\t`\x01\x7f\x00`\x04\x7f\x7f\x7f\x7f\x00`\x05\x7f\x7f\x7f\x7f~\x01~`\x05\x7f\x7f\x7f\x7f\x7f\x01\x7f`\x01\x7f\x01\x7f`\x02\x7f\x7f\x01\x7f`\x02\x7f~\x01\x7f`\x00\x01\x7f`\x02~~\x01~",
    // Eight fixed runtime functions
    b"\x02\x85\x01\x08\x05sigil\x0efuel_decrement\x00\x00\x05sigil\x04send\x00\x01\x05sigil\x03ask\x00\x02\x05sigil\x05spawn\x00\x03\x05sigil\x05alloc\x00\x04\x05sigil\x0ccap_restrict\x00\x05\x05sigil\tcap_split\x00\x06\x05sigil\x08cap_mint\x00\x07",
    // One defined function, type index 8
    b"\x03\x02\x01\x08",
    // One fixed funcref slot
    b"\x04\x05\x01p\x01\x01\x01",
    // One initial page
    b"\x05\x03\x01\x00\x01",
    // Mutable i32 BUMP_PTR, initialized to 1024
    b"\x06\x07\x01\x7f\x01A\x80\x08\x0b",
    // memory, BUMP_PTR, tool__tool_main at function index 8
    b"\x07'\x03\x06memory\x02\x00\x08BUMP_PTR\x03\x00\x0ftool__tool_main\x00\x08",
    // Table element 0 points at function 8
    b"\t\t\x01\x02\x00A\x00\x0b\x00\x01\x08",
];

pub(super) fn inspect(bytes: &[u8], requirement: HostProfileRequirement) -> Result<Vec<u8>> {
    let mut tail = bytes;
    for header in DECLARATIONS {
        tail = tail
            .strip_prefix(*header)
            .ok_or(Unsupported("Wasm declarations"))?;
    }
    if tail.first() != Some(&10) {
        return Err(Malformed);
    }
    let features = WasmFeatures::WASM1 | WasmFeatures::BULK_MEMORY | WasmFeatures::REFERENCE_TYPES;
    Validator::new_with_features(features)
        .validate_all(bytes)
        .map_err(|_| Malformed)?;
    let mut body_seen = false;
    let mut profile_seen = false;
    for item in Parser::new(0).parse_all(bytes) {
        match item.map_err(|_| Malformed)? {
            Payload::CodeSectionEntry(body) if !body_seen => {
                body_seen = true;
                for local in body.get_locals_reader().map_err(|_| Malformed)? {
                    if !matches!(local.map_err(|_| Malformed)?.1, ValType::I32 | ValType::I64) {
                        return Err(Unsupported("Wasm local"));
                    }
                }
                for op in body.get_operators_reader().map_err(|_| Malformed)? {
                    match op.map_err(|_| Malformed)? {
                        LocalGet { .. }
                        | LocalSet { .. }
                        | I64Const { .. }
                        | I32Const { .. }
                        | I64Add
                        | I64Mul
                        | I64LtS
                        | I64Eq
                        | I32Eqz
                        | I32WrapI64
                        | I64ExtendI32U
                        | I32Load8U {
                            memarg:
                                wasmparser::MemArg {
                                    offset: 0,
                                    memory: 0,
                                    ..
                                },
                        }
                        | Call { function_index: 0 }
                        | Br { .. }
                        | BrIf { .. }
                        | Else
                        | End
                        | Return
                        | Block {
                            blockty: wasmparser::BlockType::Empty,
                        }
                        | Loop {
                            blockty: wasmparser::BlockType::Empty,
                        }
                        | If {
                            blockty: wasmparser::BlockType::Empty,
                        } => {}
                        _ => return Err(Unsupported("Wasm instruction")),
                    }
                }
            }
            Payload::CustomSection(s)
                if body_seen
                    && !profile_seen
                    && s.name() == sigil_abi::host_contract::HOST_PROFILE_SECTION
                    && s.data() == requirement.encode()
                    && s.range().end == bytes.len() =>
            {
                profile_seen = true
            }
            Payload::End(_) if body_seen && profile_seen => {}
            _ if body_seen => return Err(Malformed),
            _ => {}
        }
    }
    if !profile_seen {
        return Err(Malformed);
    }
    // Section 11 records the inner ring, selected function index and the
    // declaration bytes checked above. All other exports are data.
    let mut entry = vec![0, 8];
    entry.extend(DECLARATIONS.concat());
    Ok(entry)
}

#[cfg(all(test, feature = "solver"))]
mod tests {
    use super::super::profile;
    use super::*;

    #[test]
    fn import_entry_code_and_profile_are_independently_checked() {
        let context = profile::profile();
        let requirement = context
            .host_requirement()
            .expect("the fixture pins a host requirement");
        for source in [profile::ECHO, profile::LINE, profile::OMIT] {
            let obs = crate::functional::observe("pilot.sigil", source, &context)
                .expect("the original fixture passes ordinary checks");
            let bytes = &obs.compilation().wasm_inner;
            inspect(bytes, requirement).expect("the emitted module matches the profile");
            for index in [8, 70, 206, 220, 267, 279, bytes.len() - 1] {
                let mut changed = bytes.clone();
                changed[index] ^= 1;
                assert!(inspect(&changed, requirement).is_err());
            }
            // Replace a real i64.mul by the equally well-typed i64.div_u.
            let mut changed = bytes.clone();
            let offset = Parser::new(0)
                .parse_all(bytes)
                .find_map(|p| {
                    let Payload::CodeSectionEntry(body) = p.expect("the validated module parses")
                    else {
                        return None;
                    };
                    body.get_operators_reader()
                        .expect("the validated body has instructions")
                        .into_iter_with_offsets()
                        .find_map(|pair| {
                            let (op, pos) = pair.expect("the validated instruction decodes");
                            matches!(op, I64Mul).then_some(pos)
                        })
                })
                .expect("the ABI packing sequence multiplies");
            changed[offset] = 0x80;
            Validator::new()
                .validate_all(&changed)
                .expect("the mutation preserves Wasm typing");
            assert_eq!(
                inspect(&changed, requirement).unwrap_err(),
                Unsupported("Wasm instruction")
            );
        }
    }
}
