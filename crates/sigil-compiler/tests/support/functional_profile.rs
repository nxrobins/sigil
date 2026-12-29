use sigil_compiler::{CompilerContext, compiler_context::HostContractProfile};

pub const ECHO: &str = include_str!("../../../../tools/task001_echo.sigil");
pub const LINE: &str = include_str!("../../../../docs/formal/functional/fixtures/first_line.sigil");
pub const OMIT: &str = include_str!("../../../../docs/formal/functional/fixtures/omit_lf.sigil");

pub fn profile() -> CompilerContext {
    let hex = include_str!("../../../../docs/formal/functional/host-v1.hex").trim();
    assert_eq!(hex.len() % 2, 0);
    let bytes: Vec<_> = (0..hex.len())
        .step_by(2)
        .map(|i| u8::from_str_radix(&hex[i..i + 2], 16).unwrap())
        .collect();
    CompilerContext::with_host_profile(HostContractProfile::decode(&bytes).unwrap())
}
