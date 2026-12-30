//! Opt-in snapshots for functional semantics research. No execution authority.
//!
//! Raw observations are available for regression comparisons. Only the
//! research feature adds a checked artifact and it always requires a fresh
//! solver-on compilation. No certificate or executable can be loaded from it.

#[cfg(feature = "functional-capture")]
mod artifact;
#[cfg(feature = "functional-capture")]
pub use artifact::{Artifact, CaptureError};

use crate::{
    Compilation, CompileError, CompilerContext, air::AirProgram, compiler,
    registries::AuthorityRegistry, source::SourceFile, typed_ast::TypedProgram,
};

pub(crate) struct Stages {
    pub typed: TypedProgram,
    pub a0: AirProgram,
    pub a1: AirProgram,
    pub authority_registry: AuthorityRegistry,
}

/// Immutable snapshots from one invocation. The final compilation owns D, A2 and W.
pub struct Observation {
    stages: Stages,
    compilation: Compilation,
    source: String,
    context: CompilerContext,
}

pub fn observe(
    name: &str,
    source: &str,
    context: &CompilerContext,
) -> Result<Observation, CompileError> {
    let mut stages = None;
    let compilation =
        compiler::observe_compilation(SourceFile::new(name, source), context, &mut stages)?;
    Ok(Observation {
        stages: stages.expect("successful compilation captured the verified AIR"),
        compilation,
        source: source.to_owned(),
        context: context.clone(),
    })
}

impl Observation {
    pub fn source(&self) -> &str {
        &self.source
    }
    pub fn compilation(&self) -> &Compilation {
        &self.compilation
    }
    pub fn before_desugaring(&self) -> &TypedProgram {
        &self.stages.typed
    }
    pub fn before_memory(&self) -> &AirProgram {
        &self.stages.a0
    }
    pub fn before_fuel(&self) -> &AirProgram {
        &self.stages.a1
    }
    pub fn project(&self) -> Result<Vec<u8>, String> {
        crate::formal::project_v9_declarations(
            &self.stages.typed,
            &self.stages.a0,
            &self.stages.authority_registry,
            &self.context,
        )
    }
}
