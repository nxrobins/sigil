//! Version 1, closed scalar tool profile. Every accepted subject comes
//! from a fresh compile. No untrusted section is ever deserialized as a
//! compiler object. A reader must match the unique independently rebuilt
//! encoding, including all section tags, lengths, and the end of input.

mod air;
mod binding;
mod typed;
mod wasm;

#[cfg(all(test, feature = "solver"))]
mod profile {
    use crate as sigil_compiler;
    include!(concat!(
        env!("CARGO_MANIFEST_DIR"),
        "/tests/support/functional_profile.rs"
    ));
}

use super::{Observation, observe};
use crate::CompilerContext;
use sha2::{Digest, Sha256};

const LIMIT: usize = 4 * 1024 * 1024;
const HEADER: &[u8] = b"SIGIL-FC\x01";
const EXPORT: &str = "tool__tool_main";

#[derive(Debug, Clone, PartialEq, Eq)]
pub enum CaptureError {
    SolverRequired,
    HostProfile,
    Entry,
    Effect,
    Unsupported(&'static str),
    SecuritySubject,
    Malformed,
    ChangedSection(u8),
    Limit,
}

type Result<T> = std::result::Result<T, CaptureError>;

/// Inert, bounded record. Carries no verdict about functional correctness.
#[derive(Debug)]
pub struct Artifact {
    bytes: Vec<u8>,
    sections: [std::ops::Range<usize>; 13],
}

impl Artifact {
    pub fn bytes(&self) -> &[u8] {
        &self.bytes
    }
    /// Exact interpreter input, also embedded in section 6.
    pub fn air_bytes(&self) -> &[u8] {
        &self.bytes[self.sections[5].clone()]
    }
    /// A0, A1, A2, selection, inner and outer from the same sealed record.
    /// Ranges are recorded when writing the sections. No caller-supplied
    /// offset or length is used to obtain a proof input.
    pub fn lowering_sections(&self) -> [&[u8]; 6] {
        [5, 6, 7, 10, 11, 12].map(|i: usize| &self.bytes[self.sections[i].clone()])
    }
}

fn sized(buf: &mut Vec<u8>, data: &[u8]) -> Result<()> {
    if buf.len().saturating_add(4).saturating_add(data.len()) > LIMIT {
        return Err(CaptureError::Limit);
    }
    buf.extend_from_slice(&(data.len() as u32).to_le_bytes());
    buf.extend_from_slice(data);
    Ok(())
}

impl Observation {
    /// Capture the scalar Public fragment only. No host is inferred from bytes.
    pub fn artifact(&self) -> Result<Artifact> {
        let c = &self.compilation;
        let report = &c.formal_security_report;
        if !crate::SOLVER_ENABLED || !c.capability_report.solver_verified {
            return Err(CaptureError::SolverRequired);
        }
        if self.source.len() > 65536 || c.wasm_inner.len() > 65536 {
            return Err(CaptureError::Limit);
        }
        let profile = self
            .context
            .host_profile()
            .ok_or(CaptureError::HostProfile)?;
        let requirement = self
            .context
            .host_requirement()
            .ok_or(CaptureError::HostProfile)?;
        if profile.identity() != "sigil-ephemeral-solver"
            || profile.revision() != 1
            || profile.fingerprint() != wasm::HOST
        {
            return Err(CaptureError::HostProfile);
        }
        if c.wasm_outer.is_some()
            || c.module_names != ["tool"]
            || !matches!(crate::tool_entry_capabilities(c), Ok(Some(caps)) if caps.is_empty())
        {
            return Err(CaptureError::Entry);
        }
        // Tags 1 and 2 are the entire frozen graph in this profile. An
        // ambient module or an independently replaced source is ineligible.
        let [file] = c.sources.files() else {
            return Err(CaptureError::SecuritySubject);
        };
        if file.name() != c.source_name || file.text() != self.source {
            return Err(CaptureError::SecuritySubject);
        }
        let marker = typed::effect(c)?;
        let initial = air::Image::new(self.before_memory(), false)?;
        let a1 = air::Image::new(self.before_fuel(), false)?;
        let a2 = air::Image::new(&c.air, true)?;
        let t = typed::encode(self.before_desugaring())?;
        let d = typed::encode(&c.typed)?;
        // This subset contains no handler elaboration or memory rewrite.
        if self.before_desugaring() != &c.typed
            || self.before_memory() != self.before_fuel()
            || crate::air::lower(&c.typed) != *self.before_memory()
        {
            return Err(CaptureError::SecuritySubject);
        }
        let csir = self.project().map_err(|_| CaptureError::SecuritySubject)?;
        if report.model_version != 9
            || csir.len() > LIMIT
            || format!("{:x}", Sha256::digest(&csir)) != report.csir_fingerprint
            || sigil_formal_bridge::verify_v9(&csir) != Ok(0)
        {
            return Err(CaptureError::SecuritySubject);
        }
        binding::check(&initial, &csir, profile)?;
        let entry = wasm::inspect(&c.wasm_inner, requirement)?;
        let mut info = vec![marker];
        sized(&mut info, include_bytes!("engine-v1.toml"))?;
        for text in [
            &report.lean_toolchain,
            &report.checker_source_fingerprint,
            &report.csir_fingerprint,
        ] {
            sized(&mut info, text.as_bytes())?;
        }
        for n in [
            report.checked_functions,
            report.checked_nodes,
            report.checked_capabilities,
            report.checked_flows,
            report.checked_releases,
            report.checked_ct_operations,
            c.fuel_budget,
        ] {
            info.extend_from_slice(&n.to_le_bytes());
        }
        let mut bytes = HEADER.to_vec();
        let mut ranges = std::array::from_fn(|_| 0..0);
        let initial = initial.encode();
        let a1 = a1.encode();
        let a2 = a2.encode();
        // Outer absence has its own required section. No dual-ring support in v1.
        let sections: [&[u8]; 13] = [
            c.source_name.as_bytes(),
            self.source.as_bytes(),
            profile.canonical_bytes(),
            &t,
            &d,
            &initial,
            &a1,
            &a2,
            &csir,
            &info,
            &entry,
            &c.wasm_inner,
            &[],
        ];
        for (i, data) in sections.into_iter().enumerate() {
            bytes.push((i + 1) as u8);
            sized(&mut bytes, data)?;
            ranges[i] = bytes.len() - data.len()..bytes.len();
        }
        Ok(Artifact {
            bytes,
            sections: ranges,
        })
    }

    /// Consume an observation at use. Recompile its frozen source under
    /// the host's own context, with the same default options and every
    /// security pass. No prior solver result or artifact authorizes a call.
    /// Return only the new compiler output and the new matching record.
    pub fn reverify(self, installed: &CompilerContext) -> Result<(Self, Artifact)> {
        if self.context != *installed {
            return Err(CaptureError::HostProfile);
        }
        let previous = self.artifact()?;
        let fresh = observe(&self.compilation.source_name, &self.source, installed)
            .map_err(|_| CaptureError::SecuritySubject)?;
        let record = fresh.replay(previous.bytes())?;
        Ok((fresh, record))
    }

    /// Replay against the observation chosen by the caller. The candidate
    /// supplies no inputs to parsing, compiler options, policy or execution.
    pub fn replay(&self, candidate: &[u8]) -> Result<Artifact> {
        if candidate.len() > LIMIT {
            return Err(CaptureError::Limit);
        }
        let mut raw = candidate
            .strip_prefix(HEADER)
            .ok_or(CaptureError::Malformed)?;
        let expected = self.artifact()?;
        let mut reference = &expected.bytes[HEADER.len()..];
        for tag in 1..=13 {
            let (prefix, tail) = raw.split_at_checked(5).ok_or(CaptureError::Malformed)?;
            if prefix[0] != tag {
                return Err(CaptureError::Malformed);
            }
            let size = u32::from_le_bytes(
                prefix[1..]
                    .try_into()
                    .expect("the checked five-byte prefix has four length bytes"),
            ) as usize;
            let (_, next) = tail.split_at_checked(size).ok_or(CaptureError::Malformed)?;
            let n = raw.len() - next.len();
            reference = reference
                .strip_prefix(&raw[..n])
                .ok_or(CaptureError::ChangedSection(tag))?;
            raw = next;
        }
        if !raw.is_empty() || !reference.is_empty() {
            return Err(CaptureError::Malformed);
        }
        Ok(expected)
    }
}

#[cfg(all(test, feature = "solver"))]
#[test]
fn stale_subjects_fail_before_use() {
    use crate::source::SourceFile;
    use std::sync::Arc;

    let ctx = profile::profile();
    let capture = || {
        observe("pilot.sigil", profile::LINE, &ctx)
            .expect("the unchanged first-line fixture compiles")
    };
    let replace_source = |obs: &mut Observation, text: &str| {
        obs.source = text.to_owned();
        let file = SourceFile::new("pilot.sigil", text);
        obs.compilation.sources = Arc::new(file.into());
    };
    let mut extra = capture();
    Arc::make_mut(&mut extra.compilation.sources).push(SourceFile::new("extra.sigil", ""));
    assert_eq!(
        extra.reverify(&ctx).err(),
        Some(CaptureError::SecuritySubject)
    );
    let mut detached = capture();
    detached.source = profile::ECHO.to_owned();
    assert_eq!(
        detached.reverify(&ctx).err(),
        Some(CaptureError::SecuritySubject)
    );
    assert_eq!(
        capture().reverify(&CompilerContext::default()).err(),
        Some(CaptureError::HostProfile)
    );

    // Model an internally stale source-to-code association. Even the
    // matching file map and an otherwise valid previous module cannot
    // stand in for recompilation of the source.
    let mut edited = capture();
    replace_source(&mut edited, profile::OMIT);
    assert!(edited.artifact().is_ok());
    assert_eq!(
        edited.reverify(&ctx).err(),
        Some(CaptureError::ChangedSection(4))
    );
    let mut secret = capture();
    replace_source(
        &mut secret,
        "module tool; pub fn f(x: bool @SecretCT) -> i64 {
        if x { return 1; } else { return 1; }
    }",
    );
    assert!(secret.artifact().is_ok());
    assert_eq!(
        secret.reverify(&ctx).err(),
        Some(CaptureError::SecuritySubject)
    );

    // A changed report leaves all six functional sections unchanged.
    let mut stale = capture();
    let before = stale
        .artifact()
        .expect("fresh capture has a valid artifact");
    stale.compilation.formal_security_report.checked_nodes += 1;
    assert_eq!(
        before.lowering_sections(),
        stale
            .artifact()
            .expect("changing the report leaves a serializable artifact")
            .lowering_sections()
    );
    assert_eq!(
        stale.reverify(&ctx).err(),
        Some(CaptureError::ChangedSection(10))
    );
}
