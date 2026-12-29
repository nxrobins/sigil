//! Operator-only startup for a single signed Public research deployment.
//! Paths, trust roots and the association of each tool and route with a
//! distinct domain are authenticated externally. No request supplies them.
use super::{
    Candidate, Contract, Failure, IoGrants, MemoryBound, Policy, SignedController, SignedEndpoint,
    ToolResult, Worker,
};
use sha2::{Digest, Sha256};
use sigil_compiler::certificate::CertificateJson;
use std::{
    collections::BTreeMap,
    fs::{File, symlink_metadata},
    io::Read,
    os::unix::fs::{MetadataExt, OpenOptionsExt},
    path::{Path, PathBuf},
    time::{Duration, Instant},
};

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum Route {
    Forge,
    Mcp,
    Serve(u64),
    Library,
}

/// Public refusal classes only. Success returns an ordinary ToolResult.
/// A failed worker is opaque, so never infer a proof verdict from its exit.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum Refusal {
    Unsupported,
    Unproved,
    AssumptionsUnmet,
    Rejected,
}
use Refusal::*;
type Result<T> = std::result::Result<T, Refusal>;

impl Refusal {
    pub fn code(self) -> &'static str {
        match self {
            Unsupported => "unsupported",
            Unproved => "unproved",
            AssumptionsUnmet => "assumptions_unmet",
            Rejected => "rejected",
        }
    }
}

impl From<Failure> for Refusal {
    fn from(value: Failure) -> Self {
        match value {
            Failure::HostProfile => Unsupported,
            Failure::Proof | Failure::UnknownImage => Unproved,
            Failure::Deadline | Failure::Busy | Failure::Persistence => AssumptionsUnmet,
            Failure::Capture(_)
            | Failure::Grants
            | Failure::InputSize
            | Failure::Initialization
            | Failure::FuelExhausted { .. }
            | Failure::Engine
            | Failure::Result
            | Failure::Policy
            | Failure::Companion
            | Failure::Subject
            | Failure::Certificate
            | Failure::Generation
            | Failure::Approval
            | Failure::Retired
            | Failure::Worker => Rejected,
        }
    }
}

#[test]
fn public_refusals_hide_worker_and_payload_details() {
    use sigil_compiler::functional::CaptureError;

    for (failure, code) in [
        (Failure::HostProfile, "unsupported"),
        (Failure::UnknownImage, "unproved"),
        (Failure::Proof, "unproved"),
        (Failure::Busy, "assumptions_unmet"),
        (Failure::Deadline, "assumptions_unmet"),
        (Failure::Persistence, "assumptions_unmet"),
    ] {
        assert_eq!(Refusal::from(failure).code(), code);
    }
    for failure in [
        Failure::Capture(CaptureError::Unsupported("private diagnostic")),
        Failure::Capture(CaptureError::ChangedSection(9)),
        Failure::Grants,
        Failure::InputSize,
        Failure::Initialization,
        Failure::FuelExhausted { consumed: 0 },
        Failure::FuelExhausted { consumed: u64::MAX },
        Failure::Engine,
        Failure::Result,
        Failure::Policy,
        Failure::Companion,
        Failure::Subject,
        Failure::Certificate,
        Failure::Generation,
        Failure::Approval,
        Failure::Retired,
        Failure::Worker,
    ] {
        assert_eq!(Refusal::from(failure).code(), "rejected");
    }
}

fn private_dir(path: &Path) -> Result<()> {
    let m = symlink_metadata(path).map_err(|_| AssumptionsUnmet)?;
    if !path.is_absolute()
        || !m.is_dir()
        || m.mode() & 0o7777 != 0o700
        || m.uid() != rustix::process::geteuid().as_raw()
    {
        return Err(AssumptionsUnmet);
    }
    Ok(())
}

// The operator protects all ancestors. Refuse final symlinks, hard links,
// streams, truncation and oversize before parsing any input.
fn read(path: &Path, limit: usize, private: bool) -> Result<Vec<u8>> {
    let file = File::options()
        .read(true)
        .custom_flags(libc::O_NOFOLLOW | libc::O_NONBLOCK)
        .open(path)
        .map_err(|_| if private { AssumptionsUnmet } else { Unproved })?;
    let m = file.metadata().map_err(|_| Rejected)?;
    if !m.is_file()
        || m.nlink() != 1
        || m.len() == 0
        || m.len() > limit as u64
        || (private
            && (m.mode() & 0o7777 != 0o600 || m.uid() != rustix::process::geteuid().as_raw()))
    {
        return Err(Rejected);
    }
    let mut data = Vec::new();
    file.take(limit as u64 + 1)
        .read_to_end(&mut data)
        .map_err(|_| Rejected)?;
    if data.len() as u64 != m.len() {
        return Err(Rejected);
    }
    Ok(data)
}

fn field(s: &str) -> Result<[u8; 32]> {
    if s.len() != 64
        || !s
            .bytes()
            .all(|c| c.is_ascii_hexdigit() && !c.is_ascii_uppercase())
    {
        return Err(Rejected);
    }
    let mut out = [0; 32];
    for (i, b) in out.iter_mut().enumerate() {
        *b = u8::from_str_radix(&s[2 * i..2 * i + 2], 16).map_err(|_| Rejected)?;
    }
    if out == [0; 32] {
        return Err(Rejected);
    }
    Ok(out)
}

fn number(s: &str) -> Result<u64> {
    let n = s.parse::<u64>().map_err(|_| Rejected)?;
    if n.to_string() != s {
        return Err(Rejected);
    }
    Ok(n)
}

struct Operator {
    route: String,
    policy: Policy,
    minimum: u64,
    domain: [u8; 32],
    key: [u8; 32],
    report: [u8; 32],
    worker: [u8; 32],
    companion: [u8; 32],
    ledger: PathBuf,
    anchor: PathBuf,
    binary: PathBuf,
    staging: PathBuf,
    release: PathBuf,
    memory: MemoryBound,
}

impl Operator {
    fn read(path: &Path) -> Result<Self> {
        if !path.is_absolute() {
            return Err(AssumptionsUnmet);
        }
        private_dir(path.parent().ok_or(Rejected)?)?;
        let data = read(path, 16384, true)?;
        let mut fields: BTreeMap<String, String> =
            serde_json::from_slice(&data).map_err(|_| Rejected)?;
        // Canonical bytes enforce uniqueness even for escaped JSON keys.
        if serde_json::to_vec(&fields).map_err(|_| Rejected)? != data {
            return Err(Rejected);
        }
        let mut get = |key: &str| fields.remove(key).ok_or(Rejected);
        if get("profile")? != "signed-public-wasm-v1"
            || get("label")? != "Public"
            || get("host")? != "ephemeral"
            || cfg!(any(feature = "trace", feature = "ddc"))
        {
            return Err(Unsupported);
        }
        let memory = match get("target")?.as_str() {
            "darwin-arm64-external" if cfg!(target_os = "macos") => MemoryBound::External,
            "linux-x86_64-address-space" if cfg!(target_os = "linux") => MemoryBound::AddressSpace,
            _ => return Err(Unsupported),
        };
        let route = get("route")?;
        if !matches!(route.as_str(), "forge" | "mcp" | "serve" | "library") {
            return Err(Unsupported);
        }
        let policy = Policy {
            contract: match get("contract")?.as_str() {
                "echo" => Contract::Echo,
                "first-line" => Contract::FirstLine,
                _ => return Err(Unsupported),
            },
            generation: number(&get("generation")?)?,
            max_public_bytes: number(&get("limit")?)?.try_into().map_err(|_| Rejected)?,
            max_budget: number(&get("budget")?)?,
        };
        policy.check()?;
        let op = Self {
            route,
            policy,
            memory,
            minimum: number(&get("minimum")?)?,
            domain: field(&get("domain")?)?,
            key: field(&get("key")?)?,
            report: field(&get("report_sha256")?)?,
            worker: field(&get("worker_sha256")?)?,
            companion: field(&get("companion_sha256")?)?,
            ledger: get("ledger")?.into(),
            anchor: get("anchor")?.into(),
            binary: get("worker")?.into(),
            staging: get("staging")?.into(),
            release: get("release")?.into(),
        };
        if !fields.is_empty()
            || op.minimum >= policy.generation
            || [&op.ledger, &op.anchor, &op.binary, &op.staging, &op.release]
                .into_iter()
                .any(|path| !path.is_absolute() || path.as_os_str().as_encoded_bytes().contains(&0))
        {
            return Err(Rejected);
        }
        Ok(op)
    }
}

/// A required deployment has no raw execution branch or auto-provisioning.
/// Drop the whole owner before opening a replacement with a newer generation.
pub struct Required {
    _owner: SignedController,
    call: RequiredCall,
}

/// Only weak endpoint references cross into request handlers. They cannot
/// keep a generation alive after shutdown or follow a reload.
#[derive(Clone)]
pub struct RequiredCall {
    endpoint: SignedEndpoint,
    source: String,
    companion: Vec<u8>,
    route: Route,
}

impl Required {
    /// Offline administration for a new domain only.
    pub fn provision(config: &Path) -> Result<()> {
        let op = Operator::read(config)?;
        if op.minimum != 0 {
            return Err(Rejected);
        }
        Ok(SignedController::provision(
            &op.ledger, &op.anchor, op.domain,
        )?)
    }

    /// The process supervisor fixes the absolute config and route before any
    /// request. Only the operator can perform this startup transition.
    pub fn open(config: &Path, route: Route) -> Result<Self> {
        let start = Instant::now();
        let op = Operator::read(config)?;
        match (op.route.as_str(), route) {
            ("forge", Route::Forge) | ("mcp", Route::Mcp) | ("library", Route::Library) => {}
            ("serve", Route::Serve(fuel)) => {
                // Preserve the service's positive-fuel rule, including for echo.
                if fuel == 0
                    || fuel > op.policy.max_budget
                    || fuel
                        < op.policy
                            .sufficient(usize::from(op.policy.max_public_bytes))
                {
                    return Err(Rejected);
                }
            }
            _ => return Err(Unsupported),
        }
        private_dir(&op.staging)?;
        let worker = Worker::pin(&op.binary, op.worker, &op.staging, op.memory)?;
        let mut owner = SignedController::open(
            &op.ledger, &op.anchor, op.domain, op.minimum, worker, op.key, op.report,
        )?;
        let pending = owner.begin(op.policy)?;
        private_dir(&op.release)?;
        let load = |name: &str, limit| read(&op.release.join(name), limit, false);
        let companion = load("subject.fcp", super::SIZE)?;
        if <[u8; 32]>::from(Sha256::digest(&companion)) != op.companion {
            return Err(Rejected);
        }
        let source = String::from_utf8(load("pilot.sigil", 65536)?).map_err(|_| Rejected)?;
        let record = load("subject.bundle", 4 << 20)?;
        let signature = load("approval.sig", 64)?;
        let raw = load("subject.v9", 65536)?;
        let cert: CertificateJson = serde_json::from_slice(&raw).map_err(|_| Rejected)?;
        // Equality to a fresh encoding in the isolated worker remains
        // mandatory. No supported route has any ambient or granted effects.
        if cert.schema_version != 9
            || cert.formal.is_none()
            || !cert.capability.solver_verified
            || cert.capability.z3_rlimit_consumed.is_some()
            || cert.capability.z3_cache_hits != 0
            || cert.capability.z3_cache_misses != 0
            || cert.effects_required.iter().any(|e| e != "Alloc")
            || serde_json::to_vec(&cert).map_err(|_| Rejected)? != raw
        {
            return Err(Rejected);
        }
        let chosen = Candidate {
            name: "pilot.sigil",
            source: &source,
            companion: &companion,
        };
        if start.elapsed() >= Duration::from_secs(10) {
            return Err(AssumptionsUnmet);
        }
        let endpoint = pending.install(chosen, &record, cert, &signature)?;
        // Additional restriction for required routes only. The kernel
        // binds the full captured record, including its v9 projection.
        // An otherwise valid re-signed edit needs a fresh binding replay.
        let digest: [u8; 32] = Sha256::digest(&record).into();
        if !super::BOUND_RECORDS.contains(&digest) {
            return Err(Unproved);
        }
        if start.elapsed() >= Duration::from_secs(10) {
            return Err(AssumptionsUnmet);
        }
        Ok(Self {
            _owner: owner,
            call: RequiredCall {
                endpoint,
                source,
                companion,
                route,
            },
        })
    }

    pub fn calls(&self) -> &RequiredCall {
        &self.call
    }
}

impl RequiredCall {
    /// The single required call path. CLI and serve invoke their installed
    /// tool. The MCP and library routes must also present the final source.
    pub fn execute(
        &self,
        presented: Option<&str>,
        public_input: &[u8],
        budget: u64,
        grants: &IoGrants,
    ) -> Result<ToolResult> {
        let source = match (self.route, presented) {
            (Route::Forge, None) => self.source.as_str(),
            (Route::Serve(fuel), None) if budget == fuel => self.source.as_str(),
            (Route::Mcp | Route::Library, Some(text)) if text.len() <= 65536 => text,
            _ => return Err(Rejected),
        };
        let candidate = Candidate {
            name: "pilot.sigil",
            source,
            companion: &self.companion,
        };
        Ok(self
            .endpoint
            .execute(candidate, public_input, budget, grants)?)
    }
}
