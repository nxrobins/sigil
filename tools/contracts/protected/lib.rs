//! Separately built, explicitly required, signed Public byte scans.
//! The only execution handle is weak, route-bound and non-retargetable.
#![forbid(unsafe_code)]
mod evidence;
mod floor;
mod invocation;
mod scan;
mod state;

// Use exactly the audited M5 transport, with smaller message bounds. The
// record, key domain, state roles and handler are separate from the pilot.
#[path = "../../../crates/sigil-runtime/src/ephemeral/pilot/companion/deployment/isolated/process.rs"]
mod process;
const MAX_FRAME: usize = 256 * 1024;
const MAX_REPLY: usize = 8 + 32 + 8 + 4 + 4096;
const PROFILE: &str = "signed-public-scan-v2";

use ring::signature::{ED25519, UnparsedPublicKey};
use serde::Deserialize;
use sha2::{Digest, Sha256};
use sigil_runtime::ephemeral::pilot::Failure;
pub use sigil_runtime::ephemeral::pilot::companion::required::{Refusal, Route};
use sigil_runtime::{IoGrants, ToolResult};
use std::{
    path::{Path, PathBuf},
    sync::{Arc, Mutex, Weak},
    time::Instant,
};

type Result<T> = std::result::Result<T, Failure>;
type Public<T> = std::result::Result<T, Refusal>;

fn hash(raw: &[u8]) -> [u8; 32] {
    Sha256::digest(raw).into()
}
fn hex(raw: &[u8]) -> String {
    raw.iter().map(|b| format!("{b:02x}")).collect()
}
fn digest(text: &str) -> Result<[u8; 32]> {
    if text.len() != 64
        || !text
            .bytes()
            .all(|c| c.is_ascii_hexdigit() && !c.is_ascii_uppercase())
    {
        return Err(Failure::Subject);
    }
    let mut h = [0; 32];
    for (i, b) in h.iter_mut().enumerate() {
        *b = u8::from_str_radix(&text[2 * i..2 * i + 2], 16).map_err(|_| Failure::Subject)?;
    }
    if h == [0; 32] {
        return Err(Failure::Subject);
    }
    Ok(h)
}

#[derive(Deserialize)]
#[serde(deny_unknown_fields)]
struct Config {
    profile: String,
    label: String,
    host: String,
    target: String,
    route: String,
    entry: String,
    key: String,
    domain: String,
    floor: PathBuf,
    floor_key: String,
    generation: u64,
    minimum: u64,
    limit: u16,
    low: u8,
    high: u8,
    budget: u64,
    anchor: PathBuf,
    ledger: PathBuf,
    staging: PathBuf,
    release: PathBuf,
    root: PathBuf,
    solver: PathBuf,
    solver_sha256: String,
    model_sha256: String,
    python: PathBuf,
    lean: PathBuf,
    worker: PathBuf,
    python_sha256: String,
    lean_sha256: String,
    worker_sha256: String,
    launcher_sha256: String,
    cli_sha256: String,
    observer_sha256: String,
    report: String,
    theorem: String,
    certificate: String,
    source: String,
    spec: String,
    program: String,
    review: String,
    wasm: String,
    csir: String,
    checker: String,
    invariant: String,
}

impl Config {
    fn parse(bytes: &[u8]) -> Result<Self> {
        if bytes.iter().find(|b| !b.is_ascii_whitespace()) != Some(&b'{') {
            return Err(Failure::Policy);
        }
        let cfg: Self = serde_json::from_slice(bytes).map_err(|_| Failure::Policy)?;
        if cfg.profile != PROFILE
            || cfg.label != "Public"
            || cfg.entry != "tool__tool_main"
            || cfg.host != hex(&sigil_runtime::ephemeral_host_profile().fingerprint())
            || !matches!(cfg.route.as_str(), "library" | "forge" | "serve" | "mcp")
            || !matches!(
                cfg.invariant.as_str(),
                "count" | "bytes" | "sum" | "signedSum"
            )
        {
            return Err(Failure::HostProfile);
        }
        cfg.memory()?;
        if cfg.model_sha256 != hex(&hash(include_bytes!("Admission.lean.in"))) {
            return Err(Failure::Proof);
        }
        if cfg.minimum >= cfg.generation
            || !(1..=4096).contains(&cfg.limit)
            || cfg.low > cfg.high
            || !(1..=4097).contains(&cfg.budget)
            || [
                &cfg.floor,
                &cfg.anchor,
                &cfg.ledger,
                &cfg.staging,
                &cfg.release,
                &cfg.root,
                &cfg.solver,
                &cfg.python,
                &cfg.lean,
                &cfg.worker,
            ]
            .iter()
            .any(|p| !p.is_absolute() || p.as_os_str().as_encoded_bytes().contains(&0))
        {
            return Err(Failure::Policy);
        }
        for d in [
            &cfg.key,
            &cfg.domain,
            &cfg.solver_sha256,
            &cfg.model_sha256,
            &cfg.python_sha256,
            &cfg.lean_sha256,
            &cfg.worker_sha256,
            &cfg.launcher_sha256,
            &cfg.cli_sha256,
            &cfg.observer_sha256,
            &cfg.report,
            &cfg.theorem,
            &cfg.certificate,
            &cfg.source,
            &cfg.spec,
            &cfg.program,
            &cfg.review,
            &cfg.wasm,
            &cfg.csir,
            &cfg.checker,
        ] {
            digest(d)?;
        }
        if digest(&cfg.domain)? != floor::domain(&digest(&cfg.key)?, &digest(&cfg.floor_key)?) {
            return Err(Failure::Policy);
        }
        Ok(cfg)
    }

    fn memory(&self) -> Result<process::MemoryBound> {
        match self.target.as_str() {
            "darwin-arm64-jetsam512" if cfg!(all(target_os = "macos", target_arch = "aarch64")) => {
                Ok(process::MemoryBound::External)
            }
            "linux-x86_64-address-space"
                if cfg!(all(
                    target_os = "linux",
                    target_arch = "x86_64",
                    target_env = "gnu"
                )) =>
            {
                Ok(process::MemoryBound::AddressSpace)
            }
            _ => Err(Failure::HostProfile),
        }
    }

    fn approval(&self, raw: &[u8], signature: &[u8]) -> Result<()> {
        let message = floor::approval(
            &digest(&self.domain)?,
            &digest(&self.floor_key)?,
            self.minimum,
            self.generation,
            &hash(raw),
        );
        UnparsedPublicKey::new(&ED25519, digest(&self.key)?)
            .verify(&message, signature)
            .map_err(|_| Failure::Approval)
    }
}

struct Installed {
    config: Config,
    path: PathBuf,
    signed: invocation::Signed,
    scan: scan::Scan,
    lease: state::Lease,
    worker: process::Worker,
    retired: bool,
}

impl Installed {
    fn check(&self) -> Result<()> {
        self.lease.check()?;
        let cfg = &self.config;
        let raw = read_config(&self.path)?;
        if raw != self.signed.descriptor || self.worker.digest() != digest(&cfg.worker_sha256)? {
            return Err(Failure::Retired);
        }
        state::private_dir(&cfg.staging)?;
        state::private_dir(&cfg.release)?;
        let signature = state::read(&cfg.release.join("approval.sig"), 64)?;
        if signature != self.signed.signature {
            return Err(Failure::Approval);
        }
        cfg.approval(&raw, &signature)?;
        evidence::check_live(cfg)
    }
    fn run(&mut self, input: &[u8], budget: u64) -> Result<ToolResult> {
        let start = Instant::now();
        let expected = self.scan.expected(input, budget, &self.config)?;
        let _permit = process::Permit::acquire()?;
        let operation = || {
            self.check()?;
            let result = self
                .signed
                .dispatch(&self.worker, start, Some((input, budget)))?
                .ok_or(Failure::Worker)?;
            self.check()?;
            invocation::same(&expected, &result)?;
            process::time_left(start)?;
            Ok(result)
        };
        let result = operation();
        if result.is_err() {
            // Never return worker bytes on failure. Latch even if audit I/O
            // fails. Restart must advance beyond the consumed generation.
            self.retired = true;
            self.lease.quarantine()?;
        }
        result
    }
}

fn read_config(path: &Path) -> Result<Vec<u8>> {
    state::private_dir(path.parent().ok_or(Failure::Policy)?)?;
    state::read(path, 16384)
}

/// The trusted supervisor selects the protected absolute configuration
/// and route before accepting requests. Never take either from a client.
pub struct Required {
    owner: Arc<Mutex<Installed>>,
    call: RequiredCall,
}
#[derive(Clone)]
pub struct RequiredCall {
    owner: Weak<Mutex<Installed>>,
    route: Route,
}
impl Drop for Required {
    fn drop(&mut self) {
        self.owner.lock().unwrap_or_else(|p| p.into_inner()).retired = true;
    }
}

impl Required {
    /// Offline administrative operation for a brand-new domain only.
    pub fn provision(path: &Path) -> Public<()> {
        let cfg = Config::parse(&read_config(path)?)?;
        if cfg.minimum != 0 {
            return Err(Refusal::Rejected);
        }
        state::Lease::acquire(&cfg, None)?;
        Ok(())
    }

    pub fn open(path: &Path, route: Route) -> Public<Self> {
        let raw = read_config(path)?;
        let cfg = Config::parse(&raw)?;
        match (cfg.route.as_str(), route) {
            ("library", Route::Library) | ("forge", Route::Forge) | ("mcp", Route::Mcp) => {}
            ("serve", Route::Serve(n)) if n == cfg.budget => {}
            _ => return Err(Refusal::Unsupported),
        }
        state::private_dir(&cfg.release)?;
        state::private_dir(&cfg.staging)?;
        let signature = state::read(&cfg.release.join("approval.sig"), 64)?;
        cfg.approval(&raw, &signature)?;
        let _permit = process::Permit::acquire()?;
        let mut lease = state::Lease::acquire(&cfg, Some(&signature))?;
        let (source, spec) = evidence::replay(&cfg)?;
        let scan = scan::Scan::parse(&spec)?;
        let start = Instant::now();
        let worker = process::Worker::pin(
            &cfg.worker,
            digest(&cfg.worker_sha256)?,
            &cfg.staging,
            cfg.memory()?,
        )?;
        let signed = invocation::Signed {
            descriptor: raw,
            signature,
            source,
            spec,
        };
        signed.dispatch(&worker, start, None)?;
        lease.install(&cfg, hash(&signed.descriptor))?;
        let active = Installed {
            config: cfg,
            path: path.to_owned(),
            signed,
            scan,
            lease,
            worker,
            retired: false,
        };
        active.check()?;
        process::time_left(start)?;
        let owner = Arc::new(Mutex::new(active));
        let call = RequiredCall {
            owner: Arc::downgrade(&owner),
            route,
        };
        Ok(Self { owner, call })
    }
    pub fn calls(&self) -> &RequiredCall {
        &self.call
    }
}

impl RequiredCall {
    /// Only the operator may assert the Public classification. This route
    /// provides no protection for secrets, even on an isolated host.
    pub fn execute(
        &self,
        presented: Option<&str>,
        input: &[u8],
        budget: u64,
        grants: &IoGrants,
    ) -> Public<ToolResult> {
        let IoGrants {
            net,
            fs,
            fs_write,
            kv,
            kv_write,
            time,
            random,
            z3,
            secret,
            caps,
        } = grants;
        if !(net.is_empty()
            & fs.is_empty()
            & fs_write.is_empty()
            & kv.is_empty()
            & kv_write.is_empty()
            & time.is_empty()
            & random.is_empty()
            & z3.is_empty()
            & secret.is_empty()
            & caps.is_empty())
            || grants.validate().is_err()
            || input.len() > 4096
        {
            return Err(Refusal::Rejected);
        }
        let owner = self.owner.upgrade().ok_or(Refusal::Rejected)?;
        let mut live = owner.try_lock().map_err(|_| Refusal::AssumptionsUnmet)?;
        if live.retired {
            return Err(Refusal::Rejected);
        }
        match (self.route, presented) {
            (Route::Library | Route::Mcp, Some(text))
                if text.len() <= 65536 && text == live.signed.source => {}
            (Route::Forge, None) => {}
            (Route::Serve(n), None) if budget == n => {}
            _ => return Err(Refusal::Rejected),
        }
        Ok(live.run(input, budget)?)
    }
}

#[cfg(sigil_protected_floor)]
fn main() {
    floor::service::run();
}

#[cfg(sigil_protected_worker)]
fn main() {
    std::panic::set_hook(Box::new(|_| {}));
    if invocation::worker::run().is_err() {
        std::process::exit(1);
    }
}
