//! The operator's grant ceiling: the most a `sigil_forge` request may be granted, set by whoever
//! starts the server and never by a request.
//!
//! Until this module a request's grants were its own word: the server built an `IoGrants` from
//! whatever the caller asked for, and the only gate was the MCP client's approval of the call.
//! An agent that approves its own calls then holds every grant it cares to name, a bare `*` host
//! included.
//!
//! Load-bearing constraint: a request is granted as asked or refused whole (R825). It is never
//! narrowed to fit, because a tool that runs with less than its caller asked for fails in ways
//! its envelope does not explain. And the ceiling a worker enforces is the one the server parsed
//! at start-up, passed down the worker's pipe with the request (`worker`): a worker never reads
//! the ceiling file, so a file rewritten after start-up, by a forged tool or by anyone else,
//! widens nothing until the operator restarts the server.
//!
//! The policy is chosen once, at start-up, from the environment ([`Policy::from_env`]):
//!
//! * neither variable set: [`Policy::Closed`]. The server grants nothing, and a request that
//!   carries any grant is refused. This is the default, and it fails closed.
//! * [`CEILING_ENV`] names a JSON file: [`Policy::Ceiling`]. A request is granted what it asks
//!   for when every entry is within the ceiling. Under a ceiling the operator holds the
//!   directory behind each key-value namespace and the value of each secret, so a request names
//!   those by NAME alone.
//! * [`CALLER_GRANTS_ENV`] is `1`: [`Policy::CallerGrants`], the server's behaviour before this
//!   module, kept as a stated opt-out for an operator who is the caller (a local harness).
//!
//! What a ceiling does not bound, stated so nobody assumes it: the address a granted host name
//! resolves to (a ceiling that allows `*` allows loopback and link-local targets too), the
//! scheme and port of a request, which granted host a held secret is sent to, and what a tool
//! writes to a host it may reach. A ceiling of exact host names bounds the first by the
//! operator's trust in those names' DNS.

use std::ffi::OsString;
use std::path::{Path, PathBuf};

use serde::{Deserialize, Serialize};
use sigil_compiler::diagnostics::codes;
use sigil_runtime::{
    FsGrant, FsWriteGrant, HttpMethod, IoGrants, KvGrant, KvWriteGrant, NetGrant, RandomGrant,
    SecretGrant, TimeGrant,
};

use crate::GrantArgs;

/// The variable that names the ceiling file, by an absolute path.
pub(crate) const CEILING_ENV: &str = "SIGIL_MCP_GRANT_CEILING";

/// The variable that, set to `1`, grants every request whatever it asks for.
pub(crate) const CALLER_GRANTS_ENV: &str = "SIGIL_MCP_ALLOW_CALLER_GRANTS";

/// How many of a category's allowed entries a refusal lists before it counts the rest.
const LISTED_ENTRIES: usize = 8;

/// How many characters of a caller's entry a refusal quotes. A request frame holds up to 8 MiB,
/// and a refusal that quoted all of an entry would be as long.
const QUOTED_ENTRY_CHARS: usize = 120;

/// What the server grants, decided once at start-up.
#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
pub(crate) enum Policy {
    /// No ceiling was configured: nothing is granted.
    Closed,
    /// The operator opted out: a request is granted whatever it asks for.
    CallerGrants,
    /// A request is granted what it asks for when all of it is within this ceiling.
    Ceiling(Ceiling),
}

/// Why a forge is refused before its tool runs, and the code that says so: R808 for a grant
/// descriptor that is malformed in itself, R825 for one the operator's policy does not allow.
#[derive(Debug, Clone, PartialEq, Eq)]
pub(crate) struct Refusal {
    pub(crate) code: codes::DiagnosticCode,
    pub(crate) message: String,
}

impl Refusal {
    /// A descriptor no policy could grant: the refusal the server made before it had a ceiling.
    pub(crate) fn malformed(message: String) -> Self {
        Self {
            code: codes::R808,
            message,
        }
    }

    fn by_policy(message: String) -> Self {
        Self {
            code: codes::R825,
            message,
        }
    }

    /// `entry`, asked for in `category`, is not within anything the ceiling allows there.
    fn outside(category: &str, entry: &str, allowed: &[String]) -> Self {
        Self::by_policy(format!(
            "grant `{category}` entry `{}` is outside the operator's grant ceiling, which allows {} for `{category}`; the request is refused whole and the tool did not run",
            quoted(entry),
            listed(allowed),
        ))
    }
}

impl Policy {
    /// The policy the server's environment sets, or why the server refuses to start.
    ///
    /// Failure direction: a variable that is set but cannot be honoured REFUSES to start the
    /// server: a ceiling file that is missing, malformed or names a root that does not resolve,
    /// an opt-out with any value but `1`, or both variables at once (they contradict, and
    /// picking one would leave the operator with a policy they did not ask for). With neither
    /// set the server starts CLOSED.
    pub(crate) fn from_env(binary: &Path) -> Result<Self, String> {
        Self::read(
            std::env::var_os(CEILING_ENV),
            std::env::var_os(CALLER_GRANTS_ENV),
            binary,
        )
    }

    fn read(
        ceiling: Option<OsString>,
        caller_grants: Option<OsString>,
        binary: &Path,
    ) -> Result<Self, String> {
        let caller_grants = match caller_grants {
            None => false,
            Some(value) if value == "1" => true,
            Some(value) => {
                return Err(format!(
                    "{CALLER_GRANTS_ENV} is set to `{}`, and the only value it takes is `1`; unset it for the default, which grants nothing",
                    value.to_string_lossy()
                ));
            }
        };
        match (ceiling, caller_grants) {
            (None, false) => Ok(Self::Closed),
            (None, true) => Ok(Self::CallerGrants),
            (Some(_), true) => Err(format!(
                "{CEILING_ENV} and {CALLER_GRANTS_ENV} are both set, and they contradict: one holds requests to a ceiling, the other grants whatever a request asks for; unset one"
            )),
            (Some(file), false) => {
                let file = PathBuf::from(file);
                if !file.is_absolute() {
                    return Err(format!(
                        "{CEILING_ENV} must be an absolute path, got `{}`",
                        file.display()
                    ));
                }
                Ok(Self::Ceiling(Ceiling::load(&file, binary)?))
            }
        }
    }

    /// One line for the server's stderr at start-up, so the policy in force is on record.
    pub(crate) fn describe(&self) -> String {
        match self {
            Self::Closed => format!(
                "no grant ceiling: a request that carries grants is refused ({}); set {CEILING_ENV}=<file> to allow some",
                codes::R825
            ),
            Self::CallerGrants => {
                format!("{CALLER_GRANTS_ENV}=1: every request is granted whatever it asks for")
            }
            Self::Ceiling(ceiling) => format!(
                "grant ceiling in force: {} fs, {} fs_write, {} net, {} kv, {} kv_write, {} secret, wall clock {}, secure random {}, fuel {}",
                ceiling.fs.len(),
                ceiling.fs_write.len(),
                ceiling.net.len(),
                ceiling.kv.len(),
                ceiling.kv_write.len(),
                ceiling.secret.len(),
                if ceiling.wall_clock {
                    "allowed"
                } else {
                    "refused"
                },
                if ceiling.secure_random {
                    "allowed"
                } else {
                    "refused"
                },
                ceiling.max_fuel.map_or_else(
                    || "without a maximum".to_owned(),
                    |max| format!("at most {max}")
                ),
            ),
        }
    }

    /// The I/O grants of one request, or why the forge refuses to run.
    ///
    /// Failure direction: a request whose grants the policy does not allow is REFUSED (R825),
    /// never run with less. A descriptor that is malformed in itself is refused as before
    /// (R808), under every policy that reads it.
    pub(crate) fn grants_for(&self, asked: &GrantArgs) -> Result<IoGrants, Refusal> {
        match self {
            Self::Closed => {
                let categories = asked_categories(asked);
                if categories.is_empty() {
                    return Ok(IoGrants::none());
                }
                Err(Refusal::by_policy(format!(
                    "this server was started without a grant ceiling, so it grants nothing, and the request asks for grants ({}); the request is refused whole and the tool did not run",
                    categories
                        .iter()
                        .map(|category| format!("`{category}`"))
                        .collect::<Vec<_>>()
                        .join(", ")
                )))
            }
            Self::CallerGrants => crate::build_grants(asked).map_err(Refusal::malformed),
            Self::Ceiling(ceiling) => ceiling.narrow(asked),
        }
    }

    /// The fuel budget of one request, or why the forge refuses to run.
    ///
    /// Failure direction: fuel asked for over the ceiling's maximum is REFUSED (R825), not cut
    /// to the maximum. A request that names no fuel gets the default, or the maximum where that
    /// is lower: no number was asked for, so none is overridden.
    pub(crate) fn fuel_for(&self, asked: Option<u64>) -> Result<u64, Refusal> {
        let max = match self {
            Self::Ceiling(ceiling) => ceiling.max_fuel,
            Self::Closed | Self::CallerGrants => None,
        };
        match (asked, max) {
            (Some(fuel), Some(max)) if fuel > max => Err(Refusal::by_policy(format!(
                "fuel {fuel} is over the operator's grant ceiling, which allows at most {max}; the request is refused whole and the tool did not run"
            ))),
            (Some(fuel), _) => Ok(fuel),
            (None, Some(max)) => Ok(crate::default_fuel().min(max)),
            (None, None) => Ok(crate::default_fuel()),
        }
    }
}

/// The categories in which `asked` names at least one grant, in the envelope's order.
///
/// Every field of `GrantArgs` is named here, with no `..`: a category added to a request does
/// not compile until this counts it, so a closed server cannot grant one by not knowing of it.
pub(crate) fn asked_categories(asked: &GrantArgs) -> Vec<&'static str> {
    let GrantArgs {
        fs,
        fs_write,
        net,
        time,
        random,
        kv,
        kv_write,
        secret,
    } = asked;
    [
        ("fs", fs.len()),
        ("fs_write", fs_write.len()),
        ("net", net.len()),
        ("kv", kv.len()),
        ("kv_write", kv_write.len()),
        ("time", time.len()),
        ("random", random.len()),
        ("secret", secret.len()),
    ]
    .into_iter()
    .filter(|(_, entries)| *entries > 0)
    .map(|(category, _)| category)
    .collect()
}

/// A key-value namespace and the directory the operator serves it from.
#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
struct Namespace {
    name: String,
    root: PathBuf,
}

/// A secret the operator holds: a request names it, and only the host ever sees its value.
#[derive(Clone, PartialEq, Eq, Serialize, Deserialize)]
struct HeldSecret {
    name: String,
    value: String,
}

// The value is a live credential: it is never printed, in a log or in a failed assertion.
impl std::fmt::Debug for HeldSecret {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        f.debug_struct("HeldSecret")
            .field("name", &self.name)
            .field(
                "value",
                &format_args!("<{} redacted bytes>", self.value.len()),
            )
            .finish()
    }
}

/// The most a request may be granted, as the server holds it after start-up: every root
/// canonical, every entry checked.
#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
pub(crate) struct Ceiling {
    fs: Vec<PathBuf>,
    fs_write: Vec<PathBuf>,
    net: Vec<String>,
    kv: Vec<Namespace>,
    kv_write: Vec<Namespace>,
    wall_clock: bool,
    secure_random: bool,
    secret: Vec<HeldSecret>,
    max_fuel: Option<u64>,
}

/// The ceiling file, as the operator writes it. The descriptors are `sigil-serve`'s
/// (`crates/sigil-serve/src/config.rs`), and so is the rule that a file is operator intent: a
/// key this does not have is refused, not ignored.
#[derive(Debug, Default, Deserialize)]
#[serde(deny_unknown_fields)]
struct CeilingFile {
    /// Directories a request may read under.
    #[serde(default)]
    fs: Vec<String>,
    /// Directories a request may write under.
    #[serde(default)]
    fs_write: Vec<String>,
    /// Host patterns a request may reach (GET and POST): an exact host, `*.domain`, or `*`.
    #[serde(default)]
    net: Vec<String>,
    /// Key-value namespaces a request may read, as `NAMESPACE=DIR`.
    #[serde(default)]
    kv: Vec<String>,
    /// Key-value namespaces a request may write, as `NAMESPACE=DIR`.
    #[serde(default)]
    kv_write: Vec<String>,
    /// `"wall"` allows the wall clock.
    #[serde(default)]
    time: Vec<String>,
    /// `"secure"` allows secure random bytes.
    #[serde(default)]
    random: Vec<String>,
    /// Secrets the operator holds, as `NAME=VALUE`. The file holds each value in the clear.
    #[serde(default)]
    secret: Vec<String>,
    /// The most fuel a request may ask for. Absent means no maximum.
    #[serde(default)]
    max_fuel: Option<u64>,
}

impl Ceiling {
    /// The ceiling `file` holds, or why the server refuses to start.
    ///
    /// Failure direction: REFUSES on a file that cannot be read or is not a ceiling
    /// ([`Ceiling::parse`]), and on a ceiling that could be rewritten through its own grants:
    /// the ceiling file or the server's binary inside one of its write roots. A tool granted
    /// such a root could widen the ceiling the next server start reads, or replace the build
    /// that enforces it.
    fn load(file: &Path, binary: &Path) -> Result<Self, String> {
        let text = std::fs::read_to_string(file).map_err(|error| {
            format!(
                "the grant ceiling {} cannot be read: {error}",
                file.display()
            )
        })?;
        let ceiling = Self::parse(&text)
            .map_err(|why| format!("the grant ceiling {}: {why}", file.display()))?;
        ceiling.refuse_if_writable("the ceiling file", file)?;
        ceiling.refuse_if_writable("the server's binary", binary)?;
        Ok(ceiling)
    }

    /// The ceiling `text` describes, every entry checked, or the first entry that does not
    /// stand.
    ///
    /// Failure direction: REFUSES, entry by entry, what would silently allow nothing or more
    /// than it says: a root that is relative, missing or not a directory; a host pattern that
    /// can match no host (an upper-case letter, a port, a URL, a wildcard that is not the whole
    /// pattern or a leading `*.`); a namespace or a secret named twice; a clock or entropy kind
    /// this server does not grant; a fuel maximum of zero.
    fn parse(text: &str) -> Result<Self, String> {
        let file: CeilingFile = serde_json::from_str(text)
            .map_err(|error| format!("is not a grant ceiling: {error}"))?;
        let roots = |category: &str, entries: &[String]| {
            entries
                .iter()
                .map(|root| ceiling_root(category, root))
                .collect::<Result<Vec<_>, String>>()
        };
        let namespaces = |category: &str, entries: &[String]| -> Result<Vec<Namespace>, String> {
            let mut bound: Vec<Namespace> = Vec::new();
            for entry in entries {
                let (name, root) = entry
                    .split_once('=')
                    .filter(|(name, root)| !name.is_empty() && !root.is_empty())
                    .ok_or_else(|| format!("`{category}` entry `{entry}` is not NAMESPACE=DIR"))?;
                if bound.iter().any(|namespace| namespace.name == name) {
                    return Err(format!(
                        "`{category}` binds namespace `{name}` twice; a namespace has one directory"
                    ));
                }
                bound.push(Namespace {
                    name: name.to_owned(),
                    root: ceiling_root(category, root)?,
                });
            }
            Ok(bound)
        };
        let mut secret: Vec<HeldSecret> = Vec::new();
        for (index, entry) in file.secret.iter().enumerate() {
            // The entry is never quoted: past the `=` it is a credential.
            let (name, value) = entry
                .split_once('=')
                .filter(|(name, _)| !name.is_empty())
                .ok_or_else(|| format!("`secret` entry {index} is not NAME=VALUE"))?;
            if secret.iter().any(|held| held.name == name) {
                return Err(format!("`secret` holds `{name}` twice"));
            }
            secret.push(HeldSecret {
                name: name.to_owned(),
                value: value.to_owned(),
            });
        }
        if file.max_fuel == Some(0) {
            return Err(
                "`max_fuel` is 0, and no tool runs on no fuel; leave it out for no maximum"
                    .to_owned(),
            );
        }
        Ok(Self {
            fs: roots("fs", &file.fs)?,
            fs_write: roots("fs_write", &file.fs_write)?,
            net: file
                .net
                .iter()
                .map(|pattern| ceiling_pattern(pattern))
                .collect::<Result<_, _>>()?,
            kv: namespaces("kv", &file.kv)?,
            kv_write: namespaces("kv_write", &file.kv_write)?,
            wall_clock: only_kind("time", &file.time, "wall")?,
            secure_random: only_kind("random", &file.random, "secure")?,
            secret,
            max_fuel: file.max_fuel,
        })
    }

    /// Refuse a ceiling under which a granted tool could write to `path`.
    fn refuse_if_writable(&self, what: &str, path: &Path) -> Result<(), String> {
        let canonical = std::fs::canonicalize(path)
            .map_err(|error| format!("{what} ({}) cannot be resolved: {error}", path.display()))?;
        let write_roots = self.fs_write.iter().map(|root| ("fs_write", root)).chain(
            self.kv_write
                .iter()
                .map(|namespace| ("kv_write", &namespace.root)),
        );
        for (category, root) in write_roots {
            if canonical.starts_with(root) {
                return Err(format!(
                    "{what} ({}) is inside the ceiling's own `{category}` root {}, so a tool granted that root could rewrite it; move one of them",
                    canonical.display(),
                    root.display()
                ));
            }
        }
        Ok(())
    }

    /// The grants `asked` names, when every one of them is within this ceiling.
    fn narrow(&self, asked: &GrantArgs) -> Result<IoGrants, Refusal> {
        let mut grants = IoGrants::none();

        for root in &asked.fs {
            let canonical = crate::canonical_grant_root("fs", root).map_err(Refusal::malformed)?;
            if !self.fs.iter().any(|allowed| canonical.starts_with(allowed)) {
                return Err(Refusal::outside("fs", root, &shown_paths(&self.fs)));
            }
            grants.fs.push(FsGrant { root: canonical });
        }
        for root in &asked.fs_write {
            let canonical =
                crate::canonical_grant_root("fs_write", root).map_err(Refusal::malformed)?;
            if !self
                .fs_write
                .iter()
                .any(|allowed| canonical.starts_with(allowed))
            {
                return Err(Refusal::outside(
                    "fs_write",
                    root,
                    &shown_paths(&self.fs_write),
                ));
            }
            grants.fs_write.push(FsWriteGrant { root: canonical });
        }

        for pattern in &asked.net {
            if !self
                .net
                .iter()
                .any(|allowed| host_pattern_within(pattern, allowed))
            {
                return Err(Refusal::outside("net", pattern, &self.net));
            }
            grants.net.push(NetGrant {
                host_pattern: pattern.clone(),
                methods: vec![HttpMethod::Get, HttpMethod::Post],
            });
        }

        for entry in &asked.kv {
            let (namespace, root) = bound_namespace("kv", entry, &self.kv)?;
            grants.kv.push(KvGrant { namespace, root });
        }
        for entry in &asked.kv_write {
            let (namespace, root) = bound_namespace("kv_write", entry, &self.kv_write)?;
            grants.kv_write.push(KvWriteGrant { namespace, root });
        }

        for kind in &asked.time {
            if !(self.wall_clock && kind == "wall") {
                return Err(Refusal::outside(
                    "time",
                    kind,
                    &kinds(self.wall_clock, "wall"),
                ));
            }
            grants.time.push(TimeGrant::Wall);
        }
        for kind in &asked.random {
            if !(self.secure_random && kind == "secure") {
                return Err(Refusal::outside(
                    "random",
                    kind,
                    &kinds(self.secure_random, "secure"),
                ));
            }
            grants.random.push(RandomGrant::Secure);
        }

        for entry in &asked.secret {
            let held_names = || {
                self.secret
                    .iter()
                    .map(|held| held.name.clone())
                    .collect::<Vec<_>>()
            };
            // Past an `=` the entry is a credential the caller sent: only the name is quoted.
            if let Some((name, _value)) = entry.split_once('=') {
                return Err(Refusal::by_policy(format!(
                    "grant `secret` entry `{}` carries a value, and under a grant ceiling the operator holds every secret's value: ask for the secret by NAME alone (the ceiling holds {}); the request is refused whole and the tool did not run",
                    quoted(name),
                    listed(&held_names()),
                )));
            }
            let held = self
                .secret
                .iter()
                .find(|held| held.name == *entry)
                .ok_or_else(|| Refusal::outside("secret", entry, &held_names()))?;
            grants.secret.push(SecretGrant {
                name: held.name.clone(),
                value: held.value.as_bytes().to_vec(),
            });
        }

        Ok(grants)
    }
}

/// A root of the ceiling as the operator wrote it, canonical, or why it does not stand.
fn ceiling_root(category: &str, root: &str) -> Result<PathBuf, String> {
    if !Path::new(root).is_absolute() {
        return Err(format!(
            "`{category}` root `{root}` is not an absolute path; a ceiling root does not depend on where the server was started"
        ));
    }
    let canonical = crate::canonical_grant_root(category, root)?;
    // The ceiling travels to each worker as JSON, which holds a path only as text.
    if canonical.to_str().is_none() {
        return Err(format!(
            "`{category}` root `{root}` resolves to a path that is not valid Unicode"
        ));
    }
    Ok(canonical)
}

/// A host pattern of the ceiling as the operator wrote it, or why it could match no host.
fn ceiling_pattern(pattern: &str) -> Result<String, String> {
    let refuse = |why: &str| Err(format!("`net` pattern `{pattern}` {why}"));
    if pattern.is_empty() {
        return refuse("is empty");
    }
    if pattern.chars().any(|c| c.is_ascii_uppercase()) {
        return refuse("has an upper-case letter, and a host is compared in lower case");
    }
    if pattern
        .chars()
        .any(|c| c.is_whitespace() || matches!(c, '/' | '@' | '?' | '#'))
    {
        return refuse("is not a host: it names no scheme, path or user");
    }
    let bracketed = pattern.starts_with('[') && pattern.ends_with(']');
    if pattern.contains(':') && !bracketed {
        return refuse("names a port, and a pattern names a host alone");
    }
    let wildcard_free = |text: &str| !text.contains('*');
    let well_formed = pattern == "*"
        || pattern
            .strip_prefix("*.")
            .is_some_and(|domain| !domain.is_empty() && wildcard_free(domain))
        || wildcard_free(pattern);
    if !well_formed {
        return refuse("uses `*` as something other than the whole pattern or a leading `*.`");
    }
    Ok(pattern.to_owned())
}

/// Whether a clock or entropy category of the ceiling allows its one `kind`, or the entry that
/// names another.
fn only_kind(category: &str, entries: &[String], kind: &str) -> Result<bool, String> {
    match entries.iter().find(|entry| *entry != kind) {
        Some(other) => Err(format!(
            "`{category}` entry `{other}` is not a kind this server grants; the only one is `{kind}`"
        )),
        None => Ok(!entries.is_empty()),
    }
}

/// The kinds a clock or entropy category allows, for a refusal's list.
fn kinds(allowed: bool, kind: &str) -> Vec<String> {
    if allowed {
        vec![kind.to_owned()]
    } else {
        Vec::new()
    }
}

/// The namespace `entry` asks for and the directory the operator bound it to.
///
/// A request under a ceiling names a namespace alone. `NAMESPACE=DIR`, the form a request uses
/// where the caller picks the directory, is still read, and stands only when DIR is the
/// operator's own.
fn bound_namespace(
    category: &str,
    entry: &str,
    bound: &[Namespace],
) -> Result<(String, PathBuf), Refusal> {
    let names = || {
        bound
            .iter()
            .map(|namespace| namespace.name.clone())
            .collect::<Vec<_>>()
    };
    let (name, asked_root) = if entry.contains('=') {
        let (name, root) =
            crate::parse_kv_descriptor(category, entry).map_err(Refusal::malformed)?;
        (name, Some(root))
    } else if entry.is_empty() {
        return Err(Refusal::malformed(format!(
            "grant `{category}` requires a non-empty NAMESPACE"
        )));
    } else {
        (entry.to_owned(), None)
    };
    let namespace = bound
        .iter()
        .find(|namespace| namespace.name == name)
        .ok_or_else(|| Refusal::outside(category, &name, &names()))?;
    if asked_root.is_some_and(|root| root != namespace.root) {
        return Err(Refusal::by_policy(format!(
            "grant `{category}` entry `{}` names a directory other than the one the operator bound namespace `{}` to; ask for the namespace by NAME alone; the request is refused whole and the tool did not run",
            quoted(entry),
            quoted(&name),
        )));
    }
    Ok((name, namespace.root.clone()))
}

/// Whether the host pattern a request asks for is within one the ceiling allows: every host
/// `asked` matches is a host `allowed` matches, by the runtime's own rule (`pattern_matches` in
/// `crates/sigil-runtime/src/grants.rs`: `*` matches every host, `*.d` matches `d` and every
/// host that ends in `.d`, and any other pattern matches itself alone).
///
/// Failure direction: a pattern this cannot place is NOT within, and the request is refused
/// (R825). Saying yes too rarely costs a caller a clearer request; saying yes once too often
/// hands a tool a host the operator never allowed.
fn host_pattern_within(asked: &str, allowed: &str) -> bool {
    // Only a pattern the ceiling's own parser accepts has one of the three shapes below. Any
    // other (empty, upper case, a port, a `*` that is neither the whole pattern nor a leading
    // `*.`) is outside every ceiling, on either side.
    if ceiling_pattern(asked).is_err() || ceiling_pattern(allowed).is_err() {
        return false;
    }
    // `name` is `domain` or ends at a label boundary in it: what is left of `xb.c` once `b.c`
    // is taken off is `x`, which is no label, so `xb.c` is not under `b.c`.
    let under = |name: &str, domain: &str| {
        name == domain
            || name
                .strip_suffix(domain)
                .is_some_and(|labels| labels.ends_with('.'))
    };
    match (asked.strip_prefix("*."), allowed.strip_prefix("*.")) {
        _ if allowed == "*" => true,
        _ if asked == "*" => false,
        (Some(asked_domain), Some(domain)) => under(asked_domain, domain),
        (None, Some(domain)) => under(asked, domain),
        // A wildcard reaches more than one host, and an exact host allows one.
        (Some(_), None) => false,
        (None, None) => asked == allowed,
    }
}

/// `entry` as a refusal quotes it: whole when short, else its start and a count of the rest.
fn quoted(entry: &str) -> String {
    let mut chars = entry.chars();
    let head: String = chars.by_ref().take(QUOTED_ENTRY_CHARS).collect();
    match chars.count() {
        0 => head,
        rest => format!("{head}… ({rest} more characters)"),
    }
}

/// What a category allows, as a refusal lists it: the first few entries and a count of the rest.
fn listed(allowed: &[String]) -> String {
    if allowed.is_empty() {
        return "nothing".to_owned();
    }
    let shown = allowed
        .iter()
        .take(LISTED_ENTRIES)
        .map(|entry| format!("`{entry}`"))
        .collect::<Vec<_>>()
        .join(", ");
    match allowed.len().saturating_sub(LISTED_ENTRIES) {
        0 => shown,
        rest => format!("{shown} and {rest} more"),
    }
}

fn shown_paths(roots: &[PathBuf]) -> Vec<String> {
    roots
        .iter()
        .map(|root| root.display().to_string())
        .collect()
}

#[cfg(test)]
mod tests {
    use std::sync::atomic::{AtomicU32, Ordering};

    use serde_json::json;

    use super::*;

    /// A directory of this test's own, canonical, removed when the guard drops.
    struct Scratch(PathBuf);

    impl Scratch {
        fn new(name: &str) -> Self {
            static NEXT: AtomicU32 = AtomicU32::new(0);
            let dir = std::env::temp_dir().join(format!(
                "sigil_mcp_ceiling_{}_{}_{name}",
                std::process::id(),
                NEXT.fetch_add(1, Ordering::Relaxed)
            ));
            std::fs::create_dir_all(&dir).expect("the scratch directory is created");
            Self(std::fs::canonicalize(&dir).expect("the scratch directory resolves"))
        }

        fn path(&self) -> &Path {
            &self.0
        }

        fn text(&self) -> String {
            self.0
                .to_str()
                .expect("a scratch path is Unicode")
                .to_owned()
        }

        fn subdir(&self, name: &str) -> String {
            let dir = self.0.join(name);
            std::fs::create_dir_all(&dir).expect("the subdirectory is created");
            dir.to_str().expect("a scratch path is Unicode").to_owned()
        }
    }

    impl Drop for Scratch {
        fn drop(&mut self) {
            let _ = std::fs::remove_dir_all(&self.0);
        }
    }

    fn asked(grants: serde_json::Value) -> GrantArgs {
        serde_json::from_value(grants).expect("grant descriptors")
    }

    fn ceiling(file: serde_json::Value) -> Ceiling {
        Ceiling::parse(&file.to_string()).expect("a ceiling")
    }

    fn refused(result: Result<IoGrants, Refusal>) -> Refusal {
        result.expect_err("the request is refused")
    }

    // ── The host-pattern rule ──────────────────────────────────────────────

    /// The patterns the rule is held to: every shape the runtime tells apart, and the shapes a
    /// wrong rule confuses (a suffix that is not a label boundary, a wildcard nested in one).
    const PATTERNS: &[&str] = &[
        "*",
        "*.c",
        "*.b.c",
        "*.a.b.c",
        "*.xb.c",
        "c",
        "b.c",
        "a.b.c",
        "z.a.b.c",
        "xb.c",
        "x.c",
        "evil.example",
        "*.evil.example",
        "*c",
        "*.",
        "",
    ];

    /// Hosts that tell those patterns apart.
    const HOSTS: &[&str] = &[
        "c",
        "b.c",
        "a.b.c",
        "z.a.b.c",
        "xb.c",
        "y.xb.c",
        "x.c",
        "bc",
        "evil.example",
        "www.evil.example",
        "b.c.evil.example",
        "",
    ];

    /// What the runtime answers for `pattern` and `host`: its own gate, not a copy of its rule.
    fn runtime_allows(pattern: &str, host: &str) -> bool {
        IoGrants {
            net: vec![NetGrant {
                host_pattern: pattern.to_owned(),
                methods: vec![HttpMethod::Get],
            }],
            ..IoGrants::none()
        }
        .net_allowed(host, HttpMethod::Get)
    }

    /// A host that `asked` reaches and `allowed` refuses, when `within` says `asked` is inside
    /// `allowed`: the escape a wrong rule opens at that pair.
    fn escape(
        within: &impl Fn(&str, &str) -> bool,
        asked: &str,
        allowed: &str,
    ) -> Option<&'static str> {
        if !within(asked, allowed) {
            return None;
        }
        HOSTS
            .iter()
            .copied()
            .find(|host| runtime_allows(asked, host) && !runtime_allows(allowed, host))
    }

    /// The first `(asked, allowed, host)` escape of `within` over every pair of [`PATTERNS`].
    fn first_escape(
        within: impl Fn(&str, &str) -> bool,
    ) -> Option<(&'static str, &'static str, &'static str)> {
        PATTERNS.iter().find_map(|asked| {
            PATTERNS.iter().find_map(|allowed| {
                escape(&within, asked, allowed).map(|host| (*asked, *allowed, host))
            })
        })
    }

    /// The security half of the rule: a pattern judged within the ceiling reaches no host the
    /// ceiling's own pattern refuses.
    #[test]
    fn a_pattern_within_the_ceiling_reaches_no_host_the_ceiling_refuses() {
        assert_eq!(first_escape(host_pattern_within), None);
    }

    /// SC-P4: the check above is shown to catch a rule that is wrong, three ways: one that
    /// admits everything, one that takes a string suffix for a subdomain (`xb.c` under `*.b.c`),
    /// and one that lets a wildcard through under the domain it is the wildcard OF (`*.c` under
    /// the exact host `c`).
    #[test]
    fn anti_stub_a_planted_wrong_rule_is_caught() {
        assert!(first_escape(|_, _| true).is_some());
        let by_suffix = |asked: &str, allowed: &str| {
            allowed
                .strip_prefix("*.")
                .is_some_and(|domain| asked.ends_with(domain))
        };
        assert_eq!(escape(&by_suffix, "xb.c", "*.b.c"), Some("xb.c"));
        assert!(first_escape(by_suffix).is_some());
        let wildcard_as_host =
            |asked: &str, allowed: &str| asked.strip_prefix("*.") == Some(allowed);
        assert_eq!(escape(&wildcard_as_host, "*.c", "c"), Some("b.c"));
        assert!(first_escape(wildcard_as_host).is_some());
    }

    /// The useful half of the rule: what a caller may reasonably ask for under a ceiling is
    /// granted, and the near misses are not. A rule that refuses everything is sound and
    /// useless; this is what tells it from the real one.
    #[test]
    fn the_rule_grants_what_a_ceiling_plainly_covers() {
        let within: &[(&str, &str)] = &[
            ("a.b.c", "a.b.c"),
            ("a.b.c", "*.b.c"),
            ("b.c", "*.b.c"),
            ("z.a.b.c", "*.b.c"),
            ("*.b.c", "*.b.c"),
            ("*.a.b.c", "*.b.c"),
            ("a.b.c", "*"),
            ("*.b.c", "*"),
            ("*", "*"),
        ];
        for (asked, allowed) in within {
            assert!(
                host_pattern_within(asked, allowed),
                "`{asked}` is within `{allowed}`"
            );
        }
        let outside: &[(&str, &str)] = &[
            ("*", "*.c"),
            ("*", "c"),
            ("*.c", "c"),
            ("*.c", "*.b.c"),
            ("b.c", "a.b.c"),
            ("xb.c", "*.b.c"),
            ("*.xb.c", "*.b.c"),
            ("evil.example", "*.b.c"),
            ("b.c.evil.example", "*.b.c"),
            ("a.b.c", "*.a.b.c.evil.example"),
        ];
        for (asked, allowed) in outside {
            assert!(
                !host_pattern_within(asked, allowed),
                "`{asked}` is outside `{allowed}`"
            );
        }
    }

    /// The rule's failure direction: a pattern with none of the runtime's three shapes is outside
    /// every ceiling, the widest one included, and a ceiling entry with none allows nothing.
    #[test]
    fn a_pattern_the_rule_cannot_place_is_outside_every_ceiling() {
        for unplaced in [
            "",
            "*c",
            "*.",
            "a.*.c",
            "*.*.c",
            "API.example",
            "api.example:443",
            "https://api.example",
            "api.example/path",
            "user@api.example",
            " api.example",
        ] {
            assert!(
                !host_pattern_within(unplaced, "*"),
                "`{unplaced}` has no shape, so it is outside `*`"
            );
            assert!(
                !host_pattern_within("api.example", unplaced),
                "`{unplaced}` has no shape, so nothing is within it"
            );
            assert!(
                !host_pattern_within(unplaced, unplaced),
                "`{unplaced}` has no shape, so it is not within itself"
            );
        }
    }

    // ── A request against a policy ─────────────────────────────────────────

    #[test]
    fn a_closed_server_runs_a_request_without_grants_and_refuses_one_with_any() {
        let policy = Policy::Closed;
        let none = policy
            .grants_for(&asked(json!({})))
            .expect("no grants were asked for");
        assert!(none.net.is_empty() && none.fs.is_empty() && none.secret.is_empty());

        let refusal = refused(policy.grants_for(&asked(json!({
            "net": ["api.example"], "time": ["wall"],
        }))));
        assert_eq!(refusal.code, codes::R825);
        assert!(refusal.message.contains("`net`, `time`"), "{refusal:?}");
    }

    #[test]
    fn a_root_inside_the_ceiling_is_granted_and_one_outside_is_refused() {
        let allowed = Scratch::new("allowed");
        let elsewhere = Scratch::new("elsewhere");
        let inside = allowed.subdir("project/data");
        let ceiling = ceiling(json!({ "fs": [allowed.text()], "fs_write": [inside] }));

        let grants = ceiling
            .narrow(&asked(json!({ "fs": [inside], "fs_write": [inside] })))
            .expect("both roots are inside the ceiling");
        assert_eq!(grants.fs[0].root, Path::new(&inside));
        assert_eq!(grants.fs_write[0].root, Path::new(&inside));

        let outside = refused(ceiling.narrow(&asked(json!({ "fs": [elsewhere.text()] }))));
        assert_eq!(outside.code, codes::R825);
        // Reading under the ceiling's `fs` root is not writing under it.
        let read_only = refused(ceiling.narrow(&asked(json!({ "fs_write": [allowed.text()] }))));
        assert_eq!(read_only.code, codes::R825);
        // A root that does not resolve is malformed in itself, whatever the ceiling.
        let missing = refused(ceiling.narrow(&asked(json!({
            "fs": [format!("{}/no-such-directory", allowed.text())],
        }))));
        assert_eq!(missing.code, codes::R808);
    }

    /// A sibling whose name only starts like the ceiling's root is not inside it.
    #[test]
    fn a_root_is_compared_by_path_component_not_by_text() {
        let base = Scratch::new("base");
        let data = base.subdir("data");
        let database = base.subdir("database");
        let ceiling = ceiling(json!({ "fs": [data] }));
        let refusal = refused(ceiling.narrow(&asked(json!({ "fs": [database] }))));
        assert_eq!(refusal.code, codes::R825);
    }

    #[test]
    fn a_namespace_is_asked_for_by_name_and_served_from_the_operators_directory() {
        let store = Scratch::new("store");
        let other = Scratch::new("other");
        let ceiling = ceiling(json!({ "kv": [format!("notes={}", store.text())] }));

        let by_name = ceiling
            .narrow(&asked(json!({ "kv": ["notes"] })))
            .expect("the namespace is bound");
        assert_eq!(by_name.kv[0].namespace, "notes");
        assert_eq!(by_name.kv[0].root, store.path());

        let same_dir = asked(json!({ "kv": [format!("notes={}", store.text())] }));
        assert!(ceiling.narrow(&same_dir).is_ok());

        let moved = asked(json!({ "kv": [format!("notes={}", other.text())] }));
        assert_eq!(refused(ceiling.narrow(&moved)).code, codes::R825);
        let unbound = asked(json!({ "kv": ["diary"] }));
        assert_eq!(refused(ceiling.narrow(&unbound)).code, codes::R825);
        // Reading a namespace is not writing it.
        let write = asked(json!({ "kv_write": ["notes"] }));
        assert_eq!(refused(ceiling.narrow(&write)).code, codes::R825);
    }

    #[test]
    fn a_secret_is_asked_for_by_name_and_its_value_is_the_operators() {
        let ceiling = ceiling(json!({ "secret": ["TOKEN=held-by-the-operator"] }));
        let grants = ceiling
            .narrow(&asked(json!({ "secret": ["TOKEN"] })))
            .expect("the secret is held");
        assert_eq!(grants.secret[0].name, "TOKEN");
        assert_eq!(grants.secret[0].value, b"held-by-the-operator");

        let unknown = refused(ceiling.narrow(&asked(json!({ "secret": ["OTHER"] }))));
        assert_eq!(unknown.code, codes::R825);
    }

    /// A value a caller sends is refused, and neither it nor the operator's value is repeated
    /// in the refusal or in a debug print of the ceiling.
    #[test]
    fn a_secret_value_is_never_repeated() {
        let ceiling = ceiling(json!({ "secret": ["TOKEN=held-by-the-operator"] }));
        let refusal = refused(ceiling.narrow(&asked(json!({
            "secret": ["TOKEN=sent-by-the-caller"],
        }))));
        assert_eq!(refusal.code, codes::R825);
        assert!(refusal.message.contains("`TOKEN`"), "{refusal:?}");
        assert!(!refusal.message.contains("sent-by-the-caller"));
        assert!(!refusal.message.contains("held-by-the-operator"));
        assert!(!format!("{ceiling:?}").contains("held-by-the-operator"));
    }

    #[test]
    fn a_clock_or_entropy_kind_is_granted_only_when_the_ceiling_lists_it() {
        let with = ceiling(json!({ "time": ["wall"], "random": ["secure"] }));
        let grants = with
            .narrow(&asked(json!({ "time": ["wall"], "random": ["secure"] })))
            .expect("both kinds are listed");
        assert_eq!(grants.time, [TimeGrant::Wall]);
        assert_eq!(grants.random, [RandomGrant::Secure]);
        // Under a ceiling a kind the server does not know is refused, not dropped.
        let unknown = refused(with.narrow(&asked(json!({ "time": ["monotonic"] }))));
        assert_eq!(unknown.code, codes::R825);

        let without = ceiling(json!({}));
        assert_eq!(
            refused(without.narrow(&asked(json!({ "time": ["wall"] })))).code,
            codes::R825
        );
        assert_eq!(
            refused(without.narrow(&asked(json!({ "random": ["secure"] })))).code,
            codes::R825
        );
    }

    #[test]
    fn fuel_over_the_maximum_is_refused_and_unasked_fuel_is_the_lower_default() {
        let capped = Policy::Ceiling(ceiling(json!({ "max_fuel": 500 })));
        assert_eq!(capped.fuel_for(Some(500)), Ok(500));
        assert_eq!(
            capped
                .fuel_for(Some(501))
                .expect_err("over the maximum")
                .code,
            codes::R825
        );
        assert_eq!(capped.fuel_for(None), Ok(500));

        let roomy = Policy::Ceiling(ceiling(json!({ "max_fuel": 10_000_000 })));
        assert_eq!(roomy.fuel_for(None), Ok(crate::default_fuel()));
        for uncapped in [
            Policy::Closed,
            Policy::CallerGrants,
            Policy::Ceiling(ceiling(json!({}))),
        ] {
            assert_eq!(uncapped.fuel_for(Some(u64::MAX)), Ok(u64::MAX));
            assert_eq!(uncapped.fuel_for(None), Ok(crate::default_fuel()));
        }
    }

    /// A refusal quotes a bounded part of what the caller sent and lists a bounded part of what
    /// the ceiling allows.
    #[test]
    fn a_refusal_is_bounded_whatever_the_request_and_the_ceiling_hold() {
        let long = "x".repeat(100_000);
        let many: Vec<String> = (0..300).map(|n| format!("TOKEN_{n}=v")).collect();
        let ceiling = ceiling(json!({ "secret": many }));
        let refusal = refused(ceiling.narrow(&asked(json!({ "secret": [long] }))));
        assert!(refusal.message.len() < 1_000, "{}", refusal.message.len());
        assert!(refusal.message.contains("and 292 more"), "{refusal:?}");
        assert!(refusal.message.contains("99880 more characters"));
    }

    // ── The ceiling file ───────────────────────────────────────────────────

    #[test]
    fn a_ceiling_entry_that_does_not_stand_refuses_the_file() {
        let dir = Scratch::new("entries");
        let here = dir.text();
        let refusals: Vec<(serde_json::Value, &str)> = vec![
            (json!({ "fz": [] }), "unknown field"),
            (json!({ "fs": ["relative/dir"] }), "not an absolute path"),
            (
                json!({ "fs": [format!("{here}/missing")] }),
                "does not resolve",
            ),
            (json!({ "net": ["API.example"] }), "upper-case"),
            (json!({ "net": ["https://api.example"] }), "is not a host"),
            (json!({ "net": ["api.example/v1"] }), "is not a host"),
            (json!({ "net": ["api.example:443"] }), "names a port"),
            (json!({ "net": ["*example"] }), "uses `*`"),
            (json!({ "net": ["a.*.example"] }), "uses `*`"),
            (json!({ "net": ["*."] }), "uses `*`"),
            (json!({ "net": [""] }), "is empty"),
            (json!({ "kv": ["notes"] }), "not NAMESPACE=DIR"),
            (
                json!({ "kv": [format!("notes={here}"), format!("notes={here}")] }),
                "twice",
            ),
            (json!({ "time": ["frozen:1"] }), "not a kind"),
            (json!({ "random": ["seeded:7"] }), "not a kind"),
            (json!({ "secret": ["TOKEN"] }), "not NAME=VALUE"),
            (json!({ "secret": ["T=a", "T=b"] }), "twice"),
            (json!({ "max_fuel": 0 }), "no fuel"),
        ];
        for (file, why) in refusals {
            let error = Ceiling::parse(&file.to_string()).expect_err("the entry does not stand");
            assert!(error.contains(why), "{file}: {error}");
        }
        assert_eq!(
            Ceiling::parse(
                &json!({ "net": ["[::1]", "*", "*.example", "api.example"] }).to_string()
            )
            .expect("each is a pattern some host matches")
            .net
            .len(),
            4
        );
    }

    /// A malformed secret entry is refused without repeating what follows its name.
    #[test]
    fn a_refused_secret_entry_is_not_quoted() {
        let error = Ceiling::parse(&json!({ "secret": ["=only-a-value"] }).to_string())
            .expect_err("a secret needs a name");
        assert!(!error.contains("only-a-value"), "{error}");
    }

    /// A ceiling that grants a write root over its own file, or over the server's binary, could
    /// be rewritten by a tool it grants: the server does not start under it.
    #[test]
    fn a_ceiling_a_granted_tool_could_rewrite_is_refused() {
        let dir = Scratch::new("guard");
        let apart = Scratch::new("apart");
        let file = dir.path().join("ceiling.json");
        let binary = apart.path().join("sigil-mcp");
        std::fs::write(&binary, b"the server").expect("the stand-in binary is written");

        let write = |ceiling: serde_json::Value| {
            std::fs::write(&file, ceiling.to_string()).expect("the ceiling file is written");
        };
        write(json!({ "fs": [dir.text()] }));
        assert!(
            Ceiling::load(&file, &binary).is_ok(),
            "a read root is no way to rewrite it"
        );

        write(json!({ "fs_write": [dir.text()] }));
        let error = Ceiling::load(&file, &binary).expect_err("the file is under a write root");
        assert!(error.contains("the ceiling file"), "{error}");

        write(json!({ "kv_write": [format!("notes={}", dir.text())] }));
        assert!(Ceiling::load(&file, &binary).is_err());

        write(json!({ "fs_write": [apart.text()] }));
        let error = Ceiling::load(&file, &binary).expect_err("the binary is under a write root");
        assert!(error.contains("the server's binary"), "{error}");
    }

    // ── The policy ─────────────────────────────────────────────────────────

    #[test]
    fn the_environment_chooses_the_policy_and_a_setting_it_cannot_honour_refuses_to_start() {
        let dir = Scratch::new("policy");
        let file = dir.path().join("ceiling.json");
        let binary = dir.path().join("sigil-mcp");
        std::fs::write(&file, json!({ "max_fuel": 9 }).to_string()).expect("the file is written");
        std::fs::write(&binary, b"the server").expect("the stand-in binary is written");
        let read = |ceiling: Option<&str>, caller: Option<&str>| {
            Policy::read(
                ceiling.map(OsString::from),
                caller.map(OsString::from),
                &binary,
            )
        };
        let path = file.to_str().expect("a scratch path is Unicode");

        assert_eq!(read(None, None), Ok(Policy::Closed));
        assert_eq!(read(None, Some("1")), Ok(Policy::CallerGrants));
        assert!(matches!(read(Some(path), None), Ok(Policy::Ceiling(_))));

        for (ceiling, caller, why) in [
            (Some(path), Some("1"), "contradict"),
            (None, Some("true"), "only value"),
            (None, Some("0"), "only value"),
            (None, Some(""), "only value"),
            (Some("ceiling.json"), None, "absolute path"),
            (Some(""), None, "absolute path"),
            (Some("/no/such/ceiling.json"), None, "cannot be read"),
        ] {
            let error = read(ceiling, caller).expect_err("the server refuses to start");
            assert!(error.contains(why), "{ceiling:?} {caller:?}: {error}");
        }
    }

    /// The ceiling reaches a worker as the server parsed it: the policy survives the pipe's JSON
    /// field for field, a held secret's value included.
    #[test]
    fn a_policy_reaches_a_worker_unchanged() {
        let dir = Scratch::new("pipe");
        let held = Policy::Ceiling(ceiling(json!({
            "fs": [dir.text()],
            "net": ["*.example"],
            "kv_write": [format!("notes={}", dir.text())],
            "time": ["wall"],
            "secret": ["TOKEN=held-by-the-operator"],
            "max_fuel": 77,
        })));
        for policy in [Policy::Closed, Policy::CallerGrants, held] {
            let passed: Policy =
                serde_json::from_slice(&serde_json::to_vec(&policy).expect("it serializes"))
                    .expect("it parses again");
            assert_eq!(passed, policy);
        }
    }
}
