//! I/O grants for ephemeral tool execution.
//!
//! Grants are capability-based permissions that control what I/O operations
//! a tool may perform during ephemeral execution (network, filesystem,
//! wall clock, secure entropy).
//!
//! Per Phase 5a-1.5 / I26: each grant category is capped at
//! `MAX_GRANTS_PER_CATEGORY` entries to bound the cost of per-call grant
//! checks (linear scan today). Tools requiring more grants must be
//! decomposed.

use std::collections::BTreeSet;
use std::path::{Path, PathBuf};

/// Hard cap on entries per grant category. Per I26 / AP22 — adversarial
/// task specs that would degrade per-call FFI latency to O(N) on a giant
/// grant list are rejected.
pub const MAX_GRANTS_PER_CATEGORY: usize = 256;

/// HTTP methods that may be granted for network access.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum HttpMethod {
    Get,
    Post,
}

/// A network grant allowing HTTP requests to hosts matching a pattern.
#[derive(Debug, Clone)]
pub struct NetGrant {
    /// Host pattern, e.g. `"*.example.com"` or `"api.example.com"`.
    pub host_pattern: String,
    /// Allowed HTTP methods.
    pub methods: Vec<HttpMethod>,
}

/// A filesystem grant allowing read access to paths under a directory.
/// Phase 5a-2: write access uses a separate grant type so granters can
/// scope read vs write independently. A tool with `FsGrant { ... }` for
/// `/data` can read but not write; an additional `FsWriteGrant { ... }`
/// for the same root is required to enable writes.
#[derive(Debug, Clone)]
pub struct FsGrant {
    /// The canonical root directory that read access is granted to. It must
    /// be absolute: `IoGrants::validate` refuses an empty or relative root,
    /// and such a root allows nothing.
    pub root: PathBuf,
}

/// A filesystem grant allowing write access to paths under a directory.
/// Separate from `FsGrant` (read) so granters can scope independently.
#[derive(Debug, Clone)]
pub struct FsWriteGrant {
    /// The canonical root directory that write access is granted to. It must
    /// be absolute, as `FsGrant::root`.
    pub root: PathBuf,
}

/// A key-value READ grant: authority to `kv_get` from `namespace`.
/// The namespace is an OPAQUE label matched by exact string compare —
/// it never touches the filesystem. `root` is the embedder-chosen
/// directory the host serves the namespace's bytes from; guest keys
/// are mapped to files by content hash, so key bytes never influence
/// path resolution either.
#[derive(Debug, Clone)]
pub struct KvGrant {
    /// Opaque namespace label the guest names in `kv_get` calls.
    pub namespace: String,
    /// Host directory backing this namespace (must exist).
    pub root: PathBuf,
}

/// A key-value WRITE grant: authority to `kv_put` / `kv_delete` in
/// `namespace`. Separate from `KvGrant` (read) so granters can scope
/// independently — mirrors the `FsGrant` / `FsWriteGrant` split.
#[derive(Debug, Clone)]
pub struct KvWriteGrant {
    /// Opaque namespace label the guest names in `kv_put`/`kv_delete`.
    pub namespace: String,
    /// Host directory backing this namespace (must exist).
    pub root: PathBuf,
}

/// Time grant — kinds of clock access a tool may perform.
///
/// Phase 5a-2 / I18: `Wall` is non-monotonic — wall-clock time can move
/// backwards under NTP correction or manual change. Stdlib must not
/// assume monotonicity. A separate `Monotonic` variant is reserved for
/// future expansion.
///
/// Slot-registry addendum (2026-05-19): `Frozen(ms)` returns the given
/// epoch-millisecond value verbatim from `time_now()`. Used by the slot
/// registry to make `Clock`-using slots deterministic across attest
/// runs. `Frozen` does NOT imply `Wall` access; the two variants are
/// independent grant axes. If both are present, `Frozen` wins (the shim
/// checks `frozen_time()` first).
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum TimeGrant {
    /// Read the wall clock (Unix epoch milliseconds).
    Wall,
    /// Return this exact ms value from `time_now()`. Deterministic.
    Frozen(i64),
}

/// Random grant — kinds of entropy a tool may consume.
///
/// `Secure` uses the host `getrandom` (cryptographic strength,
/// nondeterministic by design).
///
/// `Seeded(u64)` PINS the algorithm — Marsaglia xorshift64* with
/// multiplier `0x2545F4914F6CDD1D`. State lives on `EphemeralData`
/// (per-execution); initialized from the seed on every
/// `execute_ephemeral` entry. Once a sidecar attestation records a
/// `random_seed_u64`, this byte mapping MUST hold forever — changing
/// the algorithm or constants requires a NEW grant variant
/// (e.g. `Seeded2`), not a redefinition of `Seeded`.
///
/// Seed = 0 is REJECTED at `IoGrants::validate()` time because
/// xorshift on state 0 produces 0 forever.
///
/// Golden vector for seed = 1, first 16 output bytes (little-endian
/// per u64 produced):
///   `5d c4 01 4f 62 cf fa ba  5d 68 07 e5 91 68 da 02`
/// First u64 output = `0xBAFACF624F01C45D`
/// Second u64 output = `0x02DA6891E507685D`
/// Hardcoded as a golden vector in `tests/ffi_shims.rs`. Any change
/// requires a new `Seeded2` variant — `Seeded(u64)`'s byte mapping is
/// frozen.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum RandomGrant {
    /// Cryptographically secure random bytes (`getrandom`).
    Secure,
    /// Deterministic xorshift64*-seeded entropy. State per-execution.
    Seeded(u64),
}

/// A secret grant: a named secret whose VALUE the host holds and the
/// guest never receives. Used by the `http_post_secret` shim, which
/// substitutes `{{secret:NAME}}` placeholders in an outbound header blob
/// host-side. The guest names the secret; only the host ever sees its
/// bytes — so a secret can't be laundered out of guest memory (there are
/// no secret bytes in guest memory to launder). Empty `secret` list =
/// fail-closed: every placeholder is denied.
#[derive(Clone)]
pub struct SecretGrant {
    /// Name the guest references as `{{secret:NAME}}`.
    pub name: String,
    /// The secret bytes. Host-held; never crosses into guest memory.
    pub value: Vec<u8>,
}

// Custom Debug: never print the secret value (it lands in logs/panics).
impl std::fmt::Debug for SecretGrant {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        f.debug_struct("SecretGrant")
            .field("name", &self.name)
            .field(
                "value",
                &format_args!("<{} redacted bytes>", self.value.len()),
            )
            .finish()
    }
}

/// Z3 solver grant — authority to invoke the SMT solver via the
/// `z3_check` host shim (the self-hosting `Cap<Z3>` boundary). A single
/// unit capability: holding any `Z3Grant::Solve` permits solver calls;
/// an empty `IoGrants.z3` fails closed — the shim returns the
/// grant-denied code WITHOUT constructing a solver or parsing the query.
///
/// Unlike `RandomGrant`/`TimeGrant`, the solver verdict (sat/unsat) is
/// deterministic under a pinned rlimit, so Z3-using tools may use
/// `expected_output_strategy: capture_from_reference`.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum Z3Grant {
    /// Permit SMT-LIB2 queries through `z3::check` / the `z3_check` shim.
    Solve,
}

/// A capability TYPE the host grants to the tool's entry, by the name the entry
/// declares it under (`sigil_compiler::tool_entry_capabilities`), for every
/// parameter of that type after the entry's two inputs. The forge has no
/// capability table, so the handle the entry receives is inert; what the grant
/// means is that the host agreed to what the capability authorizes — for a
/// `Declassify`, that the tool lowers a secret to its output. Grants are
/// matched to the entry's capability types by name in both directions
/// (`IoGrants::entry_caps_mismatch`), never by count: the forge refuses an entry
/// that takes a type no grant names, or a grant for a type it does not take
/// (R822).
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct CapGrant {
    pub type_name: String,
}

/// The set of I/O grants for an ephemeral tool execution.
///
/// Phase 5a-2: gains `fs_write`, `time`, `random` categories. Time and
/// random are both grant-gated (vs ambient access in many languages) so
/// non-deterministic surface is auditable per task.
#[derive(Debug, Clone, Default)]
pub struct IoGrants {
    pub net: Vec<NetGrant>,
    pub fs: Vec<FsGrant>,
    pub fs_write: Vec<FsWriteGrant>,
    /// Key-value read grants. Empty = fail-closed: no `kv_get`.
    pub kv: Vec<KvGrant>,
    /// Key-value write grants. Empty = fail-closed: no `kv_put` /
    /// `kv_delete`.
    pub kv_write: Vec<KvWriteGrant>,
    pub time: Vec<TimeGrant>,
    pub random: Vec<RandomGrant>,
    /// Z3 solver capability. Empty (the `Default`) = fail-closed: no
    /// solver access. Any `Z3Grant::Solve` permits `z3_check` calls.
    pub z3: Vec<Z3Grant>,
    /// Named secrets the host holds. Gate `http_post_secret` placeholder
    /// substitution. Empty = fail-closed: every `{{secret:NAME}}` denied.
    pub secret: Vec<SecretGrant>,
    /// Capability types granted to the entry's parameters after its two inputs,
    /// by name; a type the entry takes twice needs one grant. Empty =
    /// fail-closed: an entry that takes any capability is refused
    /// (`ToolError::EntryCapsUngranted`). The runtime compares these names with
    /// the types the host states the entry takes
    /// (`execute_ephemeral_with_entry_caps`); a host that states none
    /// (`execute_ephemeral`) runs no entry that takes a capability. Until
    /// 2026-10-29 every such parameter received the input length as its handle,
    /// granted by nobody, and until 2026-11-10 only the number of grants was
    /// compared (HB-01).
    pub caps: Vec<CapGrant>,
}

/// Validation error from `IoGrants::validate()`. Carries the offending
/// category name and observed length so the MCP envelope can produce a
/// clean R808 diagnostic.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct GrantValidationError {
    pub category: &'static str,
    pub len: usize,
    pub max: usize,
}

impl std::fmt::Display for GrantValidationError {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        // A `<kind>_root` category is a root refusal, not a count: `len` is the index of the
        // grant whose root is empty or relative (`IoGrants::validate`).
        if let Some(kind) = self.category.strip_suffix("_root") {
            return write!(
                f,
                "grant category `{kind}` entry {} names a root that is empty or not an absolute path; a grant root must be an absolute, canonical directory",
                self.len
            );
        }
        write!(
            f,
            "grant category `{}` has {} entries; maximum is {}",
            self.category, self.len, self.max
        )
    }
}

/// Whether a grant's root can scope anything: only an absolute path can. The empty path is a
/// prefix of every path (`Path::starts_with`), and a relative one resolves against whatever
/// directory the host process runs in, so neither is ever used as a grant root (HB-03).
fn usable_root(root: &Path) -> bool {
    root.is_absolute()
}

impl std::error::Error for GrantValidationError {}

impl IoGrants {
    /// No grants — fully sandboxed.
    pub fn none() -> Self {
        Self::default()
    }

    /// Phase 5a-2 / I26: each grant category is capped. Reject grant
    /// sets that exceed the cap before any FFI shim runs (cap exists to
    /// bound per-call linear-scan cost; without it, an adversarial task
    /// spec could degrade FFI latency to O(N) on a giant grant list).
    ///
    /// Slot-registry addendum (2026-05-19): also rejects
    /// `RandomGrant::Seeded(0)` — xorshift on state 0 produces 0
    /// forever, so a zero seed is a quiet way to break determinism.
    pub fn validate(&self) -> Result<(), GrantValidationError> {
        for (category, len) in [
            ("net", self.net.len()),
            ("fs", self.fs.len()),
            ("fs_write", self.fs_write.len()),
            ("kv", self.kv.len()),
            ("kv_write", self.kv_write.len()),
            ("time", self.time.len()),
            ("random", self.random.len()),
            ("z3", self.z3.len()),
            ("secret", self.secret.len()),
            ("caps", self.caps.len()),
        ] {
            if len > MAX_GRANTS_PER_CATEGORY {
                return Err(GrantValidationError {
                    category,
                    len,
                    max: MAX_GRANTS_PER_CATEGORY,
                });
            }
        }
        // Reject Seeded(0): xorshift weakness.
        if self
            .random
            .iter()
            .any(|g| matches!(g, RandomGrant::Seeded(0)))
        {
            return Err(GrantValidationError {
                category: "random_seeded_zero",
                len: 0,
                max: 0,
            });
        }
        // Reject a grant root that is empty or relative, in every category that names a
        // directory, before any shim runs. Fails closed: such a root is never a scope. Until
        // 2026-11-10 a root kept raw when it failed to canonicalize reached the prefix test, and
        // `--fs ""` granted the whole filesystem (HB-03).
        for (category, roots) in [
            (
                "fs_root",
                self.fs.iter().map(|g| g.root.as_path()).collect::<Vec<_>>(),
            ),
            (
                "fs_write_root",
                self.fs_write.iter().map(|g| g.root.as_path()).collect(),
            ),
            (
                "kv_root",
                self.kv.iter().map(|g| g.root.as_path()).collect(),
            ),
            (
                "kv_write_root",
                self.kv_write.iter().map(|g| g.root.as_path()).collect(),
            ),
        ] {
            if let Some(index) = roots.iter().position(|root| !usable_root(root)) {
                return Err(GrantValidationError {
                    category,
                    len: index,
                    max: 0,
                });
            }
        }
        Ok(())
    }

    /// Check whether reading the given canonical path is allowed by any `FsGrant`. A grant whose
    /// root is not absolute allows nothing (fail closed; `validate` refuses it outright).
    pub fn fs_read_allowed(&self, path: &Path) -> bool {
        self.fs
            .iter()
            .any(|grant| usable_root(&grant.root) && path.starts_with(&grant.root))
    }

    /// Check whether writing to the given canonical path is allowed by any
    /// `FsWriteGrant`. Phase 5a-2. A grant whose root is not absolute allows
    /// nothing (fail closed; `validate` refuses it outright).
    pub fn fs_write_allowed(&self, path: &Path) -> bool {
        self.fs_write
            .iter()
            .any(|grant| usable_root(&grant.root) && path.starts_with(&grant.root))
    }

    /// Resolve the storage root for READING `namespace`, if granted.
    /// First matching grant wins; `None` = fail closed (the shim
    /// returns -403 without touching the filesystem). A grant whose root
    /// is not absolute is never used.
    pub fn kv_read_root(&self, namespace: &str) -> Option<&Path> {
        self.kv
            .iter()
            .find(|g| g.namespace == namespace && usable_root(&g.root))
            .map(|g| g.root.as_path())
    }

    /// Resolve the storage root for WRITING `namespace`, if granted.
    /// Covers both `kv_put` and `kv_delete`. A grant whose root is not
    /// absolute is never used.
    pub fn kv_write_root(&self, namespace: &str) -> Option<&Path> {
        self.kv_write
            .iter()
            .find(|g| g.namespace == namespace && usable_root(&g.root))
            .map(|g| g.root.as_path())
    }

    /// Check whether an HTTP request to the given host with the given method is
    /// allowed by any `NetGrant`.
    pub fn net_allowed(&self, host: &str, method: HttpMethod) -> bool {
        self.net.iter().any(|grant| {
            grant.methods.contains(&method) && pattern_matches(&grant.host_pattern, host)
        })
    }

    /// Phase 5a-2: check whether a `TimeGrant` of the requested kind is
    /// present. Today `Wall` and `Frozen(_)` exist; the kind argument is
    /// for forward compatibility with `Monotonic` etc.
    ///
    /// Note: equality on `TimeGrant::Frozen(_)` compares the inner ms
    /// value too. So `time_allowed(Frozen(1))` only returns true for an
    /// exact match. For "is *any* frozen grant present?" use
    /// `frozen_time().is_some()`.
    pub fn time_allowed(&self, kind: TimeGrant) -> bool {
        self.time.contains(&kind)
    }

    /// Phase 5a-2: check whether a `RandomGrant` of the requested kind is
    /// present.
    ///
    /// Note: same equality caveat as `time_allowed` — `Seeded(1)` and
    /// `Seeded(2)` are distinct. For "is any seeded grant present?" use
    /// `seeded_random().is_some()`.
    pub fn random_allowed(&self, kind: RandomGrant) -> bool {
        self.random.contains(&kind)
    }

    /// Slot-registry addendum: returns the frozen-clock value if any
    /// `TimeGrant::Frozen(_)` is present. Picks the first; multiple
    /// frozen grants are ill-defined and not expected.
    pub fn frozen_time(&self) -> Option<i64> {
        self.time.iter().find_map(|g| match g {
            TimeGrant::Frozen(ms) => Some(*ms),
            _ => None,
        })
    }

    /// Slot-registry addendum: returns the seed value if any
    /// `RandomGrant::Seeded(_)` is present.
    pub fn seeded_random(&self) -> Option<u64> {
        self.random.iter().find_map(|g| match g {
            RandomGrant::Seeded(s) => Some(*s),
            _ => None,
        })
    }

    /// Resolve a named secret's bytes, if granted. `None` = fail closed
    /// (the shim denies the placeholder without sending anything).
    pub fn secret_value(&self, name: &str) -> Option<&[u8]> {
        self.secret
            .iter()
            .find(|g| g.name == name)
            .map(|g| g.value.as_slice())
    }

    /// Whether any `Z3Grant` is present — i.e. authority to call the SMT
    /// solver. Empty `z3` ⇒ false ⇒ the `z3_check` shim fails closed
    /// (returns the grant-denied code before any solver work).
    pub fn z3_allowed(&self) -> bool {
        !self.z3.is_empty()
    }

    /// Compare, by TYPE NAME and in both directions, the capability types an entry takes past
    /// its two inputs (`declared`, as `sigil_compiler::tool_entry_capabilities` lists them) with
    /// the types `caps` grants: the comparison `sigil forge` makes between the entry and its
    /// `--grant-cap` flags (R822), made again by the runtime against the entry it calls. A type
    /// the entry takes twice needs one grant, and a grant never stands in for a type it does not
    /// name, whatever the counts. `None` when the two sets agree. Until 2026-11-10 the runtime
    /// compared only the number of grants with the number of capability parameters, so a grant
    /// of any type filled any capability parameter (HB-01).
    pub fn entry_caps_mismatch(&self, declared: &[String]) -> Option<EntryCapsMismatch> {
        let declared: BTreeSet<&str> = declared.iter().map(String::as_str).collect();
        let granted: BTreeSet<&str> = self
            .caps
            .iter()
            .map(|grant| grant.type_name.as_str())
            .collect();
        let ungranted: Vec<String> = declared
            .difference(&granted)
            .map(|name| (*name).to_owned())
            .collect();
        let unrequested: Vec<String> = granted
            .difference(&declared)
            .map(|name| (*name).to_owned())
            .collect();
        if ungranted.is_empty() && unrequested.is_empty() {
            None
        } else {
            Some(EntryCapsMismatch {
                ungranted,
                unrequested,
            })
        }
    }
}

/// How an entry's capability types and the host's grants disagree by name
/// ([`IoGrants::entry_caps_mismatch`]). Each list is sorted and holds a name once.
#[derive(Debug, Clone, Default, PartialEq, Eq)]
pub struct EntryCapsMismatch {
    /// Types the entry takes that no grant names.
    pub ungranted: Vec<String>,
    /// Granted types the entry does not take.
    pub unrequested: Vec<String>,
}

/// Simple wildcard pattern matching for host grants.
///
/// Supports a leading `*` as a wildcard prefix (e.g. `"*.example.com"`
/// matches `"api.example.com"`). An exact string match is also accepted.
pub fn pattern_matches(pattern: &str, value: &str) -> bool {
    if let Some(suffix) = pattern.strip_prefix("*.") {
        // Wildcard: *.example.com matches sub.example.com and example.com
        value == suffix || value.ends_with(&format!(".{suffix}"))
    } else if pattern.starts_with('*') {
        // Bare wildcard "*" matches everything
        pattern == "*"
    } else {
        pattern == value
    }
}

#[cfg(test)]
mod grant_root_tests {
    use std::path::PathBuf;

    use super::{FsGrant, FsWriteGrant, IoGrants, KvGrant, KvWriteGrant};

    /// A root that is absolute on every platform (`/data` is not absolute on Windows).
    fn absolute_root() -> PathBuf {
        std::env::temp_dir().join("sigil_grant_root_data")
    }

    fn fs_grants(root: &str) -> IoGrants {
        IoGrants {
            fs: vec![FsGrant {
                root: PathBuf::from(root),
            }],
            fs_write: vec![FsWriteGrant {
                root: PathBuf::from(root),
            }],
            ..IoGrants::none()
        }
    }

    /// HB-03 (audit 2026-11-10): a filesystem grant whose root is empty or relative grants
    /// nothing. `Path::starts_with("")` is true of every path, so until 2026-11-10 a root kept raw
    /// when it failed to canonicalize — `sigil forge --fs ""` — granted the whole filesystem.
    #[test]
    fn an_empty_or_relative_fs_root_grants_nothing() {
        let root = absolute_root();
        let elsewhere = std::env::temp_dir()
            .join("sigil_grant_root_elsewhere")
            .join("a.txt");
        for empty_or_relative in ["", "data", "."] {
            let grants = fs_grants(empty_or_relative);
            assert!(
                !grants.fs_read_allowed(&elsewhere),
                "read under {empty_or_relative:?}"
            );
            assert!(
                !grants.fs_write_allowed(&elsewhere),
                "write under {empty_or_relative:?}"
            );
        }
        let absolute = fs_grants(root.to_str().expect("the temp dir is UTF-8"));
        assert!(absolute.fs_read_allowed(&root.join("a.txt")));
        assert!(absolute.fs_write_allowed(&root.join("a.txt")));
        assert!(!absolute.fs_read_allowed(&elsewhere));
    }

    /// HB-03: a grant naming a directory by an empty or relative root is refused before any shim
    /// runs, in every category that names one — a relative root would resolve against whatever
    /// directory the host process happens to run in.
    #[test]
    fn validate_refuses_an_empty_or_relative_grant_root() {
        for root in ["", "data"] {
            let cases = [
                (
                    "fs_root",
                    IoGrants {
                        fs: vec![FsGrant {
                            root: PathBuf::from(root),
                        }],
                        ..IoGrants::none()
                    },
                ),
                (
                    "fs_write_root",
                    IoGrants {
                        fs_write: vec![FsWriteGrant {
                            root: PathBuf::from(root),
                        }],
                        ..IoGrants::none()
                    },
                ),
                (
                    "kv_root",
                    IoGrants {
                        kv: vec![KvGrant {
                            namespace: "n".to_owned(),
                            root: PathBuf::from(root),
                        }],
                        ..IoGrants::none()
                    },
                ),
                (
                    "kv_write_root",
                    IoGrants {
                        kv_write: vec![KvWriteGrant {
                            namespace: "n".to_owned(),
                            root: PathBuf::from(root),
                        }],
                        ..IoGrants::none()
                    },
                ),
            ];
            for (category, grants) in cases {
                let err = grants
                    .validate()
                    .expect_err("an empty or relative root is refused");
                assert_eq!(err.category, category, "root {root:?}");
            }
        }
        let root = absolute_root();
        assert_eq!(
            fs_grants(root.to_str().expect("the temp dir is UTF-8")).validate(),
            Ok(())
        );
    }
}

#[cfg(test)]
mod entry_caps_tests {
    use super::{CapGrant, EntryCapsMismatch, IoGrants};

    fn granting(types: &[&str]) -> IoGrants {
        IoGrants {
            caps: types
                .iter()
                .map(|name| CapGrant {
                    type_name: (*name).to_owned(),
                })
                .collect(),
            ..IoGrants::none()
        }
    }

    fn names(types: &[&str]) -> Vec<String> {
        types.iter().map(|name| (*name).to_owned()).collect()
    }

    /// HB-01: an entry's capability types and the host's grants are compared by NAME, in both
    /// directions. One grant of another type is no grant even though the counts agree — the
    /// shape the audit measured, a `Harmless` grant filling a `Declassify` parameter.
    #[test]
    fn entry_caps_are_matched_by_type_name_in_both_directions() {
        assert_eq!(
            granting(&["Harmless"]).entry_caps_mismatch(&names(&["Declassify"])),
            Some(EntryCapsMismatch {
                ungranted: names(&["Declassify"]),
                unrequested: names(&["Harmless"]),
            }),
            "equal counts, different names"
        );
        assert_eq!(
            granting(&["Declassify"]).entry_caps_mismatch(&names(&["Declassify"])),
            None
        );
        assert_eq!(
            granting(&["Declassify"]).entry_caps_mismatch(&names(&["DeclassifyCT", "Declassify"])),
            Some(EntryCapsMismatch {
                ungranted: names(&["DeclassifyCT"]),
                unrequested: Vec::new(),
            }),
            "an under-grant names what is missing"
        );
        assert_eq!(
            granting(&["Declassify"]).entry_caps_mismatch(&[]),
            Some(EntryCapsMismatch {
                ungranted: Vec::new(),
                unrequested: names(&["Declassify"]),
            }),
            "a grant for a type the entry does not take is refused too"
        );
        assert_eq!(IoGrants::none().entry_caps_mismatch(&[]), None);
    }

    /// A type taken by several parameters is one agreement: one grant covers it, and a repeated
    /// grant changes nothing — as `sigil forge`'s `--grant-cap` gate, which compares type sets.
    #[test]
    fn a_type_taken_twice_needs_one_grant() {
        let declared = names(&["DeclassifyCT", "Declassify", "DeclassifyCT"]);
        assert_eq!(
            granting(&["Declassify", "DeclassifyCT"]).entry_caps_mismatch(&declared),
            None
        );
        assert_eq!(
            granting(&["DeclassifyCT", "Declassify", "Declassify"]).entry_caps_mismatch(&declared),
            None
        );
    }
}
