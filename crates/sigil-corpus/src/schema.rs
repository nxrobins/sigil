//! The JSONL training record (`docs/specs/training-corpus.md` §2) plus the
//! §9 dumb physical bounds as named `const`s. Serde field order is the
//! serialization order, and every collection is an ordered `Vec`/`BTreeMap`,
//! so a record serializes byte-identically across runs (ET-C5).

use serde::{Deserialize, Serialize};

/// Bumped whenever the record shape changes; pinned into every record.
pub const SCHEMA_VERSION: &str = "1";

// ── §9 Constraints & Fallbacks: the dumb physical bounds ──────────────────────
/// The EXTRACTOR's per-compile drop bound (ET-C1): a compile that has not
/// answered within this many milliseconds drops its record(s), counted as
/// `VALIDATE_TIMEOUT` (ET-C6) — never emitted unvalidated. Its job is to bound a
/// HUNG compile, which is minutes, not to detect a slow one; the slow-compile
/// detector is `SELFHOST_TRIO_CANARY_MS`, measured in isolation.
///
/// Why thirty seconds and not the canary's bound: the three selfhost files share
/// ONE memoized compile (`selfhost-trio`, the slowest unit by an order of
/// magnitude — 2.4 s alone and 3.0 s under three concurrent full builds on a
/// developer machine, 2026-09-30, where the next-slowest unit is 315 ms), so a
/// single timeout drops EVERY selfhost idiom and the corpus stops being
/// deterministic (ET-C5: 3962 vs 4140 records on PR #765, where the same trio
/// passed the then five-second bound twice in the isolated `checks` step and failed
/// it only inside the parallel workspace `test` lane). Load contention, not a
/// scaling regression — and a drop bound that flips on contention is a
/// nondeterminism generator. Six times the failed bound leaves the hung-compile
/// case (minutes) still caught; every drop stays counted.
///
/// Note the bound is on the WAIT: the abandoned worker thread is not cancelled
/// and runs to completion in the background (`validate::compile_within_budget`).
pub const VALIDATE_BUDGET_MS: u64 = 30_000;
/// The linked Lean verifier's SCALING-CANARY bound: the selfhost trio must
/// compile within this many milliseconds when measured IN ISOLATION. A fixed
/// bound on it caught two accidental O(n²) verifier scans, so it stays tight and
/// deliberately separate from `VALIDATE_BUDGET_MS`: widening the extractor's
/// drop bound cannot disguise a verifier regression, and the canary cannot be
/// loosened by the lane it happens to run in. Asserted by
/// `validate::tests::selfhost_trio_completes_within_validation_budget` only when
/// `SCALING_CANARY_ENV` is `1` — the `Formal verifier scaling canary` step in
/// `ci.yml` sets it and runs that test alone; the parallel workspace lane, which
/// does not set it, still asserts the extractor bound.
///
/// Re-baselined from five to six seconds on 2026-10-04, on a measured runner
/// distribution rather than to absorb a regression. CI runners fall into two
/// speed classes: in ten `checks` runs of a trio of main's size, the canary
/// measured 2.3–3.3 s on the faster class and 4.2–4.8 s on the slower (4156,
/// 4179, 4404, 4725, 4783 and 4796 ms), within 4% of five seconds. SHP-2a's
/// extern checks then grew the trio's projection by 1.8% (376,314 → 382,995
/// CSIR nodes) and its whole compile by 2.6% (timed pass by pass; the verifier
/// is ~87% of it), and two slower-class runs measured 5067 and 5077 ms. A
/// doubling of the verifier's cost still fails six seconds on the slower class;
/// on the faster class it passes, as it already did at five: the blind spot of
/// any absolute bound on runners whose speeds differ by about 2×.
///
/// Re-baselined from six to seven seconds on 2026-11-01, again for input growth
/// rather than a regression. PR #853's selfhost slices (SHP-4a, SHP-9a, SHP-7a)
/// grew the trio's projection by 6.45% (461,443 → 491,214 CSIR nodes; 292 → 317
/// functions), and one slower-class run measured 6120 ms against main's
/// slower-class 4788–5807 ms. Cost per node did not move: best-of-three
/// in-process compiles on a developer machine took 6.51 µs per node on main's
/// trio (3006 ms) and 6.47 µs on the grown one (3176 ms); the lexer alone
/// (44,442 nodes, 5.2 µs) and lexer + parser (247,342 nodes, 6.0 µs) fill out a
/// curve that is close to linear. A doubling of the verifier's cost still fails
/// seven seconds on the slower class.
pub const SELFHOST_TRIO_CANARY_MS: u64 = 7_000;
/// Arms the tight `SELFHOST_TRIO_CANARY_MS` assertion when set to exactly `1`.
/// Absent = the extractor bound only (a contended lane must not fail on timing
/// it cannot control); any OTHER value panics (fail closed — a typo in the CI
/// `env:` block must not silently disarm the canary).
pub const SCALING_CANARY_ENV: &str = "SIGIL_CORPUS_SCALING_CANARY";
/// Stack reserved for the compiler worker that enforces the validation budget.
pub const VALIDATE_STACK_BYTES: usize = 32 * 1024 * 1024;
/// Max bytes of any `intent`/`reasoning` field (ET-C3).
pub const MAX_PROSE_BYTES: usize = 2_048;
/// Max bytes of a record's `output` — bigger than the biggest single `.sigil`
/// function, smaller than a whole pathological file (ET-C7).
pub const MAX_OUTPUT_BYTES: usize = 131_072;
/// Runaway backstop, ~50× the expected volume (ET-C8).
pub const MAX_RECORDS: usize = 100_000;
/// Max PRs enumerated by the pr_history extractor (ET-C9; used from PR-4).
pub const MAX_PRS: usize = 1_000;
/// External-tool budgets (ET-C9; used from PR-4).
pub const GH_TIMEOUT_MS: u64 = 30_000;
pub const GIT_TIMEOUT_MS: u64 = 10_000;
/// Max lines the backward doc-comment scan reads above a definition (ET-C10;
/// used from PR-1).
pub const MAX_DOC_SCAN_LINES: usize = 40;

/// One training example.
#[derive(Debug, Clone, Serialize, Deserialize, PartialEq, Eq)]
pub struct Record {
    /// Stable, provenance-derived id (deterministic, never insertion-order).
    pub id: String,
    pub kind: Kind,
    pub intent: String,
    pub context: Context,
    pub output: String,
    #[serde(skip_serializing_if = "Option::is_none")]
    pub reasoning: Option<String>,
    pub tags: Vec<String>,
    pub difficulty: Difficulty,
    #[serde(skip_serializing_if = "Option::is_none")]
    pub pr: Option<u64>,
    pub negative_examples: Vec<NegativeExample>,
    // ── provenance / audit ──
    pub source_path: String,
    pub git_sha: String,
    #[serde(skip_serializing_if = "Option::is_none")]
    pub span: Option<ByteSpan>,
    pub validated: Validated,
    pub extractor: String,
    pub schema_version: String,
}

#[derive(Debug, Clone, Copy, Serialize, Deserialize, PartialEq, Eq, PartialOrd, Ord)]
#[serde(rename_all = "snake_case")]
pub enum Kind {
    Implementation,
    Design,
    Rejection,
    Refactor,
    Idiom,
    Fix,
    Review,
}

impl Kind {
    /// All kinds, in a fixed order — drives the per-kind output files. TOTAL:
    /// adding a `Kind` variant without listing it here is caught by the
    /// `kind_all_is_total` test (ET-C9 drift-lock).
    pub const ALL: [Kind; 7] = [
        Kind::Implementation,
        Kind::Design,
        Kind::Rejection,
        Kind::Refactor,
        Kind::Idiom,
        Kind::Fix,
        Kind::Review,
    ];

    pub fn as_str(self) -> &'static str {
        match self {
            Kind::Implementation => "implementation",
            Kind::Design => "design",
            Kind::Rejection => "rejection",
            Kind::Refactor => "refactor",
            Kind::Idiom => "idiom",
            Kind::Fix => "fix",
            Kind::Review => "review",
        }
    }
}

#[derive(Debug, Clone, Copy, Serialize, Deserialize, PartialEq, Eq)]
#[serde(rename_all = "snake_case")]
pub enum Difficulty {
    Easy,
    Medium,
    Hard,
}

#[derive(Debug, Clone, Default, Serialize, Deserialize, PartialEq, Eq)]
pub struct Context {
    pub imports: Vec<String>,
    pub types_in_scope: Vec<String>,
    pub constraints: Vec<String>,
}

#[derive(Debug, Clone, Serialize, Deserialize, PartialEq, Eq)]
pub struct NegativeExample {
    pub code: String,
    pub error: String,
    pub explanation: String,
}

#[derive(Debug, Clone, Copy, Serialize, Deserialize, PartialEq, Eq)]
pub struct ByteSpan {
    pub start: usize,
    pub end: usize,
}

#[derive(Debug, Clone, Serialize, Deserialize, PartialEq, Eq)]
pub struct Validated {
    pub ok: bool,
    pub how: ValidationKind,
}

/// How a record was (or was not) validated. `ParsedTypechecked` and
/// `ReproducedCode` records carry a compiler verdict and MUST have `ok == true`
/// to be emitted (ET-C1); `Unvalidated` records (reference docs) are emitted
/// with `ok == false` and counted in a separate manifest bucket.
#[derive(Debug, Clone, Serialize, Deserialize, PartialEq, Eq)]
#[serde(tag = "how", rename_all = "snake_case")]
pub enum ValidationKind {
    ParsedTypechecked,
    ReproducedCode { code: String },
    Unvalidated { reason: String },
}
