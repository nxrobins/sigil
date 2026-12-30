#!/usr/bin/env python3
"""Run the CI lanes locally, from the workflow files themselves, before pushing.

WHY THIS EXISTS. Between 2026-09-28 and 2026-10-15 this repository's hosted Actions ran
148 red workflow runs. Thirty-four of them were test or lint failures, and twenty-six of
those were tripped by checks that run on a laptop in under two minutes: ruff, the DCO
trailer, the token sweep, the export and style censuses, the corpus pins. Every one of
them cost a full re-run of the lanes once the fix was pushed -- about 87 hosted minutes
per pull-request push, measured on 2026-10-14 -- and every one of them was visible
locally first. The hosted lanes are the arbiter; this runner is the rehearsal, so a push
carries a tree the lanes have already passed.

HOW IT STAYS HONEST. A hand-maintained "run these commands first" script drifts from CI
the week after it is written. This runner does not carry its own copy of the commands:
it parses `.github/workflows/*.yml` and executes each job's `run:` steps with the same
`bash --noprofile --norc -eo pipefail` the hosted runner uses, in the step's declared
working directory, with the step's declared `env:`. What it adds is only what cannot be
copied verbatim, and all of it is declared data that `--self-test` checks against the
real workflow files on every run:

  * GitHub-only steps (`uses:` actions, installs, caches, the disk eviction) are
    SKIPPED and listed as such in the scoreboard; a step containing a `${{ ... }}`
    expression the runner does not evaluate is skipped loudly, never run half-resolved.
  * A few steps are REPLACED by an equivalent this machine can run: the workspace test
    pass becomes one `cargo test` per workspace member (the single workspace invocation
    saturates a laptop), and on Windows `cargo fmt --all` becomes one check per package
    (the one-shot form dies on the command-line length limit, os error 206).
  * Known platform-only reds (`tools/ci_locally_known_reds.tsv`) are reported as
    KNOWN-RED with their reason instead of FAIL, and the list only shrinks: a listed
    step or test that passes is a RATCHET failure until its row is removed.
  * Every override and every known-red row must name a step that exists in the
    workflow files, so a renamed step cannot leave a stale override silently inert.

TIERS. `--tier quick` is the sub-two-minute set (hygiene, the workflow validator, the
grep lints of `checks`, the supply-chain audit). `--tier lint` adds clippy, the lint
crates and the canaries. `--tier lane` adds the full `test`, `solver` and `interp-ddc`
lanes and the Python suites: the rehearsal to run before marking a pull request ready.
Tiers nest: lane runs everything lint runs, lint everything quick runs.

    python tools/ci_locally.py --tier quick
    python tools/ci_locally.py --tier lane --build-jobs 4 --test-threads 2 --env-file ~/sigil-env.sh
    python tools/ci_locally.py --list              # the plan, without running anything
    python tools/ci_locally.py --self-test         # prove the engine reports what it claims

Exit code 0 only when no step is FAIL, RATCHET or TOOL-MISSING. SKIP and KNOWN-RED
are counted and printed, never silent.

Self-test (SC-P4 for tooling): plants a scratch workflow whose steps pass, fail, carry
an action, carry an unresolved expression, need a tool that does not exist, fail on a
listed known-red test and pass on a listed one, and requires the scoreboard to say
exactly that; then refuses an override naming a step that no workflow defines; then
checks the real override table and the real known-red list against the real workflows.
"""

from __future__ import annotations

import argparse
import json
import os
import re
import shutil
import subprocess
import sys
import tempfile
import time
from collections.abc import Callable
from dataclasses import dataclass, field
from pathlib import Path
from typing import ClassVar

try:
    import yaml
except ImportError:  # pragma: no cover - environment problem, not a lane failure
    print("ci_locally: PyYAML is required (pip install pyyaml)", file=sys.stderr)
    raise SystemExit(2) from None

ROOT = Path(__file__).resolve().parent.parent
KNOWN_REDS = Path(__file__).resolve().parent / "ci_locally_known_reds.tsv"
TIERS = ("quick", "lint", "lane")
STATUSES = ("PASS", "FAIL", "SKIP", "KNOWN-RED", "RATCHET", "TOOL-MISSING")

# Step names that are GitHub-side plumbing wherever they appear: checkouts, toolchain
# installs, caches, the runner-disk eviction and its joins, and matrix-only setup.
CI_ONLY_NAME_PATTERNS = (
    r"^Checkout$",
    r"^Install ",
    r"^Set up ",
    r"^Cache ",
    r"^Rust cache",
    r"^Start evicting",
    r"^Wait for the eviction",
    r"^Join the eviction",
    r"^Disk after",
    r"^Point the GNU-Windows target",
    r"^Ensure elan is present",
    r"^Fetch prebuilt Mathlib",
    r"^Hand the exported proof tree",
    r"^Fetch the exported proof tree",
    r"^Start from an empty export directory",
)

# GitHub expressions the runner evaluates, in the only shapes the workflows use. A
# pull request's base is the merge-base with origin/main; its head is HEAD. Any other
# `${{ ... }}` left in a step skips the step with the expression named.
EXPRESSIONS = {
    "${{ github.event.pull_request.base.sha }}..${{ github.event.pull_request.head.sha }}": "$(git merge-base HEAD origin/main)..HEAD",
    "${{ github.event.pull_request.base.sha || github.event.before }}": "$(git merge-base HEAD origin/main)",
    "${{ github.workspace }}": "$GITHUB_WORKSPACE",
    "${{ runner.temp }}": "$RUNNER_TEMP",
}


def normalize(name: str) -> str:
    """Step names carry em dashes; the override table spells them `-` so it stays ASCII."""
    return re.sub(r"[^\x20-\x7e]+", "-", name).strip()


@dataclass
class Override:
    """What the runner does with one named step, beyond running it verbatim."""

    tier: str | None = None
    skip: str | None = None
    replace: Callable[[Path, str], list[str]] | None = None
    platforms: tuple[str, ...] = ()  # empty = every platform
    requires: tuple[str, ...] = ()  # tools that must resolve before the step runs


@dataclass
class Step:
    workflow: str
    job: str
    name: str
    index: int
    run: str | None
    uses: str | None
    cwd: str | None
    env: dict[str, str]
    tier: str


@dataclass
class Result:
    step: Step
    status: str
    seconds: float = 0.0
    reason: str = ""
    log: Path | None = None
    commands: list[str] = field(default_factory=list)


# --------------------------------------------------------------------------- platform

def platform() -> str:
    if sys.platform.startswith("win"):
        return "windows"
    if sys.platform == "darwin":
        return "macos"
    return "linux"


def find_bash() -> str:
    """Git Bash on Windows, never the WSL launcher that shadows it in System32."""
    if platform() != "windows":
        return shutil.which("bash") or "bash"
    git = shutil.which("git")
    candidates = []
    if git:
        git_root = Path(git).resolve().parent.parent
        candidates += [git_root / "bin" / "bash.exe", git_root / "usr" / "bin" / "bash.exe"]
    candidates += [Path(r"C:\Program Files\Git\bin\bash.exe")]
    for candidate in candidates:
        if candidate.is_file():
            return str(candidate)
    found = shutil.which("bash")
    if found and "system32" not in found.lower():
        return found
    raise SystemExit("ci_locally: Git Bash not found; the workflow steps are bash scripts")


class Shell:
    """Every command the runner itself needs (cargo metadata, tool probes) goes through the
    same bash with the same env files as the steps, so the toolchain the steps see is the
    toolchain the plan was computed from. (Importing a bash environment into this process
    would hand Windows a POSIX PATH it cannot use.)"""

    bash: ClassVar[str] = ""
    env_files: ClassVar[list[Path]] = []

    @classmethod
    def configure(cls, env_files: list[Path], bash: str | None = None) -> None:
        cls.env_files = env_files
        cls.bash = bash or find_bash()

    @classmethod
    def prelude(cls) -> str:
        """Source the env files silently: whatever they print must not reach a step's log or
        the runner's own command output (cargo metadata is parsed as JSON)."""
        if not cls.env_files:
            return ""
        return "{ " + "".join(f". {shell_quote(f)}; " for f in cls.env_files) + "} >/dev/null 2>&1\n"

    @classmethod
    def run(cls, command: str, cwd: Path | None = None) -> subprocess.CompletedProcess:
        if not cls.bash:
            cls.configure([])
        return subprocess.run(
            [cls.bash, "--noprofile", "--norc", "-c", cls.prelude() + command],
            cwd=cwd, capture_output=True, text=True, encoding="utf-8", errors="replace",
        )

    @classmethod
    def output(cls, command: str, cwd: Path | None = None) -> str:
        done = cls.run(command, cwd)
        if done.returncode != 0:
            raise SystemExit(f"ci_locally: `{command}` failed:\n{done.stderr}")
        return done.stdout


def cargo_metadata(root: Path) -> dict:
    return json.loads(Shell.output("cargo metadata --format-version 1 --no-deps", cwd=root))


def workspace_members(root: Path) -> list[str]:
    return sorted(pkg["name"] for pkg in cargo_metadata(root)["packages"])


def package_by_directory(root: Path) -> dict[str, str]:
    """Crate directory name -> package name (`crates/sigil-cli` is the package `sigil`)."""
    return {Path(pkg["manifest_path"]).parent.name: pkg["name"] for pkg in cargo_metadata(root)["packages"]}


def debug_bin_dir(root: Path) -> Path:
    """Where `cargo build` puts a debug binary here: honours CARGO_TARGET_DIR and CARGO_BUILD_TARGET
    as the env files set them."""
    target_dir = Path(cargo_metadata(root)["target_directory"])
    triple = Shell.output('printf %s "${CARGO_BUILD_TARGET:-}"').strip()
    return target_dir / triple / "debug" if triple else target_dir / "debug"


def exe(name: str) -> str:
    return f"{name}.exe" if platform() == "windows" else name


def shell_quote(path: Path | str) -> str:
    return "'" + str(path).replace("\\", "/").replace("'", "'\"'\"'") + "'"


# --------------------------------------------------------------------------- replacements

def per_member_tests(root: Path, _run: str) -> list[str]:
    """The workspace test pass, one member at a time, plus the json-gated compiler tests the
    workspace pass reaches through sigil-cli's forced feature (a per-crate run does not)."""
    commands = [f"cargo test -p {m} --no-default-features --no-fail-fast" for m in workspace_members(root)]
    gated = sorted(
        p.stem for p in (root / "crates" / "sigil-compiler" / "tests").glob("*.rs")
        if 'feature = "json"' in p.read_text(encoding="utf-8", errors="replace")
    )
    if gated:
        tests = " ".join(f"--test {t}" for t in gated)
        commands.append(f"cargo test -p sigil-compiler --no-default-features --features json {tests}")
    return commands


def per_crate_named_suites(root: Path, run: str) -> list[str]:
    """`cargo test --workspace --no-run --test a --test b ...` becomes one `--no-run` per crate
    that owns the suite; a name no crate owns fails closed, as cargo would."""
    names = re.findall(r"--test\s+(\S+)", run)
    packages = package_by_directory(root)
    by_crate: dict[str, list[str]] = {}
    missing = []
    for name in names:
        owners = [packages.get(p.parent.parent.name) for p in (root / "crates").glob(f"*/tests/{name}.rs")]
        owners = [o for o in owners if o]
        if not owners:
            missing.append(name)
            continue
        by_crate.setdefault(owners[0], []).append(name)
    commands = [
        f"cargo test -p {crate} --no-default-features --no-run " + " ".join(f"--test {t}" for t in tests)
        for crate, tests in sorted(by_crate.items())
    ]
    for name in missing:
        commands.append(f"echo 'named suite {name} exists in no crate'; false")
    return commands


def per_package_fmt(root: Path, _run: str) -> list[str]:
    return [f"cargo fmt -p {m} --check" for m in workspace_members(root)]


def bench_binaries(root: Path, _run: str) -> list[str]:
    """The Python suites look for `<repo>/target/{release,debug}/sigil-mcp`; a debug build is
    accepted and much cheaper than the release build CI makes, and a target directory elsewhere
    (CARGO_TARGET_DIR, a build target triple) needs the two binaries copied where they look."""
    commands = ["cargo build -p sigil -p sigil-mcp"]
    built = debug_bin_dir(root)
    expected = root / "target" / "debug"
    if built.resolve() != expected.resolve():
        commands.append(f"mkdir -p {shell_quote(expected)}")
        for name in ("sigil", "sigil-mcp"):
            commands.append(f"cp -f {shell_quote(built / exe(name))} {shell_quote(expected / exe(name))}")
    return commands


# The override table, keyed by (workflow file, normalized step name); `*` as the file means
# any workflow that defines the step. Every key whose workflow file exists here must name a
# step that file defines, which `--self-test` checks against the real files. A key whose
# workflow file is absent (the public export ships only some workflows) is dormant, and
# `--self-test` says which.
ANY = "*"
OVERRIDES: dict[tuple[str, str], Override] = {
    # hygiene: the tools install writes into the environment; everything else runs verbatim.
    ("ci.yml", "Install hygiene tools"): Override(skip="installs packages into the environment; run `pip install -e bench[dev]` once by hand"),
    ("ci.yml", "Every commit carries a DCO sign-off"): Override(tier="quick"),
    # supply-chain
    ("ci.yml", "Install cargo-audit"): Override(skip="installs a tool; `cargo install --locked cargo-audit` once by hand"),
    ("ci.yml", "Audit dependencies for security advisories"): Override(tier="quick", requires=("cargo-audit",)),
    # checks: the grep lints are seconds, the rest is minutes.
    ("ci.yml", "Check formatting"): Override(tier="quick", replace=per_package_fmt, platforms=("windows",)),
    ("ci.yml", "Lint - Cap<Z3> TCB isolation (NC5/CM5)"): Override(tier="quick"),
    ("ci.yml", "Lint - v2 is the sole refinement-Z3 caller"): Override(tier="quick"),
    ("ci.yml", "Lint - merged diagnostics are append-only, never re-sorted (order class)"): Override(tier="quick"),
    ("ci.yml", "Lint - refinement attachment confinement"): Override(tier="quick"),
    ("ci.yml", "Lint - Wall 4 Step 7 diagnostic shape contracts (NF-S7-1/3/4/5)"): Override(tier="quick"),
    ("ci.yml", "Lint - Wall 4 Step 7 NF-S7-AG-16 no regex in FnDef lint crate"): Override(tier="quick"),
    ("ci.yml", "Lint - no `static mut` in compiler/runtime (I20)"): Override(tier="quick"),
    ("ci.yml", "Lint - deterministic maps in compiler output paths (I29)"): Override(tier="quick"),
    # test: the workspace pass and its named-suite twin, per crate.
    ("ci.yml", "Build test binaries (no-default-features)"): Override(skip="subsumed by the per-member test replacement below"),
    ("ci.yml", "Named required suites exist (fail-closed)"): Override(replace=per_crate_named_suites),
    ("ci.yml", "Test (workspace, --no-default-features)"): Override(replace=per_member_tests),
    ("ci.yml", "Diagnostics scoreboard - self-test + no-regression (a1..a10)"): Override(tier="quick"),
    # bench-tests and the training suites: the binaries, debug and copied where the suites look;
    # the package installs are one-time by hand.
    (ANY, "Build bench integration binaries"): Override(replace=bench_binaries),
    ("ci.yml", "Install bench package"): Override(skip="installs packages into the environment; `pip install -e bench[dev]` once by hand"),
    ("corpus-guards.yml", "Install the bench harness and the training package"): Override(skip="installs packages into the environment; see the bench install"),
    ("ci.yml", "Check PERFORMANCE.md fuel-overhead numbers against the evidence"): Override(tier="quick"),
    ("corpus-guards.yml", "Install"): Override(skip="installs packages into the environment"),
    ("corpus-guards.yml", "Lint shell"): Override(tier="quick", requires=("shellcheck",)),
    # solver: the pinned Z3 install is the runner's; locally the Z3 env comes from --env-file.
    ("ci.yml", "Install pinned Z3 (official release binary, SHA256-verified)"): Override(skip="installs Z3 on the runner; provide Z3_SYS_Z3_HEADER and the library path through --env-file"),
    # interp-ddc
    ("ci.yml", "Show the interpreter under test"): Override(tier="quick"),
    # portability: the gate reads the hosted run history to decide a schedule; the matrix
    # itself is a platform lane the runner skips as a job.
    ("portability.yml", "Decide whether the matrix runs"): Override(skip="decides a hosted schedule from the run history; nothing to rehearse"),
}


def override_for(overrides: dict[tuple[str, str], Override], workflow: str, name: str) -> Override | None:
    return overrides.get((workflow, name)) or overrides.get((ANY, name))

# Job-level tiers; a job absent here is `lane` (the conservative default) and said so in --list.
JOB_TIERS: dict[str, str] = {
    "hygiene": "quick",
    "workflows-parse": "quick",
    "supply-chain": "quick",
    "corpus": "quick",
    "training-shell-lint": "quick",
    "checks": "lint",
    "research-crate": "lint",
    "export-dry-run": "lane",
    "test": "lane",
    "solver": "lane",
    "interp-ddc": "lane",
    "bench-tests": "lane",
    "training-tests": "lane",
}


# --------------------------------------------------------------------------- loading

def load_workflows(root: Path) -> dict[str, dict]:
    files = sorted((root / ".github" / "workflows").glob("*.yml"))
    return {f.name: yaml.safe_load(f.read_text(encoding="utf-8")) for f in files}


def job_is_skipped(job: dict) -> str | None:
    runs_on = job.get("runs-on")
    labels = runs_on if isinstance(runs_on, list) else [str(runs_on)]
    if any("self-hosted" in str(label) for label in labels):
        return "runs on the self-hosted Lean host"
    if "strategy" in job and "matrix" in (job.get("strategy") or {}):
        return "a platform matrix lane; this machine is one platform already"
    runs = [s.get("run", "") for s in job.get("steps", []) if isinstance(s.get("run"), str)]
    if any(re.search(r"^\s*lake (build|exe)", r, re.M) for r in runs):
        return "builds the Lean development (needs lake and the Mathlib cache); pass --include-lean"
    return None


def collect_steps(workflows: dict[str, dict], overrides: dict[tuple[str, str], Override], job_tiers: dict[str, str],
                  include_lean: bool = False) -> tuple[list[Step], list[Result]]:
    steps: list[Step] = []
    skipped_jobs: list[Result] = []
    for wf_name, doc in workflows.items():
        for job_id, job in (doc.get("jobs") or {}).items():
            reason = job_is_skipped(job)
            if reason and not (include_lean and "lake" in reason):
                marker = Step(wf_name, job_id, "<job>", -1, None, None, None, {}, job_tiers.get(job_id, "lane"))
                skipped_jobs.append(Result(marker, "SKIP", reason=reason))
                continue
            job_env = {k: str(v) for k, v in (job.get("env") or {}).items()}
            for index, raw in enumerate(job.get("steps") or []):
                name = normalize(str(raw.get("name") or f"step {index}"))
                env = dict(job_env)
                env.update({k: str(v) for k, v in (raw.get("env") or {}).items()})
                # Rehearse the distribution selected by the workflow inventory.
                # A missing test file must still fail a full checkout.
                if env.get("SIGIL_REPOSITORY_PRIVATE") == "${{ github.event.repository.private }}":
                    env["SIGIL_REPOSITORY_PRIVATE"] = "true" if "export-dry-run.yml" in workflows else "false"
                override = override_for(overrides, wf_name, name)
                tier = (override.tier if override and override.tier else None) or job_tiers.get(job_id, "lane")
                steps.append(Step(
                    workflow=wf_name, job=job_id, name=name, index=index,
                    run=raw.get("run") if isinstance(raw.get("run"), str) else None,
                    uses=raw.get("uses"), cwd=raw.get("working-directory"), env=env, tier=tier,
                ))
    return steps, skipped_jobs


KnownRed = tuple[str, str, str, str, str]  # platform, kind, workflow (or `-`), name, reason


def load_known_reds(path: Path) -> list[KnownRed]:
    rows: list[KnownRed] = []
    if not path.is_file():
        return rows
    for line in path.read_text(encoding="utf-8").splitlines():
        if not line.strip() or line.startswith("#"):
            continue
        parts = line.split("\t")
        if len(parts) != 5 or parts[1] not in ("step", "test"):
            raise SystemExit(f"ci_locally: malformed known-red row (platform, step|test, workflow, name, reason): {line!r}")
        rows.append((parts[0], parts[1], parts[2], normalize(parts[3]), parts[4]))
    return rows


def check_plan(steps: list[Step], workflows: dict[str, dict], overrides: dict[tuple[str, str], Override],
               known: list[KnownRed]) -> tuple[list[str], list[str]]:
    """Every override key and every known-red step row whose workflow file is present must name a
    step that file defines. Returns (problems, dormant keys whose workflow file is absent)."""
    defined = {(s.workflow, s.name) for s in steps}
    names = {s.name for s in steps}
    problems: list[str] = []
    dormant: list[str] = []

    def check(workflow: str, name: str, what: str) -> None:
        if workflow == ANY:
            if name not in names:
                problems.append(f"{what} names a step no workflow defines: {name!r}")
        elif workflow not in workflows:
            dormant.append(f"{what} for an absent workflow file: {workflow}:{name!r}")
        elif (workflow, name) not in defined:
            problems.append(f"{what} names a step {workflow} does not define: {name!r}")

    for workflow, name in overrides:
        check(workflow, name, "override")
    for _platform, kind, workflow, name, _reason in known:
        if kind == "step":
            check(workflow, name, "known-red step row")
    return problems, dormant


# --------------------------------------------------------------------------- running

def unresolved_expression(text: str) -> str | None:
    match = re.search(r"\$\{\{.*?\}\}", text)
    return match.group(0) if match else None


def resolve_expressions(text: str) -> str:
    for expr, replacement in EXPRESSIONS.items():
        text = text.replace(expr, replacement)
    return text


def platform_substitutions(text: str, root: Path) -> str:
    if "./target/debug/sigil" in text:
        text = text.replace("./target/debug/sigil", shell_quote(debug_bin_dir(root) / exe("sigil")))
    if platform() == "windows" and shutil.which("python3") is None:
        text = re.sub(r"\bpython3\b(?![.\w-])", "python", text)
    return text


def tool_present(tool: str) -> bool:
    probe = "cargo audit --version" if tool == "cargo-audit" else f"command -v {tool}"
    return Shell.run(probe).returncode == 0


def commands_for(step: Step, root: Path, override: Override | None) -> list[str] | str:
    """The shell text to run (one entry: the step verbatim; several: a replacement, each run
    to completion and the failures summed), or a skip reason."""
    if step.uses:
        return f"a GitHub action ({step.uses.split('@')[0]})"
    if override and override.skip:
        return override.skip
    for pattern in CI_ONLY_NAME_PATTERNS:
        if re.search(pattern, step.name):
            return "GitHub-side plumbing"
    if override and override.replace and (not override.platforms or platform() in override.platforms):
        return override.replace(root, step.run or "")
    text = resolve_expressions(step.run or "")
    expression = unresolved_expression(text)
    if expression:
        return f"carries an expression the runner does not evaluate: {expression}"
    return [platform_substitutions(text, root)]


def script_for(commands: list[str], prelude: str) -> str:
    """A verbatim step is the step's own text under `-eo pipefail`. A replacement list runs
    every command even after one fails (the workspace pass has --no-fail-fast semantics) and
    exits non-zero if any did, so the log names every failing crate, not just the first."""
    if len(commands) == 1:
        return prelude + commands[0] + "\n"
    body = "status=0\n"
    for command in commands:
        body += f"( {command} ) || status=1\n"
    return prelude + body + "exit $status\n"


def run_script(bash: str, script: str, cwd: Path, env: dict[str, str], log: Path, verbose: bool) -> int:
    with tempfile.NamedTemporaryFile("w", suffix=".sh", delete=False, encoding="utf-8", newline="\n") as handle:
        handle.write(script)
        path = handle.name
    try:
        with open(log, "w", encoding="utf-8", errors="replace") as out:
            proc = subprocess.Popen(
                [bash, "--noprofile", "--norc", "-eo", "pipefail", path],
                cwd=cwd, env=env, stdout=subprocess.PIPE, stderr=subprocess.STDOUT, text=True,
                encoding="utf-8", errors="replace",
            )
            assert proc.stdout is not None
            for line in proc.stdout:
                out.write(line)
                if verbose:
                    sys.stdout.write(line)
            return proc.wait()
    finally:
        os.unlink(path)


def step_row_matches(row: KnownRed, step: Step) -> bool:
    _platform, kind, workflow, name, _reason = row
    return kind == "step" and name == step.name and workflow in (ANY, step.workflow)


def classify_failure(step: Step, log_text: str, known: list[KnownRed]) -> tuple[str, str]:
    here = platform()
    for row in known:
        if row[0] == here and step_row_matches(row, step):
            return "KNOWN-RED", row[4]
    failed = set(re.findall(r"^test (\S+) \.\.\. FAILED", log_text, re.M))
    listed = {name: reason for plat, kind, _wf, name, reason in known if plat == here and kind == "test"}
    if failed and failed <= set(listed):
        return "KNOWN-RED", "; ".join(f"{t}: {listed[t]}" for t in sorted(failed))
    return "FAIL", ""


def ratchet_hits(step: Step, log_text: str, passed: bool, known: list[KnownRed]) -> list[str]:
    here = platform()
    hits = []
    for row in known:
        plat, kind, _workflow, name, _reason = row
        if plat != here:
            continue
        if step_row_matches(row, step) and passed:
            hits.append(f"step {name!r} passed here; remove its known-red row")
        if kind == "test" and re.search(rf"^test {re.escape(name)} \.\.\. ok$", log_text, re.M):
            hits.append(f"test {name!r} passed here; remove its known-red row")
    return hits


def run_plan(root: Path, steps: list[Step], overrides: dict[tuple[str, str], Override], known: list[KnownRed],
             tier: str, log_dir: Path, env_files: list[Path], build_jobs: int | None, test_threads: int | None,
             verbose: bool, bash: str | None = None, only_jobs: set[str] | None = None) -> list[Result]:
    Shell.configure(env_files, bash)
    bash = Shell.bash
    log_dir.mkdir(parents=True, exist_ok=True)
    runner_temp = log_dir / "runner-temp"
    runner_temp.mkdir(exist_ok=True)
    allowed = set(TIERS[: TIERS.index(tier) + 1])
    results: list[Result] = []
    for n, step in enumerate(steps):
        if only_jobs and step.job not in only_jobs:
            continue
        override = override_for(overrides, step.workflow, step.name)
        if step.tier not in allowed:
            results.append(Result(step, "SKIP", reason=f"tier {step.tier} (running {tier})"))
            continue
        commands = commands_for(step, root, override)
        if isinstance(commands, str):
            results.append(Result(step, "SKIP", reason=commands))
            continue
        missing = [t for t in (override.requires if override else ()) if not tool_present(t)]
        if missing:
            results.append(Result(step, "TOOL-MISSING", reason=f"needs {', '.join(missing)}", commands=commands))
            continue
        env = dict(os.environ)
        dropped = []
        for key, value in step.env.items():
            value = resolve_expressions(value)
            if unresolved_expression(value):
                dropped.append(key)  # a runner-install path; the local env-file provides it
            else:
                env[key] = value
        env.update({
            "CI": "true", "GITHUB_WORKSPACE": str(root), "RUNNER_TEMP": str(runner_temp),
            "GITHUB_PATH": str(runner_temp / "github-path"), "GITHUB_ENV": str(runner_temp / "github-env"),
            "GITHUB_OUTPUT": str(runner_temp / "github-output"), "GITHUB_STEP_SUMMARY": str(runner_temp / "github-step-summary"),
            "RUNNER_OS": {"windows": "Windows", "macos": "macOS", "linux": "Linux"}[platform()],
        })
        if build_jobs:
            env["CARGO_BUILD_JOBS"] = str(build_jobs)
            env.setdefault("SIGIL_CLIPPY_JOBS", str(build_jobs))
        if test_threads:
            env["RUST_TEST_THREADS"] = str(test_threads)
        script = script_for(commands, Shell.prelude())
        cwd = root / step.cwd if step.cwd else root
        slug = re.sub(r"[^A-Za-z0-9]+", "-", step.name).strip("-")[:60]
        log = log_dir / f"{n:03d}-{step.job}-{slug}.log"
        print(f"  {step.job}: {step.name} ...", flush=True)
        started = time.monotonic()
        code = run_script(bash, script, cwd, env, log, verbose)
        seconds = time.monotonic() - started
        log_text = log.read_text(encoding="utf-8", errors="replace")
        note = f"dropped job env with runner paths: {', '.join(dropped)}" if dropped else ""
        hits = ratchet_hits(step, log_text, code == 0, known)
        if hits:
            results.append(Result(step, "RATCHET", seconds, "; ".join(hits), log, commands))
        elif code == 0:
            results.append(Result(step, "PASS", seconds, note, log, commands))
        else:
            status, reason = classify_failure(step, log_text, known)
            reason = reason or f"exit {code}"
            results.append(Result(step, status, seconds, f"{reason}; {note}" if note else reason, log, commands))
        print(f"    {results[-1].status} ({seconds:.0f}s)", flush=True)
    return results


def skip_kind(reason: str) -> str:
    if reason.startswith("tier "):
        return "other tiers"
    if reason.startswith("a GitHub action") or reason == "GitHub-side plumbing":
        return "GitHub-side"
    if reason.startswith("carries an expression"):
        return "unevaluated expressions"
    return "by the plan"


def scoreboard(results: list[Result], skipped_jobs: list[Result], log_dir: Path | None, verbose: bool = False) -> int:
    """Every ran step on its own line; skips counted per job by kind (each kind is expected and
    declared, so a list of a hundred of them would hide the rows that matter). `--verbose` lists
    them, and an unevaluated expression is always listed because it names a step nobody ran."""
    counts = {s: 0 for s in STATUSES}
    seconds = 0.0
    print()
    for r in skipped_jobs:
        print(f"  SKIP job     {r.step.workflow}:{r.step.job}  ({r.reason})")
        counts["SKIP"] += 1
    by_job: dict[str, list[Result]] = {}
    for r in results:
        by_job.setdefault(r.step.job, []).append(r)
    for job, rows in by_job.items():
        skips: dict[str, int] = {}
        for r in rows:
            counts[r.status] += 1
            seconds += r.seconds
            if r.status == "SKIP":
                kind = skip_kind(r.reason)
                skips[kind] = skips.get(kind, 0) + 1
                if verbose or kind == "unevaluated expressions":
                    print(f"  SKIP         {job}: {r.step.name}  ({r.reason})")
                continue
            detail = f"  ({r.reason})" if r.reason else ""
            print(f"  {r.status:<12} {job}: {r.step.name}  [{r.seconds:.0f}s]{detail}")
        if skips and not verbose:
            print(f"  skipped      {job}: " + ", ".join(f"{n} {kind}" for kind, n in sorted(skips.items())))
    red = counts["FAIL"] + counts["RATCHET"] + counts["TOOL-MISSING"]
    summary = ", ".join(f"{counts[s]} {s}" for s in STATUSES if counts[s])
    print(f"\nci_locally: {summary} in {seconds / 60:.1f} min" + (f"; logs under {log_dir}" if log_dir else ""))
    if red:
        print("ci_locally: NOT green: fix the FAIL/RATCHET/TOOL-MISSING rows before pushing", file=sys.stderr)
        return 1
    print("ci_locally: green for this tier; SKIP and KNOWN-RED rows are counted above, not hidden (--verbose lists them)")
    return 0


# --------------------------------------------------------------------------- self-test

SCRATCH_WORKFLOW = """
name: scratch
on: push
jobs:
  probe:
    runs-on: ubuntu-latest
    steps:
      - name: Checkout
        uses: actions/checkout@v4
      - name: passes
        run: echo ok
      - name: fails
        run: exit 3
      - name: skipped by the plan
        run: exit 9
      - name: carries an expression
        run: echo "${{ secrets.NOPE }}"
      - name: needs a missing tool
        run: echo never
      - name: fails on a listed test
        run: |
          echo "test alpha ... FAILED"
          exit 1
      - name: fails on an unlisted test
        run: |
          echo "test gamma ... FAILED"
          exit 1
      - name: passes a listed test
        run: echo "test beta ... ok"
      - name: a listed step that passes
        run: echo fine
      - name: replaced
        run: exit 7
      - name: a replacement runs every command and sums the failures
        run: exit 8
      - name: works in its directory
        working-directory: sub
        run: test -f marker
  mac:
    runs-on: [self-hosted, macOS]
    steps:
      - name: never here
        run: exit 1
"""


def self_test() -> int:
    checks: list[tuple[str, bool]] = []
    key = "SIGIL_REPOSITORY_PRIVATE"
    step = {"name": "packages", "env": {key: "${{ github.event.repository.private }}"}}
    solver = {"ci.yml": {"jobs": {"solver": {"steps": [step]}}}}
    public_steps, _ = collect_steps(solver, {}, {})
    private_steps, _ = collect_steps({**solver, "export-dry-run.yml": {}}, {}, {})
    checks.append(("public solver keeps shared coverage", public_steps[0].env[key] == "false"))
    checks.append(("private solver requires both suites", private_steps[0].env[key] == "true"))
    here = platform()
    with tempfile.TemporaryDirectory() as scratch:
        root = Path(scratch)
        (root / ".github" / "workflows").mkdir(parents=True)
        (root / ".github" / "workflows" / "scratch.yml").write_text(SCRATCH_WORKFLOW, encoding="utf-8")
        (root / "sub").mkdir()
        (root / "sub" / "marker").write_text("", encoding="utf-8")
        overrides = {
            ("scratch.yml", "skipped by the plan"): Override(skip="planted skip"),
            (ANY, "needs a missing tool"): Override(requires=("no-such-tool-ci-locally",)),
            ("scratch.yml", "replaced"): Override(replace=lambda _root, _run: ["echo replaced"]),
            ("scratch.yml", "a replacement runs every command and sums the failures"): Override(
                replace=lambda _root, _run: ["echo first", "false", "echo third-still-ran"]),
        }
        known: list[KnownRed] = [
            (here, "test", "-", "alpha", "planted"),
            (here, "test", "-", "beta", "planted ratchet"),
            (here, "step", "scratch.yml", "a listed step that passes", "planted step ratchet"),
        ]
        workflows = load_workflows(root)
        steps, skipped_jobs = collect_steps(workflows, overrides, {"probe": "quick"})
        checks.append(("the self-hosted job is skipped as a job", [r.step.job for r in skipped_jobs] == ["mac"]))
        stale_override = {("scratch.yml", "no such step"): Override()}
        checks.append(("a stale override is refused", check_plan(steps, workflows, stale_override, [])[0] != []))
        stale_any = {(ANY, "no such step anywhere"): Override()}
        checks.append(("a stale any-workflow override is refused", check_plan(steps, workflows, stale_any, [])[0] != []))
        stale_row: list[KnownRed] = [(here, "step", "scratch.yml", "gone", "x")]
        checks.append(("a stale known-red step row is refused", check_plan(steps, workflows, {}, stale_row)[0] != []))
        absent = {("absent.yml", "whatever"): Override()}
        problems, dormant = check_plan(steps, workflows, absent, [])
        checks.append(("a key for an absent workflow file is dormant, not a problem", problems == [] and len(dormant) == 1))
        checks.append(("the planted plan is accepted", check_plan(steps, workflows, overrides, known) == ([], [])))
        results = run_plan(root, steps, overrides, known, "quick", root / "logs", [], None, None, False)
        by_name = {r.step.name: r for r in results}
        expected = {
            "Checkout": "SKIP",
            "passes": "PASS",
            "fails": "FAIL",
            "skipped by the plan": "SKIP",
            "carries an expression": "SKIP",
            "needs a missing tool": "TOOL-MISSING",
            "fails on a listed test": "KNOWN-RED",
            "fails on an unlisted test": "FAIL",
            "passes a listed test": "RATCHET",
            "a listed step that passes": "RATCHET",
            "replaced": "PASS",
            "a replacement runs every command and sums the failures": "FAIL",
            "works in its directory": "PASS",
        }
        for name, status in expected.items():
            got = by_name[name].status if name in by_name else "<absent>"
            checks.append((f"{name!r} is {status}", got == status))
        summed = by_name["a replacement runs every command and sums the failures"]
        summed_log = summed.log.read_text(encoding="utf-8") if summed.log else ""
        checks.append(("the command after a failing one in a replacement still ran", "third-still-ran" in summed_log))
        checks.append(("the expression skip names the expression", "secrets.NOPE" in by_name["carries an expression"].reason))
        checks.append(("the known-red reason is carried", "planted" in by_name["fails on a listed test"].reason))
        checks.append(("a failing step's log is kept", by_name["fails"].log is not None and by_name["fails"].log.is_file()))
        checks.append(("the scoreboard is red with a FAIL present", _quiet(lambda: scoreboard(results, skipped_jobs, None)) == 1))
        green = [r for r in results if r.status in ("PASS", "SKIP", "KNOWN-RED")]
        checks.append(("the scoreboard is green without one", _quiet(lambda: scoreboard(green, skipped_jobs, None)) == 0))
    # The real plan against the real workflows: the drift fence this runner rests on.
    real_workflows = load_workflows(ROOT)
    real_steps, _ = collect_steps(real_workflows, OVERRIDES, JOB_TIERS, include_lean=True)
    problems, dormant = check_plan(real_steps, real_workflows, OVERRIDES, load_known_reds(KNOWN_REDS))
    checks.append(("every real override and known-red step row names a real step", problems == []))
    for problem in problems:
        print(f"      {problem}")
    for key in dormant:
        print(f"      dormant: {key}")
    checks.append(("every real override tier is a tier", all(o.tier in (None, *TIERS) for o in OVERRIDES.values())))
    checks.append(("every job tier is a tier", all(t in TIERS for t in JOB_TIERS.values())))
    failed = [name for name, ok in checks if not ok]
    for name, ok in checks:
        print(f"  {'ok  ' if ok else 'FAIL'} {name}")
    if failed:
        print(f"\nSELF-TEST FAILED: {len(failed)} check(s) do not hold", file=sys.stderr)
        return 1
    print(f"\nself-test ok: all {len(checks)} checks hold")
    return 0


def _quiet(fn: Callable[[], int]) -> int:
    import contextlib
    import io

    with contextlib.redirect_stdout(io.StringIO()), contextlib.redirect_stderr(io.StringIO()):
        return fn()


# --------------------------------------------------------------------------- main

def list_plan(steps: list[Step], skipped_jobs: list[Result], overrides: dict[tuple[str, str], Override], root: Path, tier: str) -> None:
    allowed = set(TIERS[: TIERS.index(tier) + 1])
    for r in skipped_jobs:
        print(f"  SKIP job   {r.step.workflow}:{r.step.job}  ({r.reason})")
    for step in steps:
        override = override_for(overrides, step.workflow, step.name)
        action = commands_for(step, root, override)
        if isinstance(action, str):
            what = f"skip: {action}"
        elif override and override.replace:
            what = "replaced: " + " && ".join(action)[:110]
        else:
            what = "run"
        gate = "" if step.tier in allowed else "  (not in this tier)"
        print(f"  {step.tier:<5} {step.job}: {step.name}  -> {what}{gate}")


def main() -> int:
    ap = argparse.ArgumentParser(description=__doc__, formatter_class=argparse.RawDescriptionHelpFormatter)
    ap.add_argument("--tier", choices=TIERS, default="quick", help="how much of CI to rehearse (tiers nest)")
    ap.add_argument("--job", action="append", default=[], metavar="JOB", help="only this job id (repeatable)")
    ap.add_argument("--env-file", action="append", default=[], type=Path, metavar="FILE", help="a bash file sourced before every step (toolchain, Z3, target dir)")
    ap.add_argument("--build-jobs", type=int, help="CARGO_BUILD_JOBS and SIGIL_CLIPPY_JOBS for every step")
    ap.add_argument("--test-threads", type=int, help="RUST_TEST_THREADS for every step")
    ap.add_argument("--log-dir", type=Path, help="where step logs go (default: target/ci-locally/<stamp>)")
    ap.add_argument("--include-lean", action="store_true", help="also run the lake-building Lean jobs")
    ap.add_argument("--verbose", action="store_true", help="stream every step's output as well as logging it")
    ap.add_argument("--list", action="store_true", help="print the plan for this tier and exit")
    ap.add_argument("--self-test", action="store_true", help="prove the engine reports what it claims, then exit")
    args = ap.parse_args()
    if args.self_test:
        return self_test()
    workflows = load_workflows(ROOT)
    steps, skipped_jobs = collect_steps(workflows, OVERRIDES, JOB_TIERS, include_lean=args.include_lean)
    known = load_known_reds(KNOWN_REDS)
    problems, _dormant = check_plan(steps, workflows, OVERRIDES, known)
    if problems:
        for problem in problems:
            print(f"ci_locally: {problem}", file=sys.stderr)
        print("ci_locally: the override table or the known-red list is stale; refusing to run", file=sys.stderr)
        return 2
    if args.list:
        Shell.configure([p.resolve() for p in args.env_file])
        list_plan(steps, skipped_jobs, OVERRIDES, ROOT, args.tier)
        return 0
    log_dir = args.log_dir or ROOT / "target" / "ci-locally" / time.strftime("%Y%m%d-%H%M%S")
    print(f"ci_locally: tier {args.tier} on {platform()} from {ROOT}")
    results = run_plan(
        ROOT, steps, OVERRIDES, known, args.tier, log_dir, [p.resolve() for p in args.env_file],
        args.build_jobs, args.test_threads, args.verbose, only_jobs=set(args.job) or None,
    )
    return scoreboard(results, skipped_jobs, log_dir, args.verbose)


if __name__ == "__main__":
    sys.exit(main())
