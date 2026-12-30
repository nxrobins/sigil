"""The grant ceiling of one task: what the server a MODEL sends grants to may grant.

In the agentic loop the model writes each `sigil_forge` request, grants included. A server that
grants whatever a request asks for (`SIGIL_MCP_ALLOW_CALLER_GRANTS=1`, which the rest of the bench
uses for grants the harness itself chose) would hand a model any directory or host it named. So a
cell's server is started under a ceiling built from the task's own declared grants
(`task_server`), and `sigil-mcp` refuses a request outside it (R825) before the tool runs.

Load-bearing constraint: there is one definition of "within the ceiling", the server's
(`crates/sigil-mcp/src/ceiling.rs`). Nothing here re-implements it, except for the one forge the
server never sees: a forge that carries an entry capability runs on the `sigil` CLI, which has no
ceiling, so `capability_forge_refusal` decides that one here.
"""

from __future__ import annotations

from collections.abc import Callable, Mapping
from pathlib import Path
from typing import Any

from sigil_bench.mcp_client import SigilMCP
from sigil_bench.runner import resolve_grants
from sigil_bench.tasks import TaskSpec

# The grant kinds a ceiling file has. `caps` is not one: sigil-mcp grants no entry capability.
# `secret` is refused below, so it is not copied either.
_CEILING_KINDS = ("fs", "fs_write", "net", "kv", "kv_write", "time", "random")

# The code `sigil-mcp` refuses a request with when its operator's policy does not allow it. A
# refusal the harness makes itself carries the same code, so a model reads one rule.
GRANT_REFUSAL_CODE = "R825"


def ceiling_fuel(task: TaskSpec, default_fuel: int) -> int:
    """The most fuel a request may ask for under `task`'s ceiling: the larger of the task's own
    budget and the fuel the harness sends when a model names none, so neither of the harness's
    own requests is ever refused and a model cannot ask for more than both."""
    return max(task.fuel_budget, default_fuel)


def task_ceiling(task: TaskSpec, repo_root: Path, *, default_fuel: int) -> dict[str, Any]:
    """The ceiling document for `task`: exactly its declared grants, with roots resolved as the
    runner resolves them, and `ceiling_fuel` as the fuel maximum. A task that declares nothing
    gets a ceiling that allows nothing.

    Failure direction: a task that declares a `secret` is REFUSED here. Under a ceiling the
    server takes a secret by NAME and the harness's own forges send `NAME=VALUE`, so the task
    would fail verification for a reason that has nothing to do with the model.
    """
    declared = task.required_grants.to_mcp()
    if declared.get("secret"):
        raise ValueError(
            f"task {task.id} declares a `secret` grant, and a task's server under a grant ceiling "
            "takes a secret by NAME while the harness sends NAME=VALUE; such a task cannot run "
            "in the agentic loop yet"
        )
    resolved = resolve_grants(declared, repo_root)
    ceiling: dict[str, Any] = {kind: resolved[kind] for kind in _CEILING_KINDS if kind in resolved}
    ceiling["max_fuel"] = ceiling_fuel(task, default_fuel)
    return ceiling


def task_server(
    binary: Path, task: TaskSpec, repo_root: Path, *, default_fuel: int = 100_000
) -> Callable[[], SigilMCP]:
    """A factory of initialized servers held to `task`'s ceiling: the `mcp_factory` of a cell in
    which a model writes the requests (`loop.run_cell` refuses a server that is not held to
    one). The ceiling is built when a server is started, so a task that cannot have one fails
    inside the cell, as a harness error on that cell's row."""

    def factory() -> SigilMCP:
        ceiling = task_ceiling(task, repo_root, default_fuel=default_fuel)
        mcp = SigilMCP.spawn(binary, ceiling=ceiling)
        try:
            mcp.initialize()
        except BaseException:
            mcp.close()
            raise
        return mcp

    return factory


def capability_forge_refusal(
    asked: Mapping[str, list[str]], declared: Mapping[str, list[str]]
) -> str | None:
    """Why a model's forge that carries an entry capability may not run, or `None` when it may.

    `asked` is the grants of the model's request and `declared` the task's own, both as
    `resolve_grants` returns them (grant kind -> entries, filesystem roots absolute). Such a
    forge runs on the `sigil` CLI, because sigil-mcp grants no entry capability, and the CLI has
    no grant ceiling: it grants whatever its flags name. What the task's ceiling does for every
    other forge, this decides for that one.

    The rule is exact membership, kind by kind: an entry stands only when the task declares
    that very entry under that very kind. It is stricter than the server's ceiling, which also
    allows a directory under a declared root or a host under a declared `*.domain`. That is the
    price of not keeping a second copy of the server's rule here, where it could drift from the
    one that is enforced; a model that asks for a subdirectory is told the entry to ask for.

    Failure direction: a request this does not recognise as the task's own is REFUSED, and the
    tool does not run. Refusing too much costs a model one more request; allowing too much hands
    it a directory, a host or a capability the task never declared.
    """
    for kind, entries in asked.items():
        allowed = declared.get(kind, [])
        for entry in entries:
            if entry not in allowed:
                declares = ", ".join(f"`{one}`" for one in allowed) or "nothing"
                return (
                    f"grant `{kind}` entry `{_quoted(entry)}` is not one this task declares "
                    f"(for `{kind}` it declares {declares})"
                )
    return None


def _quoted(entry: object) -> str:
    """`entry` as a refusal quotes it: a model wrote it, so it is cut to a bounded length."""
    text = str(entry)
    return text if len(text) <= 120 else f"{text[:120]}… ({len(text) - 120} more characters)"


def refused_by_the_harness(message: str) -> dict[str, Any]:
    """The envelope of a forge the harness refused before anything ran, in the shape and with
    the code of the server's own grant refusal."""
    return {
        "schema_version": 2,
        "status": "error",
        "command": "forge",
        "diagnostics": [
            {
                "severity": "error",
                "code": GRANT_REFUSAL_CODE,
                "message": (
                    f"{message}; the request is refused whole (by the bench harness, which "
                    "holds a forge on the sigil CLI to the task's declared grants) and the "
                    "tool did not run"
                ),
                "location": None,
            }
        ],
        "data": {},
    }


def is_grant_refusal(envelope: Mapping[str, Any]) -> bool:
    """Whether `envelope` is a forge refused for its grants or its fuel, by the server's
    ceiling or by the harness."""
    return any(
        isinstance(diagnostic, dict) and diagnostic.get("code") == GRANT_REFUSAL_CODE
        for diagnostic in envelope.get("diagnostics") or []
    )
