"""Python client for the sigil-mcp server.

Mirrors `crates/sigil-mcp/tests/protocol.rs::Server` shape for shape-parity
with what real agent harnesses do. Spawns the binary, sends newline-delimited
JSON-RPC 2.0, reads responses.

Usage:
    with SigilMCP.spawn(binary_path) as mcp:
        mcp.initialize()
        envelope = mcp.check(source)
        ...
"""

from __future__ import annotations

import json
import os
import select
import shutil
import subprocess
import sys
import tempfile
import threading
from collections import deque
from collections.abc import Mapping
from pathlib import Path
from typing import Any

# Grant kinds a capability-granting forge can carry through the `sigil` CLI, with their flags.
# sigil-mcp grants no entry capability (`caps`), so such a forge runs on the CLI, which has no
# flag for `fs_write`, `time`, `random` or `secret`: a forge that needs one of those AND an entry
# capability is refused here rather than run with a grant silently dropped.
_CLI_GRANT_FLAGS = {
    "fs": "--fs",
    "net": "--net",
    "kv": "--kv",
    "kv_write": "--kv-write",
    "caps": "--grant-cap",
}

# The variables that choose sigil-mcp's grant policy (`crates/sigil-mcp/src/ceiling.rs`): the
# file that holds the operator's ceiling, and the opt-out that grants a request whatever it asks.
_CEILING_ENV = "SIGIL_MCP_GRANT_CEILING"
_CALLER_GRANTS_ENV = "SIGIL_MCP_ALLOW_CALLER_GRANTS"


class MCPError(RuntimeError):
    """Raised when the server returns a JSON-RPC error or the wire is broken."""

    def __init__(self, message: str, *, rpc: dict[str, Any] | None = None) -> None:
        super().__init__(message)
        self.rpc = rpc


class MCPTimeout(MCPError):
    """The server did not respond within the read deadline — almost always a model-authored
    program that hangs the oracle in an unbounded compile/verify loop (the WASM fuel limit only
    bounds *execution*). The offending child process is killed before this is raised, so a caller
    can catch it, respawn the client, score the task as failed, and continue."""


def _server_env(environ: Mapping[str, str], ceiling_file: Path | None = None) -> dict[str, str]:
    """The environment the bench starts `sigil-mcp` in.

    `sigil-mcp` grants nothing unless its operator says what it may grant (R825), and the bench
    is its server's operator. Which policy it sets depends on who writes the requests:

    * `ceiling_file` given: the server holds every request to that ceiling. This is the server a
      MODEL sends grants to (`sigil_bench.agentic.ceiling.task_server`), held to its task's own
      declared grants.
    * no `ceiling_file`: the stated opt-out, `SIGIL_MCP_ALLOW_CALLER_GRANTS=1`. The server grants
      whatever a request asks for, which is honest only where the harness itself chose the
      grants (a task's declared grants, sent by the runner).

    Failure direction: when whoever runs the bench set a ceiling of their own
    (`SIGIL_MCP_GRANT_CEILING`), that ceiling HOLDS, over the opt-out and over a task's ceiling
    alike. A task whose grants it does not allow then fails with R825 instead of running under
    grants the operator did not allow. The two variables are never set together (the server
    refuses to start with both).
    """
    env = {**environ, "SIGIL_ALLOW_UNVERIFIED_CERT": "1"}
    if _CEILING_ENV in env:
        return env
    if ceiling_file is not None:
        env[_CEILING_ENV] = str(ceiling_file)
        env.pop(_CALLER_GRANTS_ENV, None)
    else:
        env[_CALLER_GRANTS_ENV] = "1"
    return env


class SigilMCP:
    """Subprocess-backed MCP client. Use `spawn` (or the context manager) to
    create one; never call `__init__` directly."""

    def __init__(
        self,
        proc: subprocess.Popen[str],
        stderr_log: deque[str],
        reader_thread: threading.Thread,
        timeout: float | None = 90.0,
        cli_binary: Path | None = None,
        held_to_a_ceiling: bool = False,
        scratch: Path | None = None,
    ) -> None:
        self._proc = proc
        self._stderr_log = stderr_log
        self._reader = reader_thread
        self._next_id = 1
        self._closed = False
        # Per-request read deadline. A well-formed forge returns in well under a second (execution
        # is fuel-bounded); anything past this is a hang in compile/verify, so we give up on it.
        self._timeout = timeout
        # The `sigil` CLI beside the server binary: the forge path for an entry capability grant.
        self._cli_binary = cli_binary
        # Whether this server holds each request's grants to a ceiling (a task's, or the
        # operator's own) instead of granting whatever a request asks for.
        self.held_to_a_ceiling = held_to_a_ceiling
        # The private directory of this server's ceiling file, removed when the server ends.
        self._scratch = scratch

    # ── Lifecycle ─────────────────────────────────────────────────────────

    @classmethod
    def spawn(
        cls,
        binary_path: Path,
        timeout: float | None = 90.0,
        *,
        ceiling: Mapping[str, Any] | None = None,
    ) -> "SigilMCP":
        """Start the server. With `ceiling` (a grant ceiling document, as `sigil-mcp` reads one
        from `SIGIL_MCP_GRANT_CEILING`), the server holds every request to it; without one it
        grants whatever a request asks for (`_server_env` says when each is right)."""
        if not binary_path.is_file():
            raise FileNotFoundError(
                f"sigil-mcp binary not found at {binary_path}. "
                "Run `cargo build --release -p sigil-mcp` first."
            )
        scratch: Path | None = None
        ceiling_file: Path | None = None
        if ceiling is not None and _CEILING_ENV not in os.environ:
            # A directory of this server's own (mode 0700), outside the repository, so no task's
            # write root reaches the ceiling file; the server refuses to start if one does.
            scratch = Path(tempfile.mkdtemp(prefix="sigil_bench_ceiling_")).resolve()
            ceiling_file = scratch / "ceiling.json"
            ceiling_file.write_text(json.dumps(ceiling), encoding="utf-8")
        env = _server_env(os.environ, ceiling_file)
        try:
            proc = cls._start(binary_path, env)
        except BaseException:
            if scratch is not None:
                shutil.rmtree(scratch, ignore_errors=True)
            raise
        # Cap stderr capture so a chatty server can't OOM the harness.
        stderr_log: deque[str] = deque(maxlen=200)

        def drain_stderr() -> None:
            assert proc.stderr is not None
            for line in proc.stderr:
                stderr_log.append(line.rstrip())

        reader = threading.Thread(target=drain_stderr, daemon=True)
        reader.start()
        suffix = ".exe" if sys.platform == "win32" else ""
        cli_binary = binary_path.with_name(f"sigil{suffix}")
        return cls(
            proc,
            stderr_log,
            reader,
            timeout=timeout,
            cli_binary=cli_binary,
            held_to_a_ceiling=_CEILING_ENV in env,
            scratch=scratch,
        )

    @staticmethod
    def _start(binary_path: Path, env: dict[str, str]) -> subprocess.Popen[str]:
        return subprocess.Popen(
            [str(binary_path)],
            stdin=subprocess.PIPE,
            stdout=subprocess.PIPE,
            stderr=subprocess.PIPE,
            text=True,
            encoding="utf-8",
            errors="replace",
            bufsize=1,  # line-buffered
            # The bench runs a solver-off `sigil-mcp` build and legitimately
            # EXECUTES tools to measure model output — it is a benchmark, not a
            # security gate. `sigil_forge` now fails closed on a solver-off build
            # (R817) unless this override is set, so opt into it here (the same
            # override the Rust protocol tests use). This restores the pre-gate
            # behaviour for the harness without weakening the gate for real use.
            env=env,
        )

    def __enter__(self) -> "SigilMCP":
        return self

    def __exit__(self, *_exc: Any) -> None:
        self.close()

    def close(self) -> None:
        if self._closed:
            return
        self._closed = True
        try:
            if self._proc.stdin and not self._proc.stdin.closed:
                self._proc.stdin.close()
        except (BrokenPipeError, OSError):
            pass
        try:
            self._proc.wait(timeout=5)
        except subprocess.TimeoutExpired:
            self._proc.kill()
            self._proc.wait(timeout=2)
        finally:
            self._discard_scratch()

    def _discard_scratch(self) -> None:
        if self._scratch is not None:
            shutil.rmtree(self._scratch, ignore_errors=True)
            self._scratch = None

    @property
    def stderr_log(self) -> list[str]:
        return list(self._stderr_log)

    # ── Wire-level request ────────────────────────────────────────────────

    def _request(self, method: str, params: Any = None) -> dict[str, Any]:
        if self._closed:
            raise MCPError("client is closed")
        request_id = self._next_id
        self._next_id += 1
        payload = {
            "jsonrpc": "2.0",
            "id": request_id,
            "method": method,
            "params": params if params is not None else {},
        }
        line = json.dumps(payload, separators=(",", ":")) + "\n"
        assert self._proc.stdin is not None
        try:
            self._proc.stdin.write(line)
            self._proc.stdin.flush()
        except (BrokenPipeError, OSError) as e:
            # A server that refused to start (a grant ceiling it cannot honour) is gone by now;
            # the reason is the last thing it wrote.
            stderr_tail = "\n".join(self.stderr_log[-10:])
            raise MCPError(f"failed writing request: {e}; stderr tail:\n{stderr_tail}") from e

        assert self._proc.stdout is not None
        if self._timeout is not None:
            # Each response is a single newline-terminated line the server writes atomically, so a
            # readable fd means the full line is available. No readiness within the deadline means
            # the oracle is wedged (spinning on a pathological program); kill it so it stops
            # burning CPU and raise a recoverable timeout.
            ready, _, _ = select.select([self._proc.stdout], [], [], self._timeout)
            if not ready:
                self._proc.kill()  # SIGKILL: stops the CPU-spinning oracle at once
                try:
                    self._proc.wait(timeout=5)  # reap it so no zombie lingers
                except subprocess.TimeoutExpired:
                    pass
                self._closed = True
                self._discard_scratch()
                stderr_tail = "\n".join(self.stderr_log[-10:])
                raise MCPTimeout(
                    f"no response to {method} within {self._timeout}s; server killed. "
                    f"stderr tail:\n{stderr_tail}"
                )
        response_line = self._proc.stdout.readline()
        if not response_line:
            stderr_tail = "\n".join(self.stderr_log[-10:])
            raise MCPError(
                f"server closed stdout before responding to {method}; "
                f"stderr tail:\n{stderr_tail}"
            )
        try:
            response = json.loads(response_line)
        except json.JSONDecodeError as e:
            raise MCPError(
                f"non-JSON response: {e}\nline: {response_line!r}"
            ) from e
        if response.get("jsonrpc") != "2.0":
            raise MCPError(f"missing jsonrpc=2.0 marker: {response}", rpc=response)
        if response.get("id") != request_id:
            raise MCPError(
                f"id mismatch: expected {request_id}, got {response.get('id')}",
                rpc=response,
            )
        if "error" in response:
            err = response["error"]
            raise MCPError(
                f"server error {err.get('code')}: {err.get('message')}",
                rpc=response,
            )
        return response["result"]

    # ── Public protocol surface ───────────────────────────────────────────

    def initialize(self) -> dict[str, Any]:
        return self._request("initialize", {})

    def list_tools(self) -> list[dict[str, Any]]:
        return self._request("tools/list", {})["tools"]

    def _call_tool(self, name: str, arguments: dict[str, Any]) -> dict[str, Any]:
        result = self._request(
            "tools/call", {"name": name, "arguments": arguments}
        )
        try:
            text = result["content"][0]["text"]
        except (KeyError, IndexError, TypeError) as e:
            raise MCPError(
                f"tool {name} did not return a text content item: {result}"
            ) from e
        try:
            return json.loads(text)
        except json.JSONDecodeError as e:
            raise MCPError(
                f"tool {name} text was not JSON: {e}\ntext: {text!r}"
            ) from e

    def check(self, source: str) -> dict[str, Any]:
        return self._call_tool("sigil_check", {"source": source})

    def forge(
        self,
        source: str,
        *,
        input: str = "",
        fuel: int = 100_000,
        grants: dict[str, list[str]] | None = None,
    ) -> dict[str, Any]:
        if grants and grants.get("caps"):
            return self._forge_with_cli(source, input=input, fuel=fuel, grants=grants)
        args: dict[str, Any] = {"source": source, "input": input, "fuel": fuel}
        if grants is not None:
            args["grants"] = grants
        return self._call_tool("sigil_forge", args)

    def _forge_with_cli(
        self, source: str, *, input: str, fuel: int, grants: dict[str, list[str]]
    ) -> dict[str, Any]:
        """Forge through `sigil forge --json`, for a grant of an entry capability: sigil-mcp
        grants none, and `--grant-cap <Type>` is how a host agrees to one (a tool that releases a
        secret with `declassify` takes a `Declassify`). Returns the CLI's envelope, which has the
        server's shape (`status`, `diagnostics`, `data.output_text`). Fails closed: a grant kind
        the CLI cannot carry is an error, never dropped."""
        unsupported = sorted(set(grants) - set(_CLI_GRANT_FLAGS))
        if unsupported:
            raise MCPError(
                f"an entry capability grant runs on the sigil CLI, which cannot also grant {unsupported}"
            )
        cli = self._cli_binary
        if cli is None or not cli.is_file():
            raise MCPError(
                f"an entry capability grant needs the sigil CLI beside sigil-mcp; not found at {cli}. "
                "Run `cargo build --release -p sigil -p sigil-mcp` first."
            )
        with tempfile.TemporaryDirectory(prefix="sigil_bench_forge_") as scratch:
            path = Path(scratch) / "tool.sigil"
            path.write_text(source, encoding="utf-8")
            argv = [str(cli), "forge", str(path), "--json", "--input", input, "--fuel", str(fuel)]
            for kind, flag in _CLI_GRANT_FLAGS.items():
                for value in grants.get(kind, []):
                    argv += [flag, value]
            try:
                done = subprocess.run(
                    argv,
                    capture_output=True,
                    text=True,
                    encoding="utf-8",
                    errors="replace",
                    timeout=self._timeout,
                    # The same benchmark-only override the server is spawned with (R817).
                    env={**os.environ, "SIGIL_ALLOW_UNVERIFIED_CERT": "1"},
                )
            except subprocess.TimeoutExpired as e:
                raise MCPTimeout(f"sigil forge did not finish within {self._timeout}s") from e
        try:
            return json.loads(done.stdout)
        except json.JSONDecodeError as e:
            raise MCPError(
                f"sigil forge printed no JSON envelope (exit {done.returncode}): "
                f"{done.stdout[-500:]!r} {done.stderr[-500:]!r}"
            ) from e

    def lookup_error(self, code: str) -> dict[str, Any]:
        return self._call_tool("sigil_lookup_error", {"code": code})

    def inspect_uses(self, source: str) -> dict[str, Any]:
        """Phase 5a-4: parse-aware introspection of `use` decls per
        module. Returns the `sigil_inspect_uses` envelope with
        `data.modules: { <module>: [<imported>] }`. Used by the
        stdlib-usage verifier (I10) to confirm an LLM-generated source
        actually imports the stdlib modules its task requires —
        comments and string literals containing `use sigil::...;` do
        NOT appear in the response (per AP18 anti-pattern)."""
        return self._call_tool("sigil_inspect_uses", {"source": source})
