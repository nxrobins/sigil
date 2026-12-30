# Sigil MCP Server (`sigil-mcp`)

`sigil-mcp` exposes the Sigil compiler and runtime as Model Context Protocol
tools. An LLM agent harness (Claude Code, Claude Desktop, or any other MCP
client) can call these tools to drive a compile-feedback loop directly —
generate `.sigil` source, compile it, read structured diagnostics, regenerate
until clean, then execute under the I/O grants the server's operator allows.

## Architecture

The server runs an **agent-driven loop**. It exposes four primitive tools:

- `sigil_check(source)` — compile-only, returns a structured JSON envelope
  with diagnostics on failure.
- `sigil_forge(source, input?, fuel?, grants?)` — compile + execute in an
  ephemeral Wasmtime sandbox. Returns the same envelope shape plus output
  and fuel-consumed data on success.
- `sigil_lookup_error(code)` — return the registry entry (title, fix recipe,
  category, doc URL) for a stable diagnostic code like `T060` or `R001`.
- `sigil_inspect_uses(source)` — parse-aware introspection of `use`
  declarations per module. Used by callers (notably the bench harness)
  to verify that a generated source actually imports a required stdlib
  module — comments and string-literal `use sigil::...;` mentions do
  NOT appear in the output.

The server has **no LLM access of its own**. The calling agent is the loop:
it generates source, calls `sigil_check`, reads the diagnostics, regenerates,
and finally calls `sigil_forge` with the grants the tool needs. The server
holds those to its operator's policy, and by default grants none (see
[Grants and the operator's ceiling](#grants-and-the-operators-ceiling)). The
server is stateless and ships as a single binary; the only credentials it
holds are the secrets an operator puts in a grant ceiling.

## Envelope schema v2

Every response from a compile-time tool (`sigil_check`, `sigil_forge`,
`sigil_inspect_uses`) carries `schema_version: 2`. v2 adds two
load-bearing fields over v1:

- **`data.timing`**: `{ check_ms: u64, modules_seen: u32, sigs_built: u32, partial: bool }` —
  wall-clock latency of the compile pass plus structural counters.
  Present on **success AND error envelopes**. `partial: true` indicates
  the compile didn't reach completion (e.g. parse failure stopped sig
  collection). Engineers and dashboards correlate compiler regressions
  on this without parsing free-text fields. Consumers that ignore
  unknown fields are unaffected by the addition.
- **Diagnostic structure**: `message` and `hint` are SEPARATE fields
  (never concatenated). Agents read `data.diagnostics[i].hint` directly
  for the fix recipe; humans read `message` for the failure description.
  The hint is required (never empty) for any code where a recipe makes
  sense — if you see an empty hint, that's a registry bug.

`tools/list` and `initialize` envelopes are EXEMPT from the timing field
(no compile happens) — documented as the only exception.

**v1 → v2 migration**: v2 only adds fields. Existing consumers that
ignored unknown JSON fields continue to work; those that asserted
`schema_version == 1` need to be widened. Old transcripts on disk
(`schema_version: 1`) are rejected by `--resume` flows that require
the integrity layer (Phase 5a-4 / I24); start a fresh run instead.

## Build

```bash
cargo build --release -p sigil-mcp
# Binary lands at target/release/sigil-mcp(.exe)
```

The MCP server only needs the `json` feature on `sigil-compiler` (default).
It does **not** need Z3 (the `solver` feature) — the structural checks the
compiler runs without Z3 are sufficient for agent-driven iteration.

## Wire into Claude Code

Add to `~/.claude.json` (or `.claude/mcp_servers.json`):

```json
{
  "mcpServers": {
    "sigil": {
      "command": "/abs/path/to/target/release/sigil-mcp",
      "args": [],
      "env": { "SIGIL_MCP_GRANT_CEILING": "/abs/path/to/sigil-ceiling.json" }
    }
  }
}
```

Then `/mcp` in a Claude Code session lists the available tools. The `env`
entry names the operator's grant ceiling. Without it the server grants
nothing: tools still compile and run, and a `sigil_forge` call that carries
grants is refused (`R825`). See
[Grants and the operator's ceiling](#grants-and-the-operators-ceiling).

## Wire into Claude Desktop

Add to `claude_desktop_config.json` (location varies by OS — see Anthropic's
MCP setup docs):

```json
{
  "mcpServers": {
    "sigil": {
      "command": "/abs/path/to/target/release/sigil-mcp",
      "env": { "SIGIL_MCP_GRANT_CEILING": "/abs/path/to/sigil-ceiling.json" }
    }
  }
}
```

Restart Claude Desktop. The Sigil tools appear in the tools panel.

## Tool reference

### `sigil_check`

Compile a Sigil source string and return a structured diagnostic envelope.

A module that exports `tool_main` is also held to the tool-entry rules
`sigil_forge` applies (the entry's selection, the forge entry ABI, a `@Public`
result), by the same compiler function `sigil_forge` and single-file
`sigil check` use: an entry the forge would refuse fails the check with
`S002`, so `sigil_check` never passes a tool that `sigil_forge` then refuses
for its entry. On success
`data.entry_caps` lists the capability types the entry takes after its two
inputs, in order (`[]` for the canonical ABI, `null` when the module exports
no `tool_main`). This server grants no entry capabilities, so `sigil_forge`
refuses a tool whose `entry_caps` is not empty (`R822`).

**Input:**
```json
{ "source": "module sigil; fn boot() -> i64 { return 42; }" }
```

**Success envelope:**
```json
{
  "schema_version": 2,
  "status": "ok",
  "command": "check",
  "data": {
    "source_name": "<mcp>",
    "primary_module": "sigil",
    "wasm_inner_bytes": 294,
    "wasm_outer_bytes": null,
    "air_function_count": 1,
    "fuel_budget": 128,
    "entry_caps": null,
    "timing": {
      "check_ms": 1,
      "modules_seen": 1,
      "sigs_built": 1,
      "partial": false
    }
  }
}
```

**Error envelope:**
```json
{
  "schema_version": 2,
  "status": "error",
  "command": "check",
  "diagnostics": [
    {
      "severity": "error",
      "code": "T060",
      "title": "Undefined local",
      "message": "undefined local `ready`",
      "hint": "This name is not in scope. Declare it with `let`, ...",
      "doc_url": "sigil://errors/T060",
      "location": { "file": "<mcp>", "span": { ... }, "line": 1, "column": 42 }
    }
  ],
  "data": {
    "timing": {
      "check_ms": 0,
      "modules_seen": 1,
      "sigs_built": 0,
      "partial": true
    }
  }
}
```

### `sigil_forge`

Compile a Sigil tool module and execute it once in an ephemeral sandbox.
The source must export `pub fn tool_main(input_ptr: i64, input_len: i64) -> i64`,
its result declared `@Public` (an entry declared above it is `S002`, as from
`sigil forge`). The server grants no entry capability, so an entry that takes one after
its inputs (`release: Declassify`) is refused (`R822`); `sigil forge --grant-cap`
runs it.

**Input:**
```json
{
  "source": "module tool; pub fn tool_main(input_ptr: i64, input_len: i64) -> i64 { return 0; }",
  "input": "hello",
  "fuel": 100000,
  "grants": {
    "fs": ["/tmp/work"],
    "net": ["api.github.com", "*.example.com"]
  }
}
```

`fuel` defaults to 100000, or to the operator's maximum where that is lower.
`grants` defaults to `{}` (fully sandboxed, every FFI call returns 403). The
categories are `fs`, `fs_write`, `net`, `kv`, `kv_write`, `time`, `random` and
`secret`; `tools/list` publishes all eight.

Whether a request that carries grants runs at all is the operator's policy
([Grants and the operator's ceiling](#grants-and-the-operators-ceiling)):
by default it is refused whole (`R825`), and under a ceiling it runs only when
every entry is within the ceiling. The example above runs on a server whose
ceiling allows that directory and those hosts.

Under every policy that reads a descriptor, a filesystem or kv grant root is
canonicalized and must resolve to an existing directory: a root that is empty,
missing or a file refuses the forge before the tool runs (`R808`), instead of
being kept as a grant that grants nothing; the runtime's own
`IoGrants::validate` refuses an empty or relative root, and a category of more
than 256 entries, with the same code. A network host pattern is an exact host,
`*.domain` (the domain and every host under it) or `*` (every host).

A key `grants` does not have is ignored under every policy, without a
diagnostic. That denies: the category it was meant for stays empty, and the
calls it was meant to allow return 403.

On a server started with `SIGIL_MCP_ALLOW_CALLER_GRANTS=1`, three more
malformed grants are dropped without a diagnostic and the forge runs without
them: a `time` kind other than `"wall"`, a `random` kind other than
`"secure"`, and a `secret` entry with no `=` or with an empty name; and a `kv`
or `kv_write` entry that is not `NAMESPACE=DIR` with both halves present is
`R808`. A dropped grant denies, as above, and a request that names a secret
which was not granted is not sent. The tool gets less than was asked for,
never more. Under a ceiling none of these is dropped: a `time` or `random`
kind the ceiling does not list is refused (`R825`), and a `secret` entry is a
NAME, granted when the ceiling holds it and refused (`R825`) when it does
not.

**Success envelope:**
```json
{
  "schema_version": 2,
  "status": "ok",
  "command": "forge",
  "data": {
    "wasm_bytes": 294,
    "function_count": 1,
    "fuel_budget": 100000,
    "fuel_consumed": 4,
    "output_bytes": 5,
    "output_text": "hello",
    "timing": {
      "check_ms": 1,
      "forge_ms": 4,
      "modules_seen": 1,
      "sigs_built": 1,
      "partial": false
    }
  }
}
```

**Compile error**: same shape as `sigil_check` error.

**Runtime error** (fuel exhaustion, trap, missing entry point, invalid output)
returns a single `R8xx`-coded diagnostic:
```json
{
  "schema_version": 2,
  "status": "error",
  "command": "forge",
  "diagnostics": [
    {
      "severity": "error",
      "code": "R801",
      "title": "Fuel exhausted",
      "message": "tool exhausted fuel budget after 100000 units",
      "doc_url": "sigil://errors/R801",
      "location": null
    }
  ],
  "data": {
    "timing": {
      "check_ms": 1,
      "forge_ms": 12,
      "modules_seen": 1,
      "sigs_built": 1,
      "partial": true
    }
  }
}
```

### `sigil_lookup_error`

Look up a stable diagnostic code in the central registry.

**Input:**
```json
{ "code": "R001" }
```

**Output:**
```json
{
  "schema_version": 2,
  "status": "ok",
  "command": "lookup_error",
  "data": {
    "code": "R001",
    "title": "Outer-ring code cannot own capabilities",
    "default_hint": "Outer-ring code cannot own a capability. Keep the code that owns and uses the capability in an inner-ring module. ...",
    "category": "Ring",
    "doc_url": "sigil://errors/R001"
  }
}
```

Use this when a `sigil_check` / `sigil_forge` diagnostic returns a code you
want more context on.

### `sigil_inspect_uses`

Parse-aware introspection of `use` declarations per module. Returns a
`module_name → [imported module names]` map for every module in the
input source. Comments and string-literal `use sigil::...;` mentions
do NOT appear — only real `use` decls the parser saw.

The bench harness calls this from its parse-aware verifier (Phase 5a-4
/ I10 / AP18) to confirm an LLM-generated source actually imports the
stdlib modules its task requires. A regex-based check would happily
accept commented-out or string-literal mentions; this tool doesn't.

**Input:**
```json
{ "source": "module tool;\nuse sigil::fs;\nuse sigil::json;\npub fn tool_main(...) -> i64 { return 0; }" }
```

**Success envelope:**
```json
{
  "schema_version": 2,
  "status": "ok",
  "command": "inspect_uses",
  "data": {
    "modules": {
      "tool": ["fs", "json"]
    },
    "timing": {
      "check_ms": 0,
      "modules_seen": 1,
      "sigs_built": 0,
      "partial": false
    }
  }
}
```

**Parser failure**: same envelope shape with `status: "error"`,
diagnostics array populated, and `data.timing.partial: true`. Callers
that need to distinguish "module didn't import X" from "source didn't
parse at all" should check `status` first.

## Grants and the operator's ceiling

What a `sigil_forge` request may be granted is decided by whoever starts the
server, once, at start-up. A request never decides it. The server reads two
variables from its environment and writes the policy in force to stderr as it
starts:

| environment | policy | a request that carries grants |
|---|---|---|
| neither variable set (the default) | closed | is refused whole (`R825`). A tool that asks for no grant still runs. |
| `SIGIL_MCP_GRANT_CEILING=<absolute path>` | a ceiling | is granted as asked when every entry is within the ceiling, and refused whole (`R825`) when one is not |
| `SIGIL_MCP_ALLOW_CALLER_GRANTS=1` | caller grants | is granted whatever it asks for, as every request was before 2026-11-29 |

A request is granted as asked or refused whole. It is never narrowed to fit: a
tool that ran with less than its caller asked for would fail in ways its
envelope does not explain. A setting the server cannot honour stops it from
starting (exit status 2, with the reason on stderr) instead of starting under
another policy: a ceiling file that is missing or does not stand (below), a
path that is not absolute, an opt-out with any value but `1`, or both
variables at once.

`SIGIL_MCP_ALLOW_CALLER_GRANTS=1` is for an operator who is also the caller,
such as a local test harness. Under it the only gate on a grant is the MCP
client's approval of the call. An agent that approves its own calls then
holds every grant it names, a bare `*` host included.

### The ceiling file

```json
{
  "fs": ["/srv/sigil/readable"],
  "fs_write": ["/srv/sigil/scratch"],
  "net": ["api.github.com", "*.example.com"],
  "kv": ["cache=/srv/sigil/kv/cache"],
  "kv_write": ["cache=/srv/sigil/kv/cache"],
  "time": ["wall"],
  "random": ["secure"],
  "secret": ["GITHUB_TOKEN=<the token>"],
  "max_fuel": 1000000
}
```

Every key is optional, and a category left out allows nothing. A key this
format does not have is refused, not ignored. Each entry is checked when the
server starts:

| key | an entry is | refused at start-up |
|---|---|---|
| `fs`, `fs_write` | a directory a request may read (write) under | a path that is relative, missing or not a directory |
| `net` | a host pattern in lower case: an exact host, `*.domain` (the domain and every host under it) or `*` (every host) | an upper-case letter, a port, a scheme, a path, a `*` anywhere else |
| `kv`, `kv_write` | `NAMESPACE=DIR`: a namespace and the directory the operator serves it from | a missing half, a directory `fs` would refuse, a namespace bound twice |
| `time` | `"wall"`, the wall clock | any other kind |
| `random` | `"secure"`, secure random bytes | any other kind |
| `secret` | `NAME=VALUE`: a secret the operator holds | no `=`, an empty name, a name held twice |
| `max_fuel` | the most fuel a request may ask for; absent means no maximum | `0` |

The server also refuses to start when the ceiling file, or the server's own
binary, is inside one of the ceiling's `fs_write` or `kv_write` roots. A tool
granted that root could rewrite the ceiling the next start reads, or replace
the build that enforces it.

The file holds each secret's value in the clear, so give it a credential's
permissions. The server never repeats a value: not on stderr, not in a
refusal, not in an envelope.

### What a request asks for under a ceiling

| category | within the ceiling when |
|---|---|
| `fs`, `fs_write` | the root resolves to one of the ceiling's directories for that category or to a directory under one, compared by path component after symlinks are resolved. A root the ceiling lists under `fs` is not thereby writable. |
| `net` | every host the pattern matches is matched by one pattern of the ceiling: an exact host under itself, under `*.domain` or under `*`; `*.sub.domain` under `*.domain`; `*` under `*` alone. `xexample.com` is not under `*.example.com`. A pattern with none of those three shapes is outside every ceiling. |
| `kv`, `kv_write` | the entry is a namespace the ceiling binds, named alone (`"cache"`). The directory is the operator's. `NAMESPACE=DIR` stands only when DIR is that directory. |
| `time`, `random` | the ceiling lists the kind |
| `secret` | the entry is the NAME of a secret the ceiling holds. The value is the operator's and never passes through the caller. An entry that carries `=` is refused. |
| `fuel` | it is at or under `max_fuel`. A request that names no fuel gets 100000, or `max_fuel` where that is lower. |

A refusal names the entry that is outside and what the ceiling allows in that
category (its first eight entries), so the caller can ask again for less:

```
grant `net` entry `evil.example` is outside the operator's grant ceiling, which allows
`api.github.com`, `*.example.com` for `net`; the request is refused whole and the tool did not run
```

So a ceiling's host names, directories, namespace names and secret NAMES are
shown to any caller that asks for something outside them. Secret values are
not. A grant that is malformed in itself is `R808` under a ceiling as under
none.

### Changing the ceiling

The ceiling in force is the one the server read when it started. Each
request's worker is handed that ceiling over its pipe and never reads the
file, so an edit to the file, by the operator or by anything else, changes
nothing until the server is restarted.

### What a ceiling does not bound

Stated so nobody assumes it:

- **The address a granted host name resolves to.** A grant is checked against
  the host's name, on the first request and on each redirect, and nothing
  checks the address it resolves to. A ceiling that allows `*` therefore
  allows loopback, link-local (a cloud's metadata service) and private
  addresses. A ceiling of exact names bounds this by the operator's trust in
  those names' DNS.
- **The scheme and port** of a request to a granted host, and its method:
  every `net` grant allows GET and POST.
- **Which granted host a held secret is sent to.** A request may ask for any
  secret the ceiling holds together with any host the ceiling allows, so put a
  secret in a ceiling only when every host in that ceiling may see it.
- **What a tool sends to a host it may reach.** A tool granted a readable
  directory and a host can send what it read to that host.
- **Who is asking.** One ceiling holds every request; the server has no
  notion of a caller to give a second ceiling to.

Entry capabilities are unchanged: the server grants none, under every policy.

## Suggested agent loop

```
1. agent generates initial .sigil source from task description
2. agent calls sigil_check(source)
   if status == "error":
     for each diagnostic in diagnostics:
       agent reads code + title + hint
     agent generates corrected source, goto 2
3. agent presents source + intended grants to user for approval
4. agent calls sigil_forge(approved_source, input, grants)
   if a diagnostic is R825: the operator's policy refused the grants;
     ask for less (the message says what is allowed), do not retry as is
5. agent reports the output to the user
```

Step 3 is the client's own gate, where it has one. The server does not see it
and does not rely on it: what it enforces is the operator's policy.

Termination: cap the loop at N attempts (5 is reasonable). On exhaustion,
report the final diagnostics to the user.

## Internal failures, request workers and limits

Every `tools/call` is answered by a **worker** (`sigil_check`, `sigil_forge`,
`sigil_inspect_uses`, and any tool the server does not list as its own), unless
it calls `sigil_lookup_error`, which takes no source. The server reads which
tool a call names with the same parse that answers it, so the call's form
changes nothing: params given as an object (`{"name", "arguments"}`) or as an
array (`[name, arguments]`) go to a worker alike, and a call whose tool the
server cannot read goes to one too. A worker is a second copy of the
`sigil-mcp` binary, started for that one request as
`sigil-mcp --sigil-mcp-worker <heap budget>`, which reads the request on its
stdin, writes the answer on its stdout and exits. No shell starts it, and the
source and grants travel over the pipe, never in its arguments or a file. The
operator's grant policy travels with a `sigil_forge` call, a ceiling's held
secrets included, so the worker decides the request's grants under the policy
the server read at start-up and never reads the ceiling file itself. The
worker of any other call is handed a closed policy: it holds no secret and
could grant nothing. The worker inherits the
server's environment and working directory, so it holds what the server held
when it compiled in-process: the grants the policy allows this request and
nothing more. It must be the server's own build: if the binary the server
started from is replaced on disk (an upgrade in place), every call a worker
would answer is refused with `R824` until the server is restarted. What that
check cannot see is listed under "Not contained" below.
`initialize`, `tools/list` and `sigil_lookup_error` the server answers itself.

The server holds each worker to two limits, set in the server's environment:

| variable | default | bounds |
|---|---|---|
| `SIGIL_MCP_TIME_LIMIT_SECS` | 120 | wall-clock time from the worker's start to its exit (1 to 86,400) |
| `SIGIL_MCP_HEAP_LIMIT_MIB` | 1024 | heap the worker holds at once, through Rust's allocator (1 to 1,048,576) |

A variable that is set but is not a whole number in range stops the server
from starting (exit status 2, with the reason on stderr); it is not replaced
by the default, and there is no setting for "no limit". The defaults come from
measurements through the server on a debug build (2026-11-12): within the
64 KB source cap, the slowest legal shape known checks in 17.5 s and the
heaviest needs a 205 MiB budget (a source of 65,526 `;`, each a diagnostic),
every tracked `.sigil` file checks in under a second, and the compile-work
budget lets one pass run about 59 s before it refuses. A release build is
faster: 1.6 times on an 11.6 KB stdlib module, 6.5 times on deep loop nests.

A worker costs its request the start of a process. Measured on this
repository's development Mac (2026-11-12, median of 30): 5 to 12 ms more on a
trivial request and 8 to 18 ms more (4 to 7 %) on an 11.6 KB module, on debug
and release builds alike, the larger figures with the solver, which every
worker loads afresh. Nothing is kept warm between requests.

A request whose worker does not answer cleanly is still answered, always with
the tools' error envelope and `isError: true`, and the server goes on to the
next request:

| how the worker ended | the request's diagnostic |
|---|---|
| its handler panicked (a compiler bug); the worker caught it and answered | `I001`, carrying the panic's text |
| it ran past the time limit, and the server killed it | `R823` |
| it reached the heap limit | `R823` |
| its answer ran past 256 MiB, which the server does not read | `R823` |
| it died: a stack overflow, an abort, a kill by the operating system | `R824`, saying how it ended and quoting the end of its stderr |
| it exited cleanly but wrote something that is not one response to this request | `R824` |
| no worker started: the server's binary was replaced or cannot be read, or the operating system refused the start | `R824`, saying which (restart the server after a replaced binary) |

None of these is a verdict on the source, and none is an acceptance. A worker
that dies or runs late is a refusal, and nothing it wrote is used, not even a
whole answer it wrote before it died. `I001`, and `R824` from a worker that
died, are failures of the compiler or the host: rewrite the construct and try
again, and report the input. `R824` with no worker started is not about the
input. `R823` means the request needed more time or memory than the operator
allows, or that the operating system held back its worker's start past the
time limit (below). A panic in a method the server answers itself is a JSON-RPC internal
error (`-32603`).

```json
{
  "schema_version": 2,
  "status": "error",
  "command": "check",
  "diagnostics": [
    {
      "severity": "error",
      "code": "I001",
      "title": "Internal compiler invariant violation",
      "message": "`sigil_check` stopped on an internal error and reached no verdict on this request: <the panic's text>. The server is still running.",
      "hint": "This is a compiler bug: ...",
      "doc_url": "sigil://errors/I001",
      "location": null
    }
  ],
  "data": {
    "timing": { "check_ms": 3, "modules_seen": 0, "sigs_built": 0, "partial": true }
  }
}
```

```json
{
  "schema_version": 2,
  "status": "error",
  "command": "forge",
  "diagnostics": [
    {
      "severity": "error",
      "code": "R823",
      "title": "Request stopped by the server at a limit",
      "message": "`sigil_forge` was stopped by the server before it reached a verdict on this request: it ran past the server's time limit of 120 s. Nothing was checked or run to completion. The server is still running.",
      "hint": "The server ran this request in a worker process and stopped it at one of its limits ...",
      "doc_url": "sigil://errors/R823",
      "location": null
    }
  ],
  "data": {
    "timing": { "check_ms": 120004, "modules_seen": 0, "sigs_built": 0, "partial": true }
  }
}
```

Recursion is still bounded where it happens, so a deep program gets a
diagnostic rather than a dead worker: the lexer does not recurse, the parser
runs its descent on a stack of its own, and a worker gives the passes that
follow 64 MiB, under the parser's nesting cap (`S007`).

To see the containment from outside, with a release binary and no planted
fault: while a slow request runs (60 nested `while b { }`, say), find its
worker with `pgrep -f -- --sigil-mcp-worker` and send it `kill -9`. The request
is answered with `R824` naming the signal, and the next one is answered. A
`kill -STOP` leaves the worker stopped until the time limit, which answers
`R823`. (A `kill -SEGV` from outside is swallowed once by Rust's stack-overflow
handler, so the worker runs on until the time limit too.)

Not contained, stated so nobody assumes it:

- **A worker is an availability boundary, not a sandbox.** It runs as the same
  user as the server, with the same environment and working directory, and the
  operating system confines it no further. What keeps a tool away from the
  host is still the wasm sandbox and the grants the operator's policy allows
  the request.
- **The heap limit counts what Rust's allocator hands out.** It does not count
  memory mapped directly (wasmtime's linear memories, which the runtime bounds
  with its own store limits, and its compiled code), thread stacks, the
  allocator's own overhead, or what a C library allocates for itself (Z3's
  heap, in a solver build). The time limit still ends a worker that grows
  there, but does not bound how far it grows first. A platform address-space
  limit is not used: it would refuse the address space wasmtime reserves for
  every tool it runs, macOS does not enforce one, and Windows has none.
- **Requests the server answers itself** (`initialize`, `tools/list`,
  `sigil_lookup_error`) run in the server's own process. None of them parses,
  checks, compiles or runs a program.
- **One request at a time.** The server answers requests in order, so a
  request that runs to its time limit delays the ones queued behind it: by at
  most that limit, plus the operating system's start of its worker (next
  item), when it went to a worker. A `sigil_lookup_error` call runs in the
  server, outside every limit, and only the 8 MiB frame bounds it: an
  8,388,000-character code took 12.6 s on a release build (35.4 s a million
  characters on a debug build), and a check queued behind it with a 1 s
  limit was answered at 12.67 s.
- **The operating system's start of a worker is not under the limit.** The
  server can enforce the limit only once the operating system has started the
  worker; on macOS the first launches of a freshly built binary can wait tens
  of seconds for the system's code assessment. Such a request is still refused
  (`R823`), as soon as the start ends past the limit.
- **What a forge did before it was stopped stays done.** `R823` and `R824` say
  that no verdict was reached; they do not undo the tool's effects. A forge
  with write grants that is stopped or killed mid-run may leave a file it was
  writing cut short.
- **A replaced binary is caught by its file identity.** The server compares
  the binary's device, inode, size and modification time (no inode on Windows)
  with what they were at start-up. Not caught: a file replaced between that
  check and the worker's start; a file rewritten in place, which keeps its
  device and inode, at the same size and with its modification time set back
  (a review wrote a script over the binary that way, and the server ran it as
  its worker); on Windows, a
  replacement with the same size and modification time; and a replacement
  between the server's own start and the moment it reads that identity, which
  then becomes the identity every worker is held to. The identity covers only
  the executable: a shared library it loads (libz3, in a solver build),
  replaced in place, would be loaded by the next worker. Each of these needs
  write access to the binary or the library.
- **Nothing carries over between requests.** Each request starts a fresh
  worker, so whatever a compile keeps in memory (the solver's caches) is gone
  by the next one.
- **`sigil-serve` does not use workers.** It compiles only the tools its
  operator configures, once, at start-up; it takes no source from requests.

## Protocol

Newline-delimited JSON-RPC 2.0 over stdin/stdout, per the MCP stdio transport.
Methods implemented: `initialize`, `tools/list`, `tools/call`, `shutdown`.
`notifications/initialized` and other notifications are accepted silently.

See `crates/sigil-mcp/tests/protocol.rs` for a worked client-side example
(spawn binary, send requests, parse responses).

## See also

- [`docs/ERROR-CODES.md`](ERROR-CODES.md) — the canonical catalog of every
  diagnostic code an agent will encounter.
- [`lang-ref.md`](../lang-ref.md) — the Sigil language reference, useful as
  a system-prompt addition for agents generating tools.
- [`ATTACK-MATRIX.md`](../ATTACK-MATRIX.md) — what the verifier protects
  against; helpful context for understanding why diagnostics matter.
