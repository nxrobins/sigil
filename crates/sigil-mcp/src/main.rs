//! Sigil MCP server — exposes the Sigil compiler and runtime as Model
//! Context Protocol tools so an LLM agent can drive the compile-feedback
//! loop directly.
//!
//! Architecture: agent-driven loop. The server exposes verification
//! primitives (compile, execute, look up an error code) and the calling
//! agent harness (Claude Code, Claude Desktop, etc.) runs the iteration
//! loop in its own context. The server has no LLM access of its own.
//!
//! Transport: newline-delimited JSON-RPC 2.0 over stdin/stdout, per the
//! MCP stdio transport. Each request is one line of JSON, response is one
//! line of JSON. No Content-Length headers (that's LSP, not MCP).
//!
//! Tools:
//!   - `sigil_check(source)`           compile-only, returns diagnostics
//!   - `sigil_forge(source, ...)`      compile + ephemeral execution
//!   - `sigil_lookup_error(code)`      registry entry for a code
//!   - `sigil_inspect_uses(source)`    parsed `use` decls per module (for
//!     parse-aware verification — used by the bench's stdlib-usage check)
//!
//! Ordinary MCP: every `tools/call` but a call of `sigil_lookup_error` runs in a
//! worker, a second copy of this binary started for the one request and held
//! to a time limit and a heap budget (`worker`); the server reads the worker's
//! answer and answers everything else itself. A worker that dies or runs past
//! a limit costs its own request an error envelope, and the requests queued
//! behind it wait for it: at most the time limit, plus the operating system's
//! start of the worker. A call the server answers itself is outside every
//! limit, bounded only by the 8 MiB frame (`sigil_lookup_error` took 12.6 s
//! on a release build for an 8,388,000-character code).
//!
//! Required mode exposes only an installed Public tool. Its separately
//! pinned worker verifies and runs the signed program with no grants.
//! Ordinary MCP policy and worker settings cannot be carried into that mode.

// The one exception is the worker's counting allocator, which cannot be
// written without `unsafe` (`heap_budget`).
#![deny(unsafe_code)]

mod ceiling;
#[allow(unsafe_code)]
mod heap_budget;
#[cfg(all(
    feature = "functional-pilot",
    any(target_os = "linux", target_os = "macos")
))]
mod required;
mod worker;

use std::io::{self, BufRead, Read, Write};
use std::path::PathBuf;
use std::process::ExitCode;
use std::time::Instant;

use anyhow::{Context, Result};
use serde::{Deserialize, Serialize};
use serde_json::{Value, json};
use sigil_compiler::diagnostics::{Diagnostic, codes, json as diag_json, registry};
use sigil_compiler::source::SourceFile;
use sigil_compiler::span::SourceId;
use sigil_compiler::{
    CompileLimits, CompileOptions, CompilerContext, compile_named_module_with_context,
    compile_tool_with_limits_and_context, name_resolution, parser,
};
use sigil_runtime::{HttpMethod, IoGrants, NetGrant, execute_ephemeral};

const PROTOCOL_VERSION: &str = "2024-11-05";
const SERVER_NAME: &str = "sigil-mcp";
const SERVER_VERSION: &str = env!("CARGO_PKG_VERSION");

/// Every allocation in this process is counted, so a worker can be held to
/// its heap budget. The server never arms the budget.
#[global_allocator]
static ALLOCATOR: heap_budget::Counted = heap_budget::Counted;

// ── JSON-RPC envelope types ────────────────────────────────────────────────

/// One JSON-RPC request. It serializes as well, because a worker receives the
/// request the server parsed, field for field.
#[derive(Debug, Deserialize, Serialize)]
struct Request {
    #[serde(default)]
    id: Option<Value>,
    method: String,
    #[serde(default)]
    params: Value,
}

#[derive(Debug, Serialize)]
struct Response {
    jsonrpc: &'static str,
    id: Value,
    #[serde(skip_serializing_if = "Option::is_none")]
    result: Option<Value>,
    #[serde(skip_serializing_if = "Option::is_none")]
    error: Option<RpcError>,
}

#[derive(Debug, Serialize)]
struct RpcError {
    code: i32,
    message: String,
    #[serde(skip_serializing_if = "Option::is_none")]
    data: Option<Value>,
}

impl RpcError {
    fn method_not_found(method: &str) -> Self {
        Self {
            code: -32601,
            message: format!("method not found: {method}"),
            data: None,
        }
    }

    fn invalid_params(message: impl Into<String>) -> Self {
        Self {
            code: -32602,
            message: message.into(),
            data: None,
        }
    }

    fn internal_error(message: impl Into<String>) -> Self {
        Self {
            code: -32603,
            message: message.into(),
            data: None,
        }
    }
}

fn ok_response(id: Value, result: Value) -> Response {
    Response {
        jsonrpc: "2.0",
        id,
        result: Some(result),
        error: None,
    }
}

fn error_response(id: Value, error: RpcError) -> Response {
    Response {
        jsonrpc: "2.0",
        id,
        result: None,
        error: Some(error),
    }
}

// ── Request framing ─────────────────────────────────────────────────────────

/// Maximum size of a single newline-delimited JSON-RPC frame the server will
/// buffer. `stdin.lines()` grows a `String` for a whole line with no bound, so
/// a huge single-line request could exhaust memory BEFORE any of SIGIL's
/// downstream caps (the 5 MiB source cap) ever apply (finding P2). 8 MiB leaves
/// headroom above the 5 MiB source cap plus JSON/escaping overhead while still
/// bounding worst-case per-request memory.
const MAX_FRAME_BYTES: usize = 8 * 1024 * 1024;

/// One newline-delimited request frame, or a terminal/oversize signal.
enum Frame {
    /// A complete line within the size cap (newline stripped).
    Line(Vec<u8>),
    /// The line exceeded `MAX_FRAME_BYTES`; the stream has been resynchronised
    /// past it so the server can keep handling subsequent requests.
    TooLarge,
    /// End of input.
    Eof,
}

/// Read one newline-delimited frame, enforcing a maximum byte size. Reads at
/// most `max + 1` bytes looking for the newline: if none is found within that
/// window the frame is oversized, so the rest of the line is drained in bounded
/// chunks and `Frame::TooLarge` is returned — memory never grows past the cap.
fn read_frame<R: BufRead>(reader: &mut R, max: usize) -> io::Result<Frame> {
    let mut buf = Vec::new();
    let read = reader
        .by_ref()
        .take(max as u64 + 1)
        .read_until(b'\n', &mut buf)?;
    if read == 0 {
        return Ok(Frame::Eof);
    }
    if buf.last() == Some(&b'\n') {
        buf.pop();
        return Ok(Frame::Line(buf));
    }
    // No trailing newline. If we stopped at or below the cap, we hit EOF — this
    // is a complete final line. If we read the full max+1 bytes without a
    // newline, the line is oversized: drain the remainder so the next read
    // starts clean and never buffer the rest.
    if buf.len() <= max {
        return Ok(Frame::Line(buf));
    }
    drain_to_newline(reader)?;
    Ok(Frame::TooLarge)
}

/// Consume bytes up to and including the next newline (or EOF), in bounded
/// chunks so a pathologically long line cannot balloon memory while draining.
fn drain_to_newline<R: BufRead>(reader: &mut R) -> io::Result<()> {
    let mut scratch = Vec::new();
    loop {
        scratch.clear();
        let read = reader
            .by_ref()
            .take(64 * 1024)
            .read_until(b'\n', &mut scratch)?;
        if read == 0 || scratch.last() == Some(&b'\n') {
            return Ok(());
        }
    }
}

// ── Server entry point ─────────────────────────────────────────────────────

// Reserve the entire namespace before either ordinary startup or the
// private worker entry. Neither may consume a malformed pilot invocation.
fn pilot_start(args: &[std::ffi::OsString]) -> Option<ExitCode> {
    if !args.iter().any(|arg| {
        let text = arg.as_encoded_bytes();
        text.starts_with(b"--require-functional") || text.starts_with(b"--provision-functional")
    }) {
        return None;
    }
    #[cfg(all(
        feature = "functional-pilot",
        any(target_os = "linux", target_os = "macos")
    ))]
    if let [mode, path] = args
        && mode == "--require-functional-pilot"
    {
        return Some(match required::serve(path.as_ref()) {
            Ok(()) => ExitCode::SUCCESS,
            Err(error) => {
                eprintln!("sigil-mcp: {error}");
                ExitCode::FAILURE
            }
        });
    }
    eprintln!("sigil-mcp: unsupported functional pilot");
    Some(ExitCode::FAILURE)
}

fn main() -> ExitCode {
    let args: Vec<_> = std::env::args_os().skip(1).collect();
    if let Some(status) = pilot_start(&args) {
        return status;
    }
    let mut args = args.into_iter();
    let first = args.next();
    if first.as_deref() == Some(std::ffi::OsStr::new(worker::WORKER_FLAG)) {
        return worker::serve_one(args);
    }

    // Failure direction: a limit that cannot be read, or a binary that cannot
    // find itself to start workers, REFUSES to start the server. Serving
    // without workers would put every compile back in this process.
    let workers = match worker::Limits::from_env().and_then(worker::Workers::of_this_binary) {
        Ok(workers) => workers,
        Err(why) => {
            eprintln!("sigil-mcp: refusing to start: {why}");
            return ExitCode::from(2);
        }
    };
    // Failure direction: a grant policy that cannot be honoured REFUSES to start
    // the server (`ceiling::Policy::from_env`). With nothing set the server
    // starts CLOSED: it grants nothing, and its first line on stderr says so.
    let policy = match ceiling::Policy::from_env(workers.program()) {
        Ok(policy) => policy,
        Err(why) => {
            eprintln!("sigil-mcp: refusing to start: {why}");
            return ExitCode::from(2);
        }
    };
    eprintln!("sigil-mcp: {}", policy.describe());
    // The embedding chooses declarations once. RPC arguments never select a
    // provider profile or turn declarations into execution approval.
    let compiler_context = CompilerContext::default();
    let stdin = io::stdin();
    let stdout = io::stdout();
    let served = serve(&mut stdin.lock(), &mut stdout.lock(), &|request| {
        route(request, &compiler_context, &workers, &policy)
    });
    match served {
        Ok(()) => ExitCode::SUCCESS,
        Err(error) => {
            eprintln!("sigil-mcp: {error:#}");
            ExitCode::FAILURE
        }
    }
}

/// Answer `request` where [`route_of`] sends it.
fn route(
    request: &Request,
    context: &CompilerContext,
    workers: &worker::Workers,
    policy: &ceiling::Policy,
) -> Result<Value, RpcError> {
    match route_of(request) {
        Route::Server => dispatch(request, context, policy),
        Route::Worker(tool) => workers.answer(request, &tool, policy_for(&tool, policy)),
    }
}

/// The tool that runs a program under grants: the one whose worker needs the operator's policy.
const FORGE_TOOL: &str = "sigil_forge";

/// The policy the worker of a call of `tool` is handed: the operator's for a forge, and a
/// closed one for every other call.
///
/// Failure direction: CLOSED. A worker that only checks or inspects a program never holds the
/// operator's secrets, and a call the server read as another tool while its worker read it as
/// a forge (a difference between two parses, as in F3's B1) is granted nothing.
fn policy_for<'a>(tool: &str, policy: &'a ceiling::Policy) -> &'a ceiling::Policy {
    static CLOSED: ceiling::Policy = ceiling::Policy::Closed;
    if tool == FORGE_TOOL { policy } else { &CLOSED }
}

/// Where a request is answered.
#[derive(Debug, PartialEq, Eq)]
enum Route {
    /// By the server itself.
    Server,
    /// By a worker; the name is the tool the call names, for its envelope.
    Worker(String),
}

/// Every `tools/call` goes to a worker unless the server's own parse of it
/// (the one that answers it, [`tools_call_params`]) names a tool on
/// [`worker::IN_SERVER_TOOLS`]. A call whose tool cannot be read goes to a
/// worker too, where it is refused as the server would refuse it. Any other
/// method is answered here.
///
/// Failure direction: the default is the WORKER. Until F3's first review the
/// server picked the worker by reading `params.name`, which an array of params
/// does not have, while the dispatcher read the same array as a call: a call
/// spelled `["sigil_check", {...}]` was compiled in the server, where a stack
/// overflow ended it and nothing bounded its time (B1). Routing now reads the
/// call exactly as answering it does, and a call the server is not sure of is
/// not answered here.
fn route_of(request: &Request) -> Route {
    if request.method != "tools/call" {
        return Route::Server;
    }
    match called_tool(request) {
        Some(tool) if worker::IN_SERVER_TOOLS.contains(&tool.as_str()) => Route::Server,
        Some(tool) => Route::Worker(tool),
        None => Route::Worker("tools/call".to_owned()),
    }
}

/// The request loop: one frame in, one response out, until end of input.
/// `handler` answers a parsed request; `main` passes `dispatch`, and the tests
/// pass handlers that fail on purpose. Every handler call goes through
/// [`answer`], so nothing a handler does to itself ends the loop.
fn serve<R, W, H>(reader: &mut R, out: &mut W, handler: &H) -> Result<()>
where
    R: BufRead,
    W: Write,
    H: Fn(&Request) -> Result<Value, RpcError> + Sync,
{
    loop {
        let bytes = match read_frame(reader, MAX_FRAME_BYTES).context("read stdin frame")? {
            Frame::Eof => break,
            Frame::TooLarge => {
                // Reject before parsing — the oversized bytes were never fully
                // buffered. Keep serving subsequent requests.
                let err_response = error_response(
                    Value::Null,
                    RpcError {
                        code: -32700,
                        message: format!(
                            "request frame exceeds maximum size of {MAX_FRAME_BYTES} bytes"
                        ),
                        data: None,
                    },
                );
                write_response(out, &err_response)?;
                continue;
            }
            Frame::Line(bytes) => bytes,
        };
        let line = match String::from_utf8(bytes) {
            Ok(line) => line,
            Err(_) => {
                let err_response = error_response(
                    Value::Null,
                    RpcError {
                        code: -32700,
                        message: "request frame is not valid UTF-8".to_string(),
                        data: None,
                    },
                );
                write_response(out, &err_response)?;
                continue;
            }
        };
        let trimmed = line.trim();
        if trimmed.is_empty() {
            continue;
        }

        let request: Request = match serde_json::from_str(trimmed) {
            Ok(req) => req,
            Err(e) => {
                // Malformed JSON — emit a parse error and keep running.
                let err_response = error_response(
                    Value::Null,
                    RpcError {
                        code: -32700,
                        message: format!("parse error: {e}"),
                        data: None,
                    },
                );
                write_response(out, &err_response)?;
                continue;
            }
        };

        // Notifications (no `id`) per JSON-RPC 2.0 do not get a response.
        let id = match request.id.clone() {
            Some(id) => id,
            None => {
                // Acknowledge `notifications/initialized` silently;
                // ignore other notifications.
                continue;
            }
        };

        let response = answer(&request, id, handler);
        write_response(out, &response)?;
    }

    Ok(())
}

// ── Request isolation ───────────────────────────────────────────────────────

/// The stack of the thread that answers one request, in bytes.
///
/// The compiler's passes recurse on the syntax tree, which the parser caps at
/// 128 nesting levels. The parser and the type checker provision their own
/// stacks (the checker's since SO-1, car C7); the passes after the checker run
/// on the thread that called them, this one. Measured on the debug build at the
/// deepest legal nesting (2026-11-11, KB = 1,024 bytes): the costliest shape,
/// nested method calls in the type checker, fits 6,656 KB and overflows
/// 6,144 KB; five shapes overflow a default 2,048 KB Rust thread. 64 MiB is
/// nine times the measured need, and the pages are committed only as they are
/// touched.
const REQUEST_STACK_BYTES: usize = 64 * 1024 * 1024;

/// What became of the work [`isolate`] ran.
enum Isolated<T> {
    /// It returned this.
    Returned(T),
    /// It panicked, with this message.
    Panicked(String),
    /// The OS would not start a thread for it.
    NotStarted(io::Error),
}

/// Run `work` on its own thread, with its own stack, and report how it ended.
/// A panic stops at the thread boundary: `join` hands the payload back instead
/// of unwinding into the caller.
fn isolate<T: Send>(work: impl FnOnce() -> T + Send) -> Isolated<T> {
    std::thread::scope(|scope| {
        let worker = std::thread::Builder::new()
            .name("sigil-mcp-request".to_owned())
            .stack_size(REQUEST_STACK_BYTES)
            .spawn_scoped(scope, work);
        match worker {
            Err(error) => Isolated::NotStarted(error),
            Ok(worker) => match worker.join() {
                Ok(value) => Isolated::Returned(value),
                Err(payload) => Isolated::Panicked(panic_text(payload.as_ref())),
            },
        }
    })
}

/// The message a panic carried: `panic!` payloads are a `&str` or a `String`.
fn panic_text(payload: &(dyn std::any::Any + Send)) -> String {
    if let Some(text) = payload.downcast_ref::<&str>() {
        (*text).to_owned()
    } else if let Some(text) = payload.downcast_ref::<String>() {
        text.clone()
    } else {
        "a panic that carried no message".to_owned()
    }
}

/// Answer one request, whatever its handler does.
///
/// Until 2026-11-11 the handler ran on the server's main thread, so one panic
/// in the compiler ended the server and every later request with it: a 22-byte
/// source did (IR-01, audit 2026-11-10). The handler now runs under
/// [`isolate`].
///
/// Failure direction: a request whose handler panics is ANSWERED WITH AN
/// ERROR. It gets no partial result and no silence, and the loop goes on to
/// the next request. A panicking tool call is answered in the tools' own
/// envelope (status `error`, one I001 diagnostic, `isError: true`), so an
/// agent loop reads it like any other refusal; any other method gets a
/// JSON-RPC internal error.
///
/// The server answers this way the requests it handles itself, and a worker
/// answers its one request this way too, so a panicking compile is I001 in
/// either. What a thread boundary cannot contain (a stack overflow, an abort,
/// a kill, a handler that never returns) is contained by the process boundary
/// around a worker instead: the server sends every `tools/call` to one but a
/// call of a tool it answers itself ([`route_of`], [`worker::Workers::answer`]).
/// A request answered here still runs here, and a stack overflow or an
/// endless loop in it would still end or block the server; none of them
/// parses, checks, compiles or runs a program.
fn answer<H>(request: &Request, id: Value, handler: &H) -> Response
where
    H: Fn(&Request) -> Result<Value, RpcError> + Sync,
{
    let start = Instant::now();
    match isolate(|| handler(request)) {
        Isolated::Returned(Ok(result)) => ok_response(id, result),
        Isolated::Returned(Err(error)) => error_response(id, error),
        Isolated::Panicked(text) => match called_tool(request) {
            Some(tool) => ok_response(id, internal_failure_result(&tool, &text, start)),
            None => error_response(
                id,
                RpcError::internal_error(format!(
                    "`{}` stopped on an internal error: {text}. The server is still running.",
                    request.method
                )),
            ),
        },
        Isolated::NotStarted(error) => error_response(
            id,
            RpcError::internal_error(format!(
                "the server could not start a thread to answer `{}`: {error}",
                request.method
            )),
        ),
    }
}

/// The tool a `tools/call` request names, if it is one and names one, read by
/// the parse that answers it ([`tools_call_params`]), whatever form the params
/// take.
fn called_tool(request: &Request) -> Option<String> {
    if request.method != "tools/call" {
        return None;
    }
    tools_call_params(&request.params)
        .ok()
        .map(|call| call.name)
}

/// The `tools/call` result for a tool whose handler panicked: the tools'
/// error envelope, carrying one I001 with the registry's title and hint.
fn internal_failure_result(tool: &str, panic_text: &str, start: Instant) -> Value {
    failure_result(
        tool,
        codes::I001,
        format!(
            "`{tool}` stopped on an internal error and reached no verdict on this request: {panic_text}. The server is still running."
        ),
        start,
    )
}

/// The `tools/call` result for a tool call that reached no verdict: the
/// tools' error envelope, carrying one `code` diagnostic with the registry's
/// title and hint and this `message`, and `isError: true`.
fn failure_result(
    tool: &str,
    code: codes::DiagnosticCode,
    message: String,
    start: Instant,
) -> Value {
    let command = match tool {
        "sigil_check" => "check",
        "sigil_forge" => "forge",
        "sigil_inspect_uses" => "inspect_uses",
        "sigil_lookup_error" => "lookup_error",
        other => other,
    };
    let entry = registry::lookup(code);
    let envelope = json!({
        "schema_version": 2,
        "status": "error",
        "command": command,
        "diagnostics": [{
            "severity": "error",
            "code": code.as_str(),
            "title": entry.map(|e| e.title),
            "message": message,
            "hint": entry.map(|e| e.default_hint),
            "doc_url": format!("sigil://errors/{}", code.as_str()),
            "location": null,
        }],
        "data": {
            "timing": {
                "check_ms": start.elapsed().as_millis() as u64,
                "modules_seen": 0,
                "sigs_built": 0,
                "partial": true,
            }
        }
    });
    let text = serde_json::to_string_pretty(&envelope).unwrap_or_else(|_| envelope.to_string());
    json!({
        "content": [
            { "type": "text", "text": text }
        ],
        "isError": true
    })
}

fn write_response(out: &mut impl Write, response: &Response) -> Result<()> {
    let json = serde_json::to_string(response).context("serialize response")?;
    writeln!(out, "{json}").context("write response")?;
    out.flush().context("flush stdout")?;
    Ok(())
}

// ── Method dispatch ────────────────────────────────────────────────────────

fn dispatch(
    request: &Request,
    context: &CompilerContext,
    policy: &ceiling::Policy,
) -> Result<Value, RpcError> {
    match request.method.as_str() {
        "initialize" => Ok(handle_initialize()),
        "tools/list" => Ok(handle_tools_list()),
        "tools/call" => handle_tools_call(&request.params, context, policy),
        // `shutdown` and `exit` are LSP-style; MCP closes the stdio stream
        // when the client disconnects, but we accept the methods for
        // forward compatibility.
        "shutdown" => Ok(Value::Null),
        "exit" => std::process::exit(0),
        other => Err(RpcError::method_not_found(other)),
    }
}

fn handle_initialize() -> Value {
    json!({
        "protocolVersion": PROTOCOL_VERSION,
        "capabilities": {
            "tools": {}
        },
        "serverInfo": {
            "name": SERVER_NAME,
            "version": SERVER_VERSION
        }
    })
}

fn handle_tools_list() -> Value {
    json!({
        "tools": [
            {
                "name": "sigil_check",
                "description": "Compile a Sigil source string and return a structured JSON diagnostic envelope. On success, `status` is `\"ok\"` and `data` carries compilation metadata. On failure, `status` is `\"error\"` and `diagnostics` is a non-empty array of structured errors with stable codes (T060, R001, etc.), titles, and fix recipes. Use this in a loop to drive iterative source generation.",
                "inputSchema": {
                    "type": "object",
                    "properties": {
                        "source": {
                            "type": "string",
                            "description": "Sigil source code, including the `module <name>;` declaration."
                        },
                        "host_profile": {
                            "type": "string",
                            "description": "Optional declared host profile to compile against: `ephemeral` is the built-in host this server runs tools under (its host operations are Internal-occurrence). Absent means the server's context."
                        }
                    },
                    "required": ["source"]
                }
            },
            {
                "name": "sigil_forge",
                "description": "Compile a Sigil tool module and execute it once in an ephemeral Wasmtime sandbox. The source must export `pub fn tool_main(input_ptr: i64, input_len: i64) -> i64`. Returns the same envelope shape as `sigil_check` but on success `data` includes `output_text` / `output_bytes` / `fuel_consumed`. A tool reaches the network, the filesystem, a key-value store, the clock, entropy or a secret only under a grant (see `grants`); without one the host call returns 403. What a request may be granted is the server operator's decision, not the caller's: by default the server grants nothing, and a request that carries grants is refused whole with R825 before the tool runs. Under an operator's grant ceiling a request is granted as asked when every entry is within the ceiling, and refused whole (R825) when one is not; the refusal names the entry and what the ceiling allows.",
                "inputSchema": {
                    "type": "object",
                    "properties": {
                        "source": {
                            "type": "string",
                            "description": "Sigil tool source. Must export `pub fn tool_main(input_ptr: i64, input_len: i64) -> i64`."
                        },
                        "host_profile": {
                            "type": "string",
                            "description": "Optional declared host profile to compile against: `ephemeral` is the built-in host this server runs tools under (its host operations are Internal-occurrence). Absent means the server's context."
                        },
                        "input": {
                            "type": "string",
                            "description": "Input bytes passed to the tool's input_ptr/input_len. Defaults to empty.",
                            "default": ""
                        },
                        "fuel": {
                            "type": "integer",
                            "description": "Fuel budget for ephemeral execution. Defaults to 100000, or to the operator's maximum where that is lower. Fuel asked for over the operator's maximum is refused (R825), not cut to it.",
                            "minimum": 1
                        },
                        "grants": {
                            "type": "object",
                            "description": "Optional I/O grants, held to the server operator's policy (see the tool's description): refused whole with R825 when the policy does not allow one of them, and with R808 when an entry is malformed in itself.",
                            "properties": {
                                "fs": {
                                    "type": "array",
                                    "items": { "type": "string" },
                                    "description": "Directories the tool may read under. Each must resolve to an existing directory."
                                },
                                "fs_write": {
                                    "type": "array",
                                    "items": { "type": "string" },
                                    "description": "Directories the tool may write under. Each must resolve to an existing directory."
                                },
                                "net": {
                                    "type": "array",
                                    "items": { "type": "string" },
                                    "description": "Host patterns the tool may HTTP GET/POST, in lower case: an exact host (`api.github.com`), `*.example.com` (that domain and every host under it), or `*` (every host)."
                                },
                                "kv": {
                                    "type": "array",
                                    "items": { "type": "string" },
                                    "description": "Key-value namespaces the tool may read. Under an operator's grant ceiling, the NAMESPACE alone (the operator holds its directory); on a server that grants whatever a request asks for, `NAMESPACE=DIR`."
                                },
                                "kv_write": {
                                    "type": "array",
                                    "items": { "type": "string" },
                                    "description": "Key-value namespaces the tool may write, in the form `kv` takes."
                                },
                                "time": {
                                    "type": "array",
                                    "items": { "type": "string", "enum": ["wall"] },
                                    "description": "`wall` grants the wall clock."
                                },
                                "random": {
                                    "type": "array",
                                    "items": { "type": "string", "enum": ["secure"] },
                                    "description": "`secure` grants secure random bytes."
                                },
                                "secret": {
                                    "type": "array",
                                    "items": { "type": "string" },
                                    "description": "Secrets the host substitutes for `{{secret:NAME}}` in a request the tool sends. Under an operator's grant ceiling, the NAME alone: the operator holds the value, and an entry that carries one is refused. On a server that grants whatever a request asks for, `NAME=VALUE`."
                                }
                            },
                            "additionalProperties": false
                        }
                    },
                    "required": ["source"]
                }
            },
            {
                "name": "sigil_lookup_error",
                "description": "Look up a Sigil diagnostic code (e.g. `T060`, `R001`, `O001`) in the central registry and return its title, default fix recipe (`hint`), category, and `doc_url`. Use this when a `sigil_check` / `sigil_forge` diagnostic carries a code you want more context on without re-prompting the user.",
                "inputSchema": {
                    "type": "object",
                    "properties": {
                        "code": {
                            "type": "string",
                            "description": "A Sigil diagnostic code, e.g. `T060`."
                        }
                    },
                    "required": ["code"]
                }
            },
            {
                "name": "sigil_inspect_uses",
                "description": "Parse a Sigil source and return the resolved `use` declarations per module. Returns `{ modules: { <module_name>: [<imported_module_name>, ...] } }`. Used by the bench harness's parse-aware stdlib-usage verifier (Phase 5a-1.5 / I10) — comments and string literals containing `use sigil::...;` are correctly excluded; only real declarations parsed by the compiler appear.",
                "inputSchema": {
                    "type": "object",
                    "properties": {
                        "source": {
                            "type": "string",
                            "description": "Sigil source code, including module declarations."
                        }
                    },
                    "required": ["source"]
                }
            }
        ]
    })
}

#[derive(Debug, Deserialize)]
struct ToolsCallParams {
    name: String,
    #[serde(default)]
    arguments: Value,
}

/// The one parse of a `tools/call`'s params: the dispatcher answers the call
/// it gives, routing and the worker's planted faults read the tool from it.
/// Serde takes the params as an object (`{"name", "arguments"}`) or as an
/// array (`[name, arguments]`), so every reader must take both: hence one
/// function.
fn tools_call_params(params: &Value) -> Result<ToolsCallParams, RpcError> {
    serde_json::from_value(params.clone())
        .map_err(|e| RpcError::invalid_params(format!("tools/call params: {e}")))
}

fn handle_tools_call(
    params: &Value,
    context: &CompilerContext,
    policy: &ceiling::Policy,
) -> Result<Value, RpcError> {
    let call = tools_call_params(params)?;

    let result_text = match call.name.as_str() {
        "sigil_check" => tool_sigil_check(&call.arguments, context)?,
        FORGE_TOOL => tool_sigil_forge(&call.arguments, context, policy)?,
        "sigil_lookup_error" => tool_sigil_lookup_error(&call.arguments)?,
        "sigil_inspect_uses" => tool_sigil_inspect_uses(&call.arguments)?,
        other => {
            return Err(RpcError::invalid_params(format!("unknown tool: {other}")));
        }
    };

    Ok(json!({
        "content": [
            { "type": "text", "text": result_text }
        ],
        "isError": false
    }))
}

// ── Tool implementations ───────────────────────────────────────────────────

#[derive(Debug, Deserialize)]
struct CheckArgs {
    source: String,
    /// Name of the declared host profile to compile against (`"ephemeral"` for the built-in
    /// host); absent means the server's context.
    #[serde(default)]
    host_profile: Option<String>,
}

fn tool_sigil_check(args: &Value, context: &CompilerContext) -> Result<String, RpcError> {
    let args: CheckArgs = serde_json::from_value(args.clone())
        .map_err(|e| RpcError::invalid_params(format!("sigil_check args: {e}")))?;
    let bound_context;
    let context = match args.host_profile.as_deref() {
        Some(name) => {
            bound_context = CompilerContext::with_host_profile(
                sigil_runtime::host_profile_by_name(name).ok_or_else(|| {
                    RpcError::invalid_params(format!(
                        "unknown host_profile `{name}` (the built-in host is `ephemeral`)"
                    ))
                })?,
            );
            &bound_context
        }
        None => context,
    };
    let source_name = "<mcp>".to_owned();

    // P2: apply the same 64 KB tool-source cap `sigil_forge` enforces, before
    // running the full compile pipeline on untrusted source.
    if let Some(env) = oversized_source_error(&args.source, "check", &source_name) {
        return serialize_envelope(env);
    }

    // Phase 5a-1.5: per-call timing on every compile-tool envelope
    // (success AND error). Lets bench operators distinguish "compiler
    // slow" from "LLM slow" without strace.
    let start = Instant::now();

    // A module that exports `tool_main` is a tool, and `sigil_check` is what an
    // agent runs before `sigil_forge`: the entry must be one the forge can
    // call. The rule is the compiler's one function for it,
    // `tool_entry_capabilities` — the function `compile_tool` refuses an entry
    // with, and the one single-file `sigil check` calls — so this check passes
    // exactly the entries `sigil_forge` would run, and whatever that function
    // comes to refuse is refused here without a second copy of the rule.
    //
    // Failure direction: an entry the forge refuses FAILS the check (S002).
    // Until 2026-11-11 `sigil_check` applied no entry rule and answered `ok`
    // for a tool every host refuses, so the agent met the refusal one call
    // later, from `sigil_forge`.
    let checked = compile_named_module_with_context(
        source_name.clone(),
        args.source.clone(),
        CompileOptions::default(),
        context,
    )
    .map_err(sigil_compiler::CompileError::into_diagnostics)
    .and_then(
        |compilation| match sigil_compiler::tool_entry_capabilities(&compilation) {
            Ok(entry_caps) => Ok((compilation, entry_caps)),
            Err(diagnostic) => Err(vec![diagnostic]),
        },
    );

    // On error envelopes the counters fall back to 0.
    let envelope = match checked {
        Ok((compilation, entry_caps)) => {
            let elapsed_ms = start.elapsed().as_millis() as u64;
            json!({
                "schema_version": 2,
                "status": "ok",
                "command": "check",
                "data": {
                    "source_name": compilation.source_name,
                    "primary_module": compilation.primary_module_name(),
                    "wasm_inner_bytes": compilation.wasm_inner.len(),
                    "wasm_outer_bytes": compilation.wasm_outer.as_ref().map(|w| w.len()),
                    "air_function_count": compilation.air.functions.len(),
                    "fuel_budget": compilation.fuel_budget,
                    // The capability types the entry takes after its two
                    // inputs, in order: what the host must grant to run it.
                    // `null` when the module exports no `tool_main`.
                    "entry_caps": entry_caps,
                    "timing": {
                        "check_ms": elapsed_ms,
                        "modules_seen": compilation.module_names.len(),
                        "sigs_built": compilation.air.functions.len(),
                        "partial": false,
                    }
                }
            })
        }
        Err(diagnostics) => {
            let elapsed_ms = start.elapsed().as_millis() as u64;
            let source = SourceFile::new(source_name, args.source);
            let diagnostics = diag_json::diagnostics_to_json(&diagnostics, &source);
            json!({
                "schema_version": 2,
                "status": "error",
                "command": "check",
                "diagnostics": diagnostics,
                "data": {
                    "timing": {
                        "check_ms": elapsed_ms,
                        "modules_seen": 0,
                        "sigs_built": 0,
                        "partial": true,
                    }
                }
            })
        }
    };
    serialize_envelope(envelope)
}

#[derive(Debug, Deserialize)]
struct ForgeArgs {
    source: String,
    #[serde(default)]
    host_profile: Option<String>,
    #[serde(default)]
    input: String,
    /// Absent means the default ([`default_fuel`]), or the operator's maximum
    /// where that is lower (`ceiling::Policy::fuel_for`).
    #[serde(default)]
    fuel: Option<u64>,
    #[serde(default)]
    grants: Option<GrantArgs>,
}

/// The grant descriptors of one `sigil_forge` request.
///
/// Failure direction of a key this struct does not have (`"fz": [...]`): it
/// is IGNORED, not refused. The category it was meant for keeps its empty
/// default, so the forge runs with less than the agent asked for and every
/// call in that category returns 403. That denies, and it is silent: the
/// envelope does not say a key was ignored. A descriptor that [`build_grants`]
/// drops inside a known category goes the same way; each such site says so.
#[derive(Debug, Deserialize, Default)]
struct GrantArgs {
    #[serde(default)]
    fs: Vec<String>,
    #[serde(default)]
    fs_write: Vec<String>,
    #[serde(default)]
    net: Vec<String>,
    /// Phase 5a-2: list of time grant kinds (e.g., `["wall"]`).
    /// Without these, `time_now()` returns 403.
    #[serde(default)]
    time: Vec<String>,
    /// Phase 5a-2: list of random grant kinds (e.g., `["secure"]`).
    /// Without these, `random_bytes()` returns 403.
    #[serde(default)]
    random: Vec<String>,
    /// KV read grants as `"NAMESPACE=DIR"` entries. Without one for the
    /// namespace, `kv_get()` returns 403.
    #[serde(default)]
    kv: Vec<String>,
    /// KV write grants as `"NAMESPACE=DIR"` entries — gates `kv_put()`
    /// and `kv_delete()`. Separate from read, mirroring fs/fs_write.
    #[serde(default)]
    kv_write: Vec<String>,
    /// Secret grants as `"NAME=VALUE"` entries — host-held secrets the
    /// `http_post_secret` shim substitutes for `{{secret:NAME}}`.
    #[serde(default)]
    secret: Vec<String>,
}

/// Parse a `"NAMESPACE=DIR"` kv grant descriptor: the namespace and its
/// canonical directory, or the reason the forge refuses to run.
///
/// Failure direction: a descriptor that is not `NAMESPACE=DIR` REFUSES the
/// forge (R808), in `sigil forge`'s words for the same mistake
/// (`parse_kv_grant_flag`). Until F1's review such a descriptor was dropped:
/// the forge ran without the grant and answered `ok`, which is the silent
/// drop R808's hint says does not happen. A directory that does not resolve is
/// refused by [`canonical_grant_root`].
fn parse_kv_descriptor(category: &str, entry: &str) -> Result<(String, PathBuf), String> {
    let (ns, dir) = entry
        .split_once('=')
        .ok_or_else(|| format!("grant `{category}` requires NAMESPACE=DIR, got `{entry}`"))?;
    if ns.is_empty() || dir.is_empty() {
        return Err(format!(
            "grant `{category}` requires a non-empty NAMESPACE and DIR, got `{entry}`"
        ));
    }
    Ok((ns.to_owned(), canonical_grant_root(category, dir)?))
}

/// A grant root as the agent named it, canonicalized, or the reason the forge
/// refuses to run. The rule is `sigil forge`'s, and so are the words after the
/// subject (`canonical_grant_root` in `crates/sigil-cli/src/forge.rs`, which
/// names the command-line flag where this names the grant category): a grant
/// root names an existing directory.
///
/// Failure direction: a root that does not resolve, or that resolves to a
/// file, REFUSES the forge before the tool runs. Until 2026-11-11 the raw path
/// was kept as the grant when `canonicalize` failed, so a mistyped or missing
/// root was accepted and granted nothing, and the agent learned of it only
/// from the tool's 403s (and the empty root, kept raw, once passed the
/// runtime's prefix test for every path: HB-03). A grant that silently does
/// nothing is not what the caller asked for, so it is not a grant.
fn canonical_grant_root(category: &str, root: &str) -> Result<PathBuf, String> {
    let canonical = std::fs::canonicalize(root).map_err(|error| {
        format!(
            "grant `{category}` root `{root}` does not resolve to an existing directory ({error}); a grant root must name one"
        )
    })?;
    if !canonical.is_dir() {
        return Err(format!(
            "grant `{category}` root `{root}` is not a directory; a grant root must name one"
        ));
    }
    Ok(canonical)
}

/// The I/O grants an agent asked for, or the reason the forge refuses to run:
/// a grant root that does not resolve ([`canonical_grant_root`]) or a kv
/// descriptor that is not `NAMESPACE=DIR` ([`parse_kv_descriptor`]).
fn build_grants(grant_args: &GrantArgs) -> Result<IoGrants, String> {
    let fs = grant_args
        .fs
        .iter()
        .map(|root| {
            Ok(sigil_runtime::FsGrant {
                root: canonical_grant_root("fs", root)?,
            })
        })
        .collect::<Result<Vec<_>, String>>()?;
    let fs_write = grant_args
        .fs_write
        .iter()
        .map(|root| {
            Ok(sigil_runtime::FsWriteGrant {
                root: canonical_grant_root("fs_write", root)?,
            })
        })
        .collect::<Result<Vec<_>, String>>()?;
    let kv = grant_args
        .kv
        .iter()
        .map(|entry| {
            let (namespace, root) = parse_kv_descriptor("kv", entry)?;
            Ok(sigil_runtime::KvGrant { namespace, root })
        })
        .collect::<Result<Vec<_>, String>>()?;
    let kv_write = grant_args
        .kv_write
        .iter()
        .map(|entry| {
            let (namespace, root) = parse_kv_descriptor("kv_write", entry)?;
            Ok(sigil_runtime::KvWriteGrant { namespace, root })
        })
        .collect::<Result<Vec<_>, String>>()?;
    Ok(IoGrants {
        fs,
        fs_write,
        net: grant_args
            .net
            .iter()
            .map(|host_pattern| NetGrant {
                host_pattern: host_pattern.clone(),
                methods: vec![HttpMethod::Get, HttpMethod::Post],
            })
            .collect(),
        kv,
        kv_write,
        // Failure direction: a `time` kind other than "wall" is DROPPED, not
        // refused. The forge runs without it and `time_now()` returns 403:
        // the drop denies, and the envelope does not mention it.
        time: grant_args
            .time
            .iter()
            .filter_map(|kind| match kind.as_str() {
                "wall" => Some(sigil_runtime::TimeGrant::Wall),
                _ => None,
            })
            .collect(),
        // Failure direction: a `random` kind other than "secure" is DROPPED,
        // not refused. The forge runs without it and `random_bytes()` returns
        // 403: the drop denies, and the envelope does not mention it.
        random: grant_args
            .random
            .iter()
            .filter_map(|kind| match kind.as_str() {
                "secure" => Some(sigil_runtime::RandomGrant::Secure),
                _ => None,
            })
            .collect(),
        // Z3 solver capability: fail-closed. The MCP envelope exposes no
        // grant-arg surface for Z3 yet, so MCP-launched tools get no solver
        // access (an empty `z3` denies the `z3_check` shim).
        z3: Vec::new(),
        // Secret grants as `"NAME=VALUE"` — the host-held secrets the
        // `http_post_secret` shim substitutes for `{{secret:NAME}}`.
        //
        // Failure direction: an entry with no `=`, or with an empty NAME, is
        // DROPPED, not refused. No secret is held under that name, so the
        // shim answers a request that names it with 403 and sends nothing
        // (`IoGrants::secret_value` is `None`): the drop denies, and the
        // envelope does not mention it. This is not the rule the kv
        // descriptors follow (`parse_kv_descriptor` refuses).
        secret: grant_args
            .secret
            .iter()
            .filter_map(|entry| {
                let (name, value) = entry.split_once('=')?;
                if name.is_empty() {
                    return None;
                }
                Some(sigil_runtime::SecretGrant {
                    name: name.to_owned(),
                    value: value.as_bytes().to_vec(),
                })
            })
            .collect(),
        // The MCP server grants no entry capabilities: a tool whose `tool_main`
        // takes one is refused by the runtime (fail closed).
        caps: Vec::new(),
    })
}

fn default_fuel() -> u64 {
    100_000
}

/// Enforce the compiler's tool-source cap (`CompileLimits::default()`, 64 KB)
/// at the MCP boundary (P2). `sigil_forge` gets this for free via
/// `compile_tool_with_limits`, but `sigil_check` / `sigil_inspect_uses` run the
/// same (or heavier) compiler work on the same untrusted `source`, so without
/// the same cap the limit is trivially side-stepped by picking a different
/// verb — an ~8 MiB frame (the only other bound) drives ~128x the intended
/// compiler work. Returns an S001 error envelope value when over the cap, else
/// `None`. The 8 MiB frame cap remains the coarse outer bound; this is the
/// per-tool-source bound the compiler advertises.
fn oversized_source_error(source: &str, command: &str, source_name: &str) -> Option<Value> {
    let max = CompileLimits::default().max_source_bytes;
    if source.len() <= max {
        return None;
    }
    let diag = Diagnostic::error(
        codes::S001,
        format!(
            "source exceeds maximum size ({} bytes > {} byte limit)",
            source.len(),
            max
        ),
        None,
    );
    let sf = SourceFile::new(source_name.to_owned(), source.to_owned());
    let diagnostics = diag_json::diagnostics_to_json(&[diag], &sf);
    Some(json!({
        "schema_version": 2,
        "status": "error",
        "command": command,
        "diagnostics": diagnostics,
        "data": {
            "timing": { "check_ms": 0, "modules_seen": 0, "sigs_built": 0, "partial": true }
        }
    }))
}

/// Whether the MCP forge gate must require solver verification before executing
/// a tool. Default `true` (fail closed); `SIGIL_ALLOW_UNVERIFIED_CERT=1` opts
/// out for dev/CI. Mirrors the sigil-cli helper of the same name so both entry
/// points share one override knob.
fn require_solver_verified_from_env() -> bool {
    !matches!(
        std::env::var("SIGIL_ALLOW_UNVERIFIED_CERT").as_deref(),
        Ok("1")
    )
}

fn tool_sigil_forge(
    args: &Value,
    context: &CompilerContext,
    policy: &ceiling::Policy,
) -> Result<String, RpcError> {
    let args: ForgeArgs = serde_json::from_value(args.clone())
        .map_err(|e| RpcError::invalid_params(format!("sigil_forge args: {e}")))?;
    let bound_context;
    let context = match args.host_profile.as_deref() {
        Some(name) => {
            bound_context = CompilerContext::with_host_profile(
                sigil_runtime::host_profile_by_name(name).ok_or_else(|| {
                    RpcError::invalid_params(format!(
                        "unknown host_profile `{name}` (the built-in host is `ephemeral`)"
                    ))
                })?,
            );
            &bound_context
        }
        None => context,
    };
    let source_name = "<mcp>".to_owned();
    let start = Instant::now();

    // P2: enforce the advertised 64 KB tool-source cap at the MCP entry point.
    // `compile_tool` applies no size limit; the 8 MiB JSON frame cap is a
    // transport bound, NOT the compiler's intended source limit, so the cap has
    // to be wired in explicitly here (S001 on overflow).
    // Compile-time errors short-circuit with a check-shaped envelope.
    let compile_result = match compile_tool_with_limits_and_context(
        &args.source,
        &CompileLimits::default(),
        context,
    ) {
        Ok(result) => result,
        Err(err) => {
            let elapsed_ms = start.elapsed().as_millis() as u64;
            let source = SourceFile::new(source_name, args.source);
            let diagnostics = diag_json::diagnostics_to_json(err.diagnostics(), &source);
            return serialize_envelope(json!({
                "schema_version": 2,
                "status": "error",
                "command": "forge",
                "diagnostics": diagnostics,
                "data": {
                    "timing": {
                        "check_ms": elapsed_ms,
                        "modules_seen": 0,
                        "sigs_built": 0,
                        "partial": true,
                    }
                }
            }));
        }
    };
    let compile_ms = start.elapsed().as_millis() as u64;

    // P0: fail closed BEFORE executing an unverified artifact. A solver-off MCP
    // build (the default) skips the Z3 flow-sensitive capability-flow
    // obligations (refinement contracts are decided natively since DBC-1b), so
    // without this gate `sigil_forge` executes tools whose capability flow was
    // never proved. Gate on the freshly-derived `solver_verified` — it comes
    // from this compile, not a caller-supplied cert, so it cannot be forged —
    // default-closed, with the same `SIGIL_ALLOW_UNVERIFIED_CERT=1` override the
    // CLI honors.
    if require_solver_verified_from_env() && !compile_result.solver_verified {
        return serialize_envelope(json!({
            "schema_version": 2,
            "status": "error",
            "command": "forge",
            "diagnostics": [{
                "severity": "error",
                "code": "R817",
                "title": "Artifact not solver-verified (Z3 capability-flow proofs did not run)",
                "message": "refusing to execute: this sigil-mcp build was compiled without the `solver` feature, so the Z3 flow-sensitive capability-flow proofs were skipped, not discharged (refinement contracts were decided natively). The forge gate fails closed rather than run unchecked code. Rebuild sigil-mcp with the `solver` feature, or set SIGIL_ALLOW_UNVERIFIED_CERT=1 to proceed without the capability-flow proofs deliberately.",
                "hint": "Build sigil-mcp with `--features solver` (requires the Z3 system library) for full verification, or set SIGIL_ALLOW_UNVERIFIED_CERT=1 to opt into checking without the capability-flow proofs.",
                "doc_url": "sigil://errors/R817",
                "location": null,
            }],
            "data": {
                "timing": {
                    "check_ms": compile_ms,
                    "modules_seen": 1,
                    "sigs_built": compile_result.function_count,
                    "partial": true,
                }
            }
        }));
    }

    // Decide the fuel and the I/O grants of this request under the operator's
    // policy, and refuse the forge before the tool runs if they do not stand.
    // R825: the policy does not allow what the request asks for (a server
    // with no ceiling grants nothing; under a ceiling, an entry outside it or
    // fuel over its maximum). R808: the set is malformed in itself: a root
    // that does not resolve to a directory or a kv descriptor that is not
    // `NAMESPACE=DIR` (`build_grants`), or what the runtime's own validation
    // refuses, a category over its cap (I26: each FFI call scans its category
    // linearly, so an uncapped list degrades every call), or a root it cannot
    // use as a scope. A request is granted as asked or refused whole.
    let refusal = policy.fuel_for(args.fuel).and_then(|fuel| {
        let grants = policy.grants_for(&args.grants.unwrap_or_default())?;
        match grants.validate() {
            Ok(()) => Ok((fuel, grants)),
            Err(validation_err) => Err(ceiling::Refusal::malformed(validation_err.to_string())),
        }
    });
    let (fuel, grants) = match refusal {
        Ok(granted) => granted,
        Err(ceiling::Refusal { code, message }) => {
            let elapsed_ms = start.elapsed().as_millis() as u64;
            // One copy of the wording: the registry's, which is also what
            // `sigil_lookup_error` returns for the code.
            let entry = registry::lookup(code);
            return serialize_envelope(json!({
                "schema_version": 2,
                "status": "error",
                "command": "forge",
                "diagnostics": [{
                    "severity": "error",
                    "code": code.as_str(),
                    "title": entry.map(|e| e.title),
                    "message": message,
                    "hint": entry.map(|e| e.default_hint),
                    "doc_url": format!("sigil://errors/{}", code.as_str()),
                    "location": null,
                }],
                "data": {
                    "timing": {
                        "check_ms": compile_ms,
                        "forge_ms": elapsed_ms.saturating_sub(compile_ms),
                        "modules_seen": 1,
                        "sigs_built": compile_result.function_count,
                        "partial": true,
                    }
                }
            }));
        }
    };

    let envelope =
        match execute_ephemeral(&compile_result.wasm, args.input.as_bytes(), fuel, &grants) {
            Ok(tool_result) => {
                let total_ms = start.elapsed().as_millis() as u64;
                let output_text = std::str::from_utf8(&tool_result.output)
                    .ok()
                    .map(str::to_owned);
                json!({
                    "schema_version": 2,
                    "status": "ok",
                    "command": "forge",
                    "data": {
                        "wasm_bytes": compile_result.wasm.len(),
                        "function_count": compile_result.function_count,
                        "fuel_budget": fuel,
                        "fuel_consumed": tool_result.fuel_consumed,
                        "output_bytes": tool_result.output.len(),
                        "output_text": output_text,
                        "timing": {
                            "check_ms": compile_ms,
                            "forge_ms": total_ms.saturating_sub(compile_ms),
                            "modules_seen": 1,
                            "sigs_built": compile_result.function_count,
                            "partial": false,
                        }
                    }
                })
            }
            Err(tool_err) => {
                let total_ms = start.elapsed().as_millis() as u64;
                // Map ToolError to a single diagnostic-shaped entry; mirrors the
                // CLI's tool_error_to_diagnostic helper but we re-implement here
                // to keep sigil-mcp from depending on sigil-cli.
                let (code, title) = match &tool_err {
                    sigil_runtime::ToolError::FuelExhausted { .. } => ("R801", "Fuel exhausted"),
                    sigil_runtime::ToolError::Trapped { .. } => {
                        ("R803", "Tool trapped during execution")
                    }
                    sigil_runtime::ToolError::NoEntryPoint => {
                        ("R804", "Tool module missing `tool_main` entry point")
                    }
                    sigil_runtime::ToolError::EntryArity { .. } => {
                        ("R804", "Tool entry point takes fewer than its two inputs")
                    }
                    // The MCP server grants no entry capabilities (`IoGrants::caps` is
                    // empty above), so an entry that takes one is refused here.
                    sigil_runtime::ToolError::EntryCapsUngranted { .. } => (
                        "R822",
                        "Capability grants do not match the tool entry's parameters",
                    ),
                };
                json!({
                    "schema_version": 2,
                    "status": "error",
                    "command": "forge",
                    "diagnostics": [{
                        "severity": "error",
                        "code": code,
                        "title": title,
                        "message": tool_err.to_string(),
                        "doc_url": format!("sigil://errors/{code}"),
                        "location": null,
                    }],
                    "data": {
                        "timing": {
                            "check_ms": compile_ms,
                            "forge_ms": total_ms.saturating_sub(compile_ms),
                            "modules_seen": 1,
                            "sigs_built": compile_result.function_count,
                            "partial": true,
                        }
                    }
                })
            }
        };
    serialize_envelope(envelope)
}

// ── sigil_inspect_uses (Phase 5a-1.5 / I10 enabling) ─────────────────────

#[derive(Debug, Deserialize)]
struct InspectUsesArgs {
    source: String,
}

/// Parse-aware introspection of `use` declarations. Used by the bench
/// harness's stdlib-usage verifier to confirm an LLM-generated source
/// actually imports the stdlib modules its task requires.
///
/// Returns:
/// ```json
/// { "schema_version": 2, "status": "ok", "command": "inspect_uses",
///   "data": { "modules": { "main": ["fs", "json"], "helpers": [] } } }
/// ```
///
/// Comments and string literals containing `use sigil::...;` do NOT
/// appear in the output — only real `use` declarations parsed by the
/// compiler. This is what makes the verifier robust against the
/// regex-fooling cases that AP18 calls out.
fn tool_sigil_inspect_uses(args: &Value) -> Result<String, RpcError> {
    let args: InspectUsesArgs = serde_json::from_value(args.clone())
        .map_err(|e| RpcError::invalid_params(format!("sigil_inspect_uses args: {e}")))?;
    let source_name = "<mcp>".to_owned();
    let start = Instant::now();
    // P2: apply the same 64 KB tool-source cap `sigil_forge` enforces before the
    // parser runs on untrusted source (checked before the moves below).
    if let Some(env) = oversized_source_error(&args.source, "inspect_uses", &source_name) {
        return serialize_envelope(env);
    }
    let source = SourceFile::new(source_name, args.source);

    // We only need the parser pass; no need to run name resolution or
    // type checking. Inspect each module's UseDecl items directly.
    //
    // The parse carries a REAL source id: this request's one file is file 0,
    // as it is in the map a compile builds. `parser::parse` stamps the
    // synthetic id, under which the JSON emitter cannot bind a diagnostic's
    // suggested edit to this source and (on a debug build) asserts; a missing
    // `;` was enough to answer I001 here (F1 review 1, S2).
    let (ast, parser_diagnostics) = parser::parse_with_id(&source, SourceId(0));
    if !parser_diagnostics.is_empty() {
        let elapsed_ms = start.elapsed().as_millis() as u64;
        let diagnostics = diag_json::diagnostics_to_json(&parser_diagnostics, &source);
        return serialize_envelope(json!({
            "schema_version": 2,
            "status": "error",
            "command": "inspect_uses",
            "diagnostics": diagnostics,
            "data": {
                "timing": {
                    "check_ms": elapsed_ms,
                    "modules_seen": 0,
                    "sigs_built": 0,
                    "partial": true,
                }
            }
        }));
    }

    // For each module, collect the `use` paths' last-segment as the
    // alias-equals-module-name (per Phase 5a-1 / decision #2: module-only
    // imports). Function-level imports are deferred to v2.
    let mut modules_map = serde_json::Map::new();
    for module in &ast.modules {
        let mut imports: Vec<String> = Vec::new();
        for item in &module.items {
            if let sigil_compiler::ast::Item::UseDecl(decl) = item {
                let segments = &decl.path.segments;
                let target = match segments.as_slice() {
                    [name] => name.clone(),
                    [_crate, name] => name.clone(),
                    // 3+ segments: function-level imports (v2). For
                    // inspect-uses we still surface the module segment,
                    // because that's what the verifier wants to see.
                    [.., name] => name.clone(),
                    [] => continue,
                };
                imports.push(target);
            }
        }
        imports.sort();
        imports.dedup();
        modules_map.insert(
            module.name.clone(),
            Value::Array(imports.into_iter().map(Value::String).collect()),
        );
    }

    // Run name_resolution too so caller can detect malformed sources
    // (e.g. duplicate modules) but don't fail on it — diagnostics surface
    // via sigil_check; this tool is purely advisory.
    let _ = name_resolution::resolve(&ast);

    let elapsed_ms = start.elapsed().as_millis() as u64;
    serialize_envelope(json!({
        "schema_version": 2,
        "status": "ok",
        "command": "inspect_uses",
        "data": {
            "modules": Value::Object(modules_map),
            "timing": {
                "check_ms": elapsed_ms,
                "modules_seen": ast.modules.len(),
                "sigs_built": 0,
                "partial": false,
            }
        }
    }))
}

#[derive(Debug, Deserialize)]
struct LookupArgs {
    code: String,
}

fn tool_sigil_lookup_error(args: &Value) -> Result<String, RpcError> {
    let args: LookupArgs = serde_json::from_value(args.clone())
        .map_err(|e| RpcError::invalid_params(format!("sigil_lookup_error args: {e}")))?;

    // The registry stores codes as `&'static str` keyed by `DiagnosticCode`.
    // Walk the table and match by string for a stable lookup-by-string API.
    let entry = registry::CODES
        .iter()
        .find(|entry| entry.code.as_str() == args.code.as_str());

    let envelope = match entry {
        Some(entry) => json!({
            "schema_version": 1,
            "status": "ok",
            "command": "lookup_error",
            "data": {
                "code": entry.code.as_str(),
                "title": entry.title,
                "default_hint": entry.default_hint,
                "category": format!("{:?}", entry.category),
                "doc_url": format!("sigil://errors/{}", entry.code),
            }
        }),
        None => {
            let suggestions = registry::did_you_mean_codes(&args.code);
            let hint = if suggestions.is_empty() {
                format!(
                    "`{}` is not a known diagnostic code. Enumerate codes via the registry or docs/ERROR-CODES.md.",
                    args.code
                )
            } else {
                format!(
                    "`{}` is not a known diagnostic code. Did you mean: {}?",
                    args.code,
                    suggestions.join(", ")
                )
            };
            json!({
                "schema_version": 1,
                "status": "error",
                "command": "lookup_error",
                "did_you_mean": suggestions,
                "diagnostics": [{
                    "severity": "error",
                    "code": "R800",
                    "title": "Unknown diagnostic code",
                    "message": format!("no registry entry for code `{}`", args.code),
                    "hint": hint,
                    "doc_url": "sigil://errors/R800",
                    "location": null,
                }],
            })
        }
    };
    serialize_envelope(envelope)
}

fn serialize_envelope(envelope: Value) -> Result<String, RpcError> {
    serde_json::to_string_pretty(&envelope)
        .map_err(|e| RpcError::internal_error(format!("envelope serialization: {e}")))
}

#[cfg(test)]
mod startup_tests {
    use super::*;

    #[test]
    fn ordinary_and_worker_startup_are_distinct_from_required_mode() {
        let start = |args: &[&str]| {
            let args: Vec<_> = args.iter().map(std::ffi::OsString::from).collect();
            pilot_start(&args)
        };
        assert_eq!(start(&[]), None);
        assert_eq!(start(&[worker::WORKER_FLAG, "1024"]), None);
        let flag = "--require-functional-pilot";
        for args in [
            &[flag][..],
            &[flag, "config", "extra"],
            &["--provision-functional-pilot", "config"],
            &["--require-functional-unknown", "config"],
            &[worker::WORKER_FLAG, "1024", flag, "config"],
            &[flag, "config", worker::WORKER_FLAG],
        ] {
            assert_eq!(start(args), Some(ExitCode::FAILURE));
        }
        #[cfg(not(all(
            feature = "functional-pilot",
            any(target_os = "linux", target_os = "macos")
        )))]
        assert_eq!(start(&[flag, "config"]), Some(ExitCode::FAILURE));
    }
}

#[cfg(test)]
mod compiler_context_tests {
    use super::*;
    use sigil_compiler::compiler_context::HostContractProfile;

    #[test]
    fn check_and_forge_keep_the_bootstrap_context_outside_rpc_arguments() {
        let args = json!({"source": "module tool; pub fn tool_main(input_ptr: i64, input_len: i64) -> i64 { return 0; }"});
        let ordinary: Value = serde_json::from_str(
            &tool_sigil_check(&args, &CompilerContext::default())
                .expect("ordinary source yields a check envelope"),
        )
        .expect("check envelope is JSON");
        assert_eq!(ordinary["status"], "ok");
        let configured = CompilerContext::with_host_profile(
            HostContractProfile::new("mcp-context".into(), 1, vec![], vec![])
                .expect("an empty named profile is structurally valid"),
        );
        let compiled = compile_named_module_with_context(
            "<mcp>".to_owned(),
            args["source"].as_str().expect("fixture source").to_owned(),
            CompileOptions::default(),
            &configured,
        )
        .expect("production v9 accepts the explicit bootstrap context");
        assert_eq!(compiled.formal_security_report.model_version, 9);

        let call = |name: &str| {
            let request: Request = serde_json::from_value(json!({
                "jsonrpc": "2.0", "id": 1, "method": "tools/call",
                "params": { "name": name, "arguments": args },
            }))
            .expect("the test request matches the RPC shape");
            let result = dispatch(&request, &configured, &ceiling::Policy::Closed)
                .expect("the tool returns an envelope");
            serde_json::from_str::<Value>(
                result["content"][0]["text"]
                    .as_str()
                    .expect("tool response content carries a text envelope"),
            )
            .expect("tool envelope is JSON")
        };

        assert_eq!(call("sigil_check")["status"], "ok");
        let forge = call("sigil_forge");
        assert_eq!(forge["status"], "error");
        let expected = if cfg!(feature = "solver") {
            "R803"
        } else {
            "R817"
        };
        assert_eq!(forge["diagnostics"][0]["code"], expected);
    }
}

#[cfg(test)]
mod isolation_tests {
    use super::*;

    /// Run the real request loop over `requests`, one per line, and return the
    /// responses it wrote, in order.
    fn serve_requests<H>(requests: &[Value], handler: &H) -> Vec<Value>
    where
        H: Fn(&Request) -> Result<Value, RpcError> + Sync,
    {
        let mut input = Vec::new();
        for request in requests {
            input.extend(serde_json::to_vec(request).expect("a request serializes"));
            input.push(b'\n');
        }
        let mut reader: &[u8] = &input;
        let mut out = Vec::new();
        serve(&mut reader, &mut out, handler).expect("the loop runs to the end of input");
        String::from_utf8(out)
            .expect("responses are UTF-8")
            .lines()
            .map(|line| serde_json::from_str(line).expect("each response is one JSON line"))
            .collect()
    }

    fn tool_call(id: u64, name: &str, arguments: Value) -> Value {
        json!({
            "jsonrpc": "2.0", "id": id, "method": "tools/call",
            "params": { "name": name, "arguments": arguments },
        })
    }

    fn envelope_of(response: &Value) -> Value {
        serde_json::from_str(
            response["result"]["content"][0]["text"]
                .as_str()
                .expect("a tool response carries a text envelope"),
        )
        .expect("the envelope is JSON")
    }

    /// The real dispatcher, except that `sigil_check` panics the way the
    /// compiler does when one of its invariants breaks.
    fn dispatch_with_a_panicking_check(request: &Request) -> Result<Value, RpcError> {
        if called_tool(request).as_deref() == Some("sigil_check") {
            panic!("planted: an invariant broke in the compiler");
        }
        dispatch(
            request,
            &CompilerContext::default(),
            &ceiling::Policy::Closed,
        )
    }

    /// The property the audit found missing (IR-01): the request whose handler
    /// panics is answered, with an error, and so is the one after it.
    #[test]
    fn a_panicking_tool_call_is_answered_and_so_is_the_next_request() {
        let responses = serve_requests(
            &[
                tool_call(1, "sigil_check", json!({ "source": "module m;" })),
                tool_call(2, "sigil_lookup_error", json!({ "code": "S007" })),
            ],
            &dispatch_with_a_panicking_check,
        );
        assert_eq!(responses.len(), 2, "both requests must be answered");

        assert_eq!(responses[0]["id"], 1);
        assert_eq!(responses[0]["result"]["isError"], true);
        let failed = envelope_of(&responses[0]);
        assert_eq!(failed["status"], "error");
        assert_eq!(failed["command"], "check");
        let codes: Vec<&str> = failed["diagnostics"]
            .as_array()
            .expect("diagnostics")
            .iter()
            .map(|d| d["code"].as_str().expect("a code"))
            .collect();
        assert_eq!(codes, ["I001"]);
        let message = failed["diagnostics"][0]["message"]
            .as_str()
            .expect("a message");
        assert!(
            message.contains("planted: an invariant broke in the compiler"),
            "the panic's own message must reach the agent: {message}"
        );
        assert_eq!(
            failed["diagnostics"][0]["title"],
            "Internal compiler invariant violation"
        );
        assert_eq!(failed["data"]["timing"]["partial"], true);

        assert_eq!(responses[1]["id"], 2);
        assert_eq!(responses[1]["result"]["isError"], false);
        assert_eq!(envelope_of(&responses[1])["status"], "ok");
    }

    /// A panic outside a tool call has no envelope to speak in: it is a
    /// JSON-RPC internal error, and the loop still goes on.
    #[test]
    fn a_panic_outside_a_tool_call_is_an_internal_error_and_the_loop_goes_on() {
        let responses = serve_requests(
            &[
                json!({ "jsonrpc": "2.0", "id": 1, "method": "initialize", "params": {} }),
                json!({ "jsonrpc": "2.0", "id": 2, "method": "tools/list", "params": {} }),
            ],
            &|request: &Request| {
                if request.method == "initialize" {
                    panic!("planted outside a tool");
                }
                dispatch(
                    request,
                    &CompilerContext::default(),
                    &ceiling::Policy::Closed,
                )
            },
        );
        assert_eq!(responses.len(), 2, "both requests must be answered");
        assert_eq!(responses[0]["id"], 1, "the error carries its request's id");
        assert_eq!(responses[1]["id"], 2);
        assert_eq!(responses[0]["error"]["code"], -32603);
        let message = responses[0]["error"]["message"]
            .as_str()
            .expect("a message");
        assert!(message.contains("planted outside a tool"), "{message}");
        assert!(responses[0].get("result").is_none());
        assert_eq!(
            responses[1]["result"]["tools"]
                .as_array()
                .expect("tools")
                .len(),
            4
        );
    }

    /// Recurse `levels` deep with about 64 KiB of live stack per level.
    fn burn_stack(levels: usize) -> usize {
        let frame = std::hint::black_box([1u8; 64 * 1024]);
        if levels == 0 {
            frame.len()
        } else {
            frame.len() + burn_stack(levels - 1)
        }
    }

    /// A request gets `REQUEST_STACK_BYTES`, not the stack of whatever thread
    /// runs the loop. 256 levels need 16 MiB: eight times the 2 MiB thread this
    /// test runs on, twice the server's 8 MiB main thread. Without the
    /// isolation the handler runs on this thread and overflows it, which
    /// aborts the test binary: that abort is the failure signal.
    #[test]
    fn a_request_has_more_stack_than_the_thread_that_serves_it() {
        let responses = serve_requests(
            &[json!({ "jsonrpc": "2.0", "id": 1, "method": "burn", "params": {} })],
            &|_request: &Request| Ok(json!({ "burned": burn_stack(256) })),
        );
        assert_eq!(responses.len(), 1);
        assert_eq!(responses[0]["result"]["burned"], 257 * 64 * 1024);
    }
}

#[cfg(test)]
mod routing_tests {
    use super::*;

    /// The tools `tools/list` declares with an argument named `source`: by
    /// that name, the tools that take a program's text.
    fn tools_taking_source(list: &Value) -> Vec<String> {
        list["tools"]
            .as_array()
            .expect("tools")
            .iter()
            .filter(|tool| tool["inputSchema"]["properties"].get("source").is_some())
            .map(|tool| tool["name"].as_str().expect("a tool name").to_owned())
            .collect()
    }

    /// Every spelling of a call of `tool` the dispatcher answers: params as an
    /// object or an array, arguments as an object or an array, extra keys.
    fn spellings(tool: &str) -> Vec<Value> {
        vec![
            json!({ "name": tool, "arguments": { "source": "x" } }),
            json!([tool, { "source": "x" }]),
            json!({ "name": tool, "arguments": ["x"] }),
            json!([tool, ["x"]]),
            json!({ "arguments": { "source": "x" }, "name": tool, "extra": 1 }),
        ]
    }

    fn call(params: Value) -> Request {
        serde_json::from_value(json!({
            "jsonrpc": "2.0", "id": 1, "method": "tools/call", "params": params,
        }))
        .expect("the test request matches the RPC shape")
    }

    /// The calls of a tool that takes source, in any spelling, that `goes_to_a_worker`
    /// would answer in the server, each with the spelling that escaped.
    fn escapes(goes_to_a_worker: impl Fn(&Request) -> bool) -> Vec<String> {
        let mut escaped = Vec::new();
        for tool in tools_taking_source(&handle_tools_list()) {
            for params in spellings(&tool) {
                let request = call(params.clone());
                // Each spelling is a call the dispatcher really reads, of this tool.
                assert_eq!(called_tool(&request).as_deref(), Some(tool.as_str()));
                if !goes_to_a_worker(&request) {
                    escaped.push(params.to_string());
                }
            }
        }
        escaped
    }

    /// Every call of a tool that takes source is answered by a worker, in
    /// every spelling the dispatcher accepts (the census reads `route_of`,
    /// not a list). Calls the server cannot read go to a worker too; only
    /// other methods and the in-server tools stay here.
    #[test]
    fn every_call_of_a_tool_that_takes_source_goes_to_a_worker() {
        assert_eq!(
            escapes(|request| route_of(request) != Route::Server),
            Vec::<String>::new()
        );

        for unreadable in [
            json!({ "arguments": { "source": "x" } }),
            json!({ "name": 7 }),
            json!([]),
            json!("sigil_check"),
            Value::Null,
        ] {
            assert_eq!(
                route_of(&call(unreadable.clone())),
                Route::Worker("tools/call".to_owned()),
                "{unreadable}"
            );
        }
        assert_eq!(
            route_of(&call(json!({ "name": "sigil_planted" }))),
            Route::Worker("sigil_planted".to_owned()),
            "a tool the server does not list as its own goes to a worker"
        );
        for params in spellings("sigil_lookup_error") {
            assert_eq!(route_of(&call(params.clone())), Route::Server, "{params}");
        }
        for method in ["initialize", "tools/list", "shutdown"] {
            let request: Request =
                serde_json::from_value(json!({ "jsonrpc": "2.0", "id": 1, "method": method }))
                    .expect("a request");
            assert_eq!(route_of(&request), Route::Server, "{method}");
        }
        // And no tool the server answers itself takes source.
        let takes_source = tools_taking_source(&handle_tools_list());
        for tool in worker::IN_SERVER_TOOLS {
            assert!(
                !takes_source.iter().any(|t| t == tool),
                "{tool} takes source"
            );
        }
    }

    /// The census above catches the router F3 shipped first, which read
    /// `params.name` and so answered every array-form call in the server.
    #[test]
    fn the_routing_census_detects_a_router_that_reads_only_the_object_form() {
        let by_name_only = |request: &Request| {
            request.method == "tools/call"
                && request
                    .params
                    .get("name")
                    .and_then(Value::as_str)
                    .is_some_and(|tool| !worker::IN_SERVER_TOOLS.contains(&tool))
        };
        let escaped = escapes(by_name_only);
        assert_eq!(
            escaped.len(),
            6,
            "two array spellings of three tools: {escaped:?}"
        );
        assert!(
            escaped.iter().all(|params| params.starts_with('[')),
            "{escaped:?}"
        );
    }
}

#[cfg(test)]
mod worker_policy_tests {
    use super::*;

    /// Only the worker of a forge is handed the operator's policy. Every other tool `tools/list`
    /// declares, a call the server could not read, and a name that is a forge's but for its
    /// spelling, get a closed one: they hold no secret and can grant nothing.
    #[test]
    fn only_a_forges_worker_is_handed_the_operators_policy() {
        let operators = ceiling::Policy::CallerGrants;
        assert_eq!(policy_for(FORGE_TOOL, &operators), &operators);

        let list = handle_tools_list();
        let listed: Vec<&str> = list["tools"]
            .as_array()
            .expect("tools")
            .iter()
            .map(|tool| tool["name"].as_str().expect("a tool name"))
            .collect();
        assert!(listed.contains(&FORGE_TOOL), "the forge is a listed tool");
        let others = listed.iter().copied().filter(|tool| *tool != FORGE_TOOL);
        for tool in others.chain(["tools/call", "", "sigil_forge ", "SIGIL_FORGE", "forge"]) {
            assert_eq!(
                policy_for(tool, &operators),
                &ceiling::Policy::Closed,
                "`{tool}`"
            );
        }
    }
}

#[cfg(test)]
mod grant_schema_tests {
    use std::collections::BTreeSet;

    use super::*;

    /// The grant categories `tools/list` publishes for `sigil_forge`.
    fn published(list: &Value) -> BTreeSet<String> {
        let forge = list["tools"]
            .as_array()
            .expect("tools")
            .iter()
            .find(|tool| tool["name"] == "sigil_forge")
            .expect("the forge tool is listed");
        forge["inputSchema"]["properties"]["grants"]["properties"]
            .as_object()
            .expect("the forge schema lists its grant categories")
            .keys()
            .cloned()
            .collect()
    }

    /// The grant categories the server reads from a request. The literal names every field of
    /// `GrantArgs` with no `..Default::default()`, so a category added to a request does not
    /// compile until it is counted here.
    fn read() -> BTreeSet<String> {
        let one = || vec!["x".to_owned()];
        let every = GrantArgs {
            fs: one(),
            fs_write: one(),
            net: one(),
            time: one(),
            random: one(),
            kv: one(),
            kv_write: one(),
            secret: one(),
        };
        ceiling::asked_categories(&every)
            .into_iter()
            .map(str::to_owned)
            .collect()
    }

    /// The categories on one side only: read by the server and not published, and published
    /// but not a key the request parser reads into the category of that name.
    fn drift(published: &BTreeSet<String>) -> (Vec<String>, Vec<String>) {
        let unpublished = read().difference(published).cloned().collect();
        let unread = published
            .iter()
            .filter(|name| {
                let asked: Option<GrantArgs> =
                    serde_json::from_value(json!({ name.as_str(): ["x"] })).ok();
                asked.map(|asked| ceiling::asked_categories(&asked)) != Some(vec![name.as_str()])
            })
            .cloned()
            .collect();
        (unpublished, unread)
    }

    /// The published schema lists every grant category the server reads, and nothing else. It
    /// closes with `additionalProperties: false`, so a category it left out is one a schema-led
    /// client can never ask for while the server still grants it to anyone who does (until
    /// 2026-11-29 it listed `fs` and `net` of the eight: audit MCP-1).
    #[test]
    fn the_forge_schema_lists_every_grant_category_the_server_reads() {
        let list = handle_tools_list();
        assert_eq!(drift(&published(&list)), (Vec::new(), Vec::new()));
        let grants = &list["tools"][1]["inputSchema"]["properties"]["grants"];
        assert_eq!(list["tools"][1]["name"], "sigil_forge");
        assert_eq!(grants["additionalProperties"], false);
    }

    /// SC-P4: the census above is shown to catch a schema that leaves a category out (the
    /// schema as it stood) and one that lists a key the server does not read.
    #[test]
    fn the_schema_census_detects_a_missing_and_an_unread_category() {
        let as_it_stood: BTreeSet<String> = ["fs", "net"].map(str::to_owned).into();
        let (unpublished, unread) = drift(&as_it_stood);
        assert_eq!(
            unpublished,
            ["fs_write", "kv", "kv_write", "random", "secret", "time"]
        );
        assert_eq!(unread, Vec::<String>::new());

        let mut with_a_typo = published(&handle_tools_list());
        with_a_typo.insert("fz".to_owned());
        assert_eq!(drift(&with_a_typo), (Vec::new(), vec!["fz".to_owned()]));
    }
}

#[cfg(test)]
mod frame_tests {
    use super::{Frame, read_frame};

    #[test]
    fn reads_a_normal_line_within_the_cap() {
        let mut reader: &[u8] = b"hello world\n";
        match read_frame(&mut reader, 1024).unwrap() {
            Frame::Line(bytes) => assert_eq!(bytes, b"hello world"),
            _ => panic!("expected a line"),
        }
    }

    #[test]
    fn reads_multiple_lines_in_sequence() {
        let mut reader: &[u8] = b"one\ntwo\n";
        let a = read_frame(&mut reader, 1024).unwrap();
        let b = read_frame(&mut reader, 1024).unwrap();
        assert!(matches!(a, Frame::Line(ref v) if v == b"one"));
        assert!(matches!(b, Frame::Line(ref v) if v == b"two"));
        assert!(matches!(read_frame(&mut reader, 1024).unwrap(), Frame::Eof));
    }

    #[test]
    fn final_line_without_trailing_newline_is_returned() {
        let mut reader: &[u8] = b"no newline";
        assert!(
            matches!(read_frame(&mut reader, 1024).unwrap(), Frame::Line(ref v) if v == b"no newline")
        );
        assert!(matches!(read_frame(&mut reader, 1024).unwrap(), Frame::Eof));
    }

    #[test]
    fn empty_input_is_eof() {
        let mut reader: &[u8] = b"";
        assert!(matches!(read_frame(&mut reader, 1024).unwrap(), Frame::Eof));
    }

    #[test]
    fn oversized_frame_is_rejected_and_stream_resyncs() {
        // A 2000-byte line under a 100-byte cap, followed by a normal line.
        // The oversized line must be rejected WITHOUT buffering it all, and the
        // next read must cleanly return the following request.
        let mut input = vec![b'A'; 2000];
        input.push(b'\n');
        input.extend_from_slice(b"next\n");
        let mut reader: &[u8] = &input;

        assert!(
            matches!(read_frame(&mut reader, 100).unwrap(), Frame::TooLarge),
            "oversized line must be rejected"
        );
        assert!(
            matches!(read_frame(&mut reader, 100).unwrap(), Frame::Line(ref v) if v == b"next"),
            "stream must resync to the next line after an oversized frame"
        );
    }

    #[test]
    fn line_exactly_at_the_cap_is_accepted() {
        let mut input = vec![b'x'; 100];
        input.push(b'\n');
        let mut reader: &[u8] = &input;
        match read_frame(&mut reader, 100).unwrap() {
            Frame::Line(bytes) => assert_eq!(bytes.len(), 100),
            _ => panic!("a line exactly at the cap must be accepted"),
        }
    }
}
