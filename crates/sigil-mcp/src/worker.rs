//! Compile isolation in a child process (car F3): every `tools/call` is answered by a worker, a
//! second copy of this binary started for that one request, unless it calls one of the few tools
//! the server answers itself, none of which parses, checks, compiles or runs a program
//! ([`IN_SERVER_TOOLS`]). The server only reads the worker's answer. Requests are answered one at
//! a time, so a request that runs to its limit also delays the requests behind it: by at most that
//! limit, plus the time the operating system takes to start its worker, when it went to a worker.
//! A call the server answers itself is outside every limit, bounded only by the 8 MiB frame:
//! `sigil_lookup_error` took 12.6 s on a release build for an 8,388,000-character code, and a check
//! queued behind it with a 1 s limit was answered at 12.67 s (F3's second review).
//!
//! Load-bearing constraint: a worker's end is never taken for a verdict. The server uses an
//! answer only when its worker exited cleanly, within the time limit, inside its heap budget, and
//! wrote exactly one well-formed response to this request. Every other end is a refusal (R823
//! when the server stopped the worker at a limit, R824 otherwise), and nothing the worker wrote
//! is used, not even a whole answer it wrote before it died.
//!
//! How a worker is started: the program is this binary (`std::env::current_exe`, resolved once
//! at start-up), its arguments are [`WORKER_FLAG`] and the heap budget in bytes, and nothing
//! else; no shell is involved. The request, source and grants included, goes to the worker's
//! stdin as the JSON the server parsed, beside the grant policy the server read at start-up
//! ([`Job`]), and the answer comes back on its stdout. The worker
//! inherits the server's environment and working directory unchanged, so it resolves grant roots
//! as the server did, reads the same `SIGIL_ALLOW_UNVERIFIED_CERT`, and holds the same authority
//! the in-process path held: what the server's policy grants this request, through the same
//! `dispatch`. A worker takes that policy from its pipe and never from the environment or the
//! ceiling file, so a file rewritten since start-up changes nothing (`ceiling`). The
//! server's own binary runs, not the `sigil` CLI, so the worker is the same build with the same
//! features as the server (a solver server has solver workers), and the CLI need not be
//! installed; a binary replaced on disk after the server started is refused, not run
//! ([`Workers::check_binary`]).

use std::io::{self, Read, Write};
use std::path::PathBuf;
use std::process::{Child, Command, ExitCode, ExitStatus, Stdio};
use std::sync::mpsc::{self, Receiver};
use std::time::{Duration, Instant};

use serde::{Deserialize, Serialize};
use serde_json::Value;
use sigil_compiler::CompilerContext;
use sigil_compiler::diagnostics::codes;

use crate::ceiling::Policy;
use crate::{Request, RpcError, answer, dispatch, failure_result, heap_budget, write_response};

/// The first argument that starts this binary as a worker instead of a server.
pub(crate) const WORKER_FLAG: &str = "--sigil-mcp-worker";

/// The tools the server answers itself, because none of them parses, checks, compiles or runs a
/// program. Every other `tools/call` is answered by a worker (`route_of` in the crate root), so a
/// tool added to the server runs in a worker unless it is named here.
/// `every_call_of_a_tool_that_takes_source_goes_to_a_worker` holds the routing to that, for every
/// spelling of a call.
pub(crate) const IN_SERVER_TOOLS: &[&str] = &["sigil_lookup_error"];

/// The variable that sets the time limit, in whole seconds.
pub(crate) const TIME_LIMIT_ENV: &str = "SIGIL_MCP_TIME_LIMIT_SECS";

/// The variable that sets the heap budget, in whole MiB.
pub(crate) const HEAP_LIMIT_ENV: &str = "SIGIL_MCP_HEAP_LIMIT_MIB";

/// The default time limit, in seconds, from start to answer.
///
/// Measured through this server on the debug build (2026-11-12): every tracked `.sigil` file
/// within the 64 KB tool cap (648 files) checks in at most 0.33 s; the slowest legal shapes known
/// inside that cap take 17.5 s (a source of `;`, 65,526 diagnostics) and 7.1 s (a 32,000-element
/// list); and the compile-work budget of car T3 lets one pass run about 59 s on a debug build
/// before it refuses. Twice that pass, 120 s, cuts off none of these on the slower build; a
/// release build is faster (1.6 times on an 11.6 KB stdlib module, 6.5 times on IR-03's loop
/// nests). A forge with a huge caller-chosen fuel budget is not what this waits for: the
/// runtime's own wasm fuel backstop traps it first (fuel 10^18 ended in 6.0 s with R803, measured
/// by F3's first review).
const DEFAULT_TIME_LIMIT_SECS: u64 = 120;

/// The default heap budget, in MiB.
///
/// Measured through this server on the debug build (2026-11-12), as the smallest budget at which
/// each shape still gets its own verdict: the source of `;` above needs 205 MiB, the
/// 32,000-element list 142 MiB, a `[u256; 4096]` array 79 MiB, and the corpus peaks at 57 MB
/// resident. 1 GiB is five times the heaviest, and well under the 1.9 GB and 22.9 GB that
/// IR-02's inputs reached before car F2.
const DEFAULT_HEAP_LIMIT_MIB: u64 = 1024;

/// The largest time limit the server accepts: a day.
const MAX_TIME_LIMIT_SECS: u64 = 24 * 60 * 60;

/// The largest heap budget the server accepts: 1 TiB.
const MAX_HEAP_LIMIT_MIB: u64 = 1 << 20;

/// The most bytes of answer the server reads from a worker. The largest answer measured, the
/// 65,526 diagnostics of a 64 KB source of `;`, is 37.5 MB (2026-11-12); this is about seven
/// times that. Past it the request is refused (R823) rather than buffered.
const MAX_ANSWER_BYTES: usize = 256 * 1024 * 1024;

/// How much of a worker's stderr the server keeps: the end of it, where a dying process writes.
const STDERR_TAIL_BYTES: usize = 64 * 1024;

/// How much of that tail a refusal quotes.
const STDERR_EXCERPT_BYTES: usize = 600;

/// The exit status of a worker that could not read its request.
const BAD_REQUEST_EXIT: u8 = 3;

/// The exit status of a worker that could not write its answer.
const UNWRITTEN_ANSWER_EXIT: u8 = 4;

/// What the server writes to a worker's stdin: the request it parsed, and the grant policy this
/// worker enforces (the one the server read at start-up for a forge, a closed one for any other
/// call: `policy_for`). The policy travels here, and not as an argument, a variable or a path,
/// because it holds the operator's secrets and because a worker that read the ceiling file
/// itself would enforce whatever the file had become since.
#[derive(Serialize)]
struct JobFor<'a> {
    policy: &'a Policy,
    request: &'a Request,
}

/// [`JobFor`], as the worker reads it.
#[derive(Deserialize)]
struct Job {
    policy: Policy,
    request: Request,
}

/// The limits the server holds each worker to.
#[derive(Debug, Clone, Copy)]
pub(crate) struct Limits {
    /// From the worker's start to its exit.
    pub(crate) time: Duration,
    /// Heap bytes the worker may hold at once ([`heap_budget`]).
    pub(crate) heap_bytes: usize,
}

impl Limits {
    /// The limits the server's environment sets, or why they cannot be read.
    ///
    /// Failure direction: a variable that is set but is not a whole number in range REFUSES to
    /// start the server. It is not replaced by the default, because an operator who set a limit
    /// and got another one would not know. There is no setting for "no limit".
    pub(crate) fn from_env() -> Result<Self, String> {
        let secs = setting(TIME_LIMIT_ENV, DEFAULT_TIME_LIMIT_SECS, MAX_TIME_LIMIT_SECS)?;
        let mib = setting(HEAP_LIMIT_ENV, DEFAULT_HEAP_LIMIT_MIB, MAX_HEAP_LIMIT_MIB)?;
        let heap_bytes = mib
            .checked_mul(1024 * 1024)
            .and_then(|bytes| usize::try_from(bytes).ok())
            .ok_or_else(|| format!("{HEAP_LIMIT_ENV}={mib} does not fit this platform"))?;
        Ok(Self {
            time: Duration::from_secs(secs),
            heap_bytes,
        })
    }
}

/// One setting from the environment: its default when unset, the number when it is one from 1
/// to `max`.
fn setting(name: &str, default: u64, max: u64) -> Result<u64, String> {
    read_setting(name, std::env::var(name), default, max)
}

/// [`setting`], given the variable's value.
fn read_setting(
    name: &str,
    value: Result<String, std::env::VarError>,
    default: u64,
    max: u64,
) -> Result<u64, String> {
    match value {
        Err(std::env::VarError::NotPresent) => Ok(default),
        Err(std::env::VarError::NotUnicode(_)) => Err(format!("{name} is not valid Unicode")),
        Ok(text) => match text.parse::<u64>() {
            Ok(value) if (1..=max).contains(&value) => Ok(value),
            _ => Err(format!(
                "{name} must be a whole number from 1 to {max}, got `{text}`"
            )),
        },
    }
}

/// How the server starts workers.
pub(crate) struct Workers {
    /// This binary.
    program: PathBuf,
    /// What [`program`](Self::program) was when the server started.
    identity: Option<BinaryIdentity>,
    limits: Limits,
}

/// What tells one file at a path from another put there later: its device and inode on Unix, and
/// its size and modification time everywhere.
#[derive(Debug, Clone, PartialEq, Eq)]
struct BinaryIdentity {
    #[cfg(unix)]
    device_and_inode: (u64, u64),
    len: u64,
    modified: Option<std::time::SystemTime>,
}

impl BinaryIdentity {
    fn of(path: &std::path::Path) -> io::Result<Self> {
        let metadata = std::fs::metadata(path)?;
        Ok(Self {
            #[cfg(unix)]
            device_and_inode: {
                use std::os::unix::fs::MetadataExt;
                (metadata.dev(), metadata.ino())
            },
            len: metadata.len(),
            modified: metadata.modified().ok(),
        })
    }
}

/// How a worker ended, as the server saw it.
enum WorkerEnd {
    /// It exited cleanly and wrote one response to this request: what that response says.
    Answered(Result<Value, RpcError>),
    /// The server stopped it at a limit (R823), for this reason.
    Stopped(String),
    /// It ended without a usable answer (R824), this way.
    Failed(String),
}

/// How the wait for a worker ended.
enum Ended {
    Exited(ExitStatus),
    TimedOut,
    Unwaitable(io::Error),
}

/// What the server read from one of a worker's pipes.
#[derive(Default)]
struct Captured {
    bytes: Vec<u8>,
    /// More arrived than the cap allowed; the rest was read and dropped.
    overflowed: bool,
    read_error: Option<io::Error>,
}

impl Workers {
    /// Workers of this binary, held to `limits`, or why this binary cannot be found again.
    pub(crate) fn of_this_binary(limits: Limits) -> Result<Self, String> {
        let program = std::env::current_exe()
            .map_err(|error| format!("cannot find this binary to start workers: {error}"))?;
        let identity = BinaryIdentity::of(&program)
            .map_err(|error| format!("cannot read this binary ({}): {error}", program.display()))?;
        Ok(Self {
            program,
            identity: Some(identity),
            limits,
        })
    }

    /// This binary, as the server found it at start-up.
    pub(crate) fn program(&self) -> &std::path::Path {
        &self.program
    }

    /// Whether the file at [`program`](Self::program) is still the one the server started from.
    ///
    /// Failure direction: a binary replaced on disk after the server started (an upgrade in
    /// place, a file renamed over it), or gone, REFUSES every request a worker would answer
    /// (R824), until the server is restarted: a worker must be the server's own build, with its
    /// features and its rules, and a request answered by another build is not answered by this
    /// server. Until F3's first review the path was run as it stood (S1). What this does not
    /// catch: a file replaced between this check and the worker's start; a file rewritten in
    /// place, which keeps its device and inode, at the same size and with its modification time
    /// set back (F3's second review wrote a script over the binary that way, and the server ran
    /// it as its worker); on
    /// Windows, where there is no inode here, a replacement with the same size and modification
    /// time; and a replacement between this binary's start and [`Workers::of_this_binary`],
    /// whose identity then becomes the one every worker is compared with. The identity covers
    /// only the executable: a shared library it loads (libz3, in a solver build), replaced in
    /// place, would be loaded by the next worker.
    fn check_binary(&self) -> Result<(), String> {
        let now = BinaryIdentity::of(&self.program);
        match (&self.identity, now) {
            (Some(started), Ok(now)) if *started == now => Ok(()),
            (_, Err(error)) => Err(format!(
                "the server's binary ({}) cannot be read any more ({error}), so no worker of this build can start; restart the server",
                self.program.display()
            )),
            _ => Err(format!(
                "the server's binary ({}) was replaced on disk after the server started, so a worker would be another build; restart the server",
                self.program.display()
            )),
        }
    }

    /// The command that starts one worker: this binary, the worker flag and the heap budget.
    /// The environment and working directory are not touched, so they are the server's.
    fn command(&self) -> Command {
        let mut command = Command::new(&self.program);
        command
            .arg(WORKER_FLAG)
            .arg(self.limits.heap_bytes.to_string())
            .stdin(Stdio::piped())
            .stdout(Stdio::piped())
            .stderr(Stdio::piped());
        command
    }

    /// Answer `request`, a call of `tool`, in a worker.
    ///
    /// Failure direction: a worker that does not answer is a REFUSAL, never an acceptance. The
    /// request gets the tool's error envelope with R823 (the server stopped the worker at its
    /// time limit, its heap budget, or the size of answer it reads) or R824 (the worker died: a
    /// stack overflow, an abort, a kill by the operating system, or an answer that is not a
    /// response to this request), and the server goes on to the next request.
    pub(crate) fn answer(
        &self,
        request: &Request,
        tool: &str,
        policy: &Policy,
    ) -> Result<Value, RpcError> {
        let start = Instant::now();
        let id = request.id.clone().unwrap_or(Value::Null);
        let bytes = serde_json::to_vec(&JobFor { policy, request }).map_err(|error| {
            RpcError::internal_error(format!("the request could not be passed on: {error}"))
        })?;
        match self.run(&bytes, &id) {
            WorkerEnd::Answered(answer) => answer,
            WorkerEnd::Stopped(why) => Ok(failure_result(
                tool,
                codes::R823,
                format!(
                    "`{tool}` was stopped by the server before it reached a verdict on this request: {why}. Nothing was checked or run to completion. The server is still running."
                ),
                start,
            )),
            WorkerEnd::Failed(why) => Ok(failure_result(
                tool,
                codes::R824,
                format!(
                    "`{tool}` reached no verdict on this request: {why}. The server is still running."
                ),
                start,
            )),
        }
    }

    /// Start a worker, give it `request`, and wait for it within the time limit.
    fn run(&self, request: &[u8], id: &Value) -> WorkerEnd {
        if let Err(why) = self.check_binary() {
            return WorkerEnd::Failed(why);
        }
        // The limit runs from here, but it is enforced only once `spawn` returns, and `spawn`
        // returns when the worker has started: a start the operating system holds back is not
        // bounded by it (on macOS the first launches of a freshly built binary can wait tens of
        // seconds for the system's code assessment). Such a request is still refused (R823), as
        // soon as the start ends past the deadline.
        let deadline = Instant::now() + self.limits.time;
        let mut child = match self.command().spawn() {
            Ok(child) => child,
            Err(error) => {
                return WorkerEnd::Failed(format!("the server could not start a worker: {error}"));
            }
        };
        let (Some(stdin), Some(stdout), Some(stderr)) =
            (child.stdin.take(), child.stdout.take(), child.stderr.take())
        else {
            stop(&mut child);
            return WorkerEnd::Failed("the worker's pipes were not opened".to_owned());
        };
        std::thread::scope(|scope| {
            // The request is written on a thread of its own, so a worker that never reads it
            // cannot hold the server past the deadline.
            scope.spawn(move || feed(stdin, request));
            let (closed, on_close) = mpsc::channel();
            let answer = scope.spawn(move || {
                let captured = capture(stdout, MAX_ANSWER_BYTES, false);
                let _ = closed.send(());
                captured
            });
            let errors = scope.spawn(move || capture(stderr, STDERR_TAIL_BYTES, true));
            let ended = supervise(&mut child, deadline, &on_close);
            // These joins are outside the time limit: a reader ends when every holder of its
            // pipe's write end is gone. That is the worker alone, which starts no process of
            // its own (the one planted fault that starts one, `kill`, gives it no stdio), so
            // both readers end with it. A worker that left a process holding its stdout open
            // would hold the server past the limit until that process ended (25.2 s against a
            // 5 s limit, with a hand-built worker, in F3's first review).
            let answer = answer.join().unwrap_or_default();
            let errors = errors.join().unwrap_or_default();
            self.classify(ended, answer, &errors.bytes, id)
        })
    }

    /// What a worker's end means for its request.
    fn classify(&self, ended: Ended, answer: Captured, stderr: &[u8], id: &Value) -> WorkerEnd {
        let status = match ended {
            Ended::TimedOut => {
                return WorkerEnd::Stopped(format!(
                    "it ran past the server's time limit of {} s",
                    self.limits.time.as_secs()
                ));
            }
            Ended::Unwaitable(error) => {
                return WorkerEnd::Failed(format!("the server could not wait for it: {error}"));
            }
            Ended::Exited(status) => status,
        };
        if !status.success() {
            let tail = String::from_utf8_lossy(stderr);
            // Once a worker has written the marker, any abnormal end of it is read as the heap
            // limit: a worker that met the limit, recovered (`try_reserve`) and later died some
            // other way is R823, not R824. Both refuse; only the code is less precise.
            if tail.lines().any(|line| line == heap_budget::LIMIT_MARKER) {
                return WorkerEnd::Stopped(format!(
                    "it reached the server's heap limit of {} MiB",
                    self.limits.heap_bytes / (1024 * 1024)
                ));
            }
            return WorkerEnd::Failed(format!(
                "its worker process {} before answering{}",
                how_it_ended(status),
                excerpt(&tail)
            ));
        }
        if answer.overflowed {
            return WorkerEnd::Stopped(format!(
                "its answer ran past the {} MiB the server reads",
                MAX_ANSWER_BYTES / (1024 * 1024)
            ));
        }
        if let Some(error) = answer.read_error {
            return WorkerEnd::Failed(format!("the server could not read its answer: {error}"));
        }
        match parse_answer(&answer.bytes, id) {
            Ok(answer) => WorkerEnd::Answered(answer),
            Err(why) => WorkerEnd::Failed(format!(
                "its worker process answered with something that is not a response to it: {why}"
            )),
        }
    }
}

/// Write the request to the worker and close its stdin. A write the worker does not take (it
/// died) is not an error here: how it died is what the request is answered with.
fn feed(mut stdin: impl Write, request: &[u8]) {
    let _ = stdin.write_all(request);
}

/// Read `pipe` to its end, keeping at most `cap` bytes: the first `cap`, or with `keep_tail`
/// the last. The rest is read and dropped, so a worker never blocks on a full pipe.
fn capture(mut pipe: impl Read, cap: usize, keep_tail: bool) -> Captured {
    let mut captured = Captured::default();
    let mut chunk = vec![0u8; 64 * 1024];
    loop {
        let read = match pipe.read(&mut chunk) {
            Ok(0) => break,
            Ok(read) => read,
            Err(error) if error.kind() == io::ErrorKind::Interrupted => continue,
            Err(error) => {
                captured.read_error = Some(error);
                break;
            }
        };
        if captured.bytes.len() + read <= cap {
            captured.bytes.extend_from_slice(&chunk[..read]);
        } else if keep_tail {
            captured.bytes.extend_from_slice(&chunk[..read]);
            let excess = captured.bytes.len() - cap;
            captured.bytes.drain(..excess);
        } else {
            captured.overflowed = true;
        }
    }
    captured
}

/// Wait for `child` until `deadline`, and stop it there.
fn supervise(child: &mut Child, deadline: Instant, on_close: &Receiver<()>) -> Ended {
    // A worker closes its stdout by exiting, so the server sleeps until then or the deadline,
    // and polls only from there.
    let _ = on_close.recv_timeout(deadline.saturating_duration_since(Instant::now()));
    loop {
        match child.try_wait() {
            Ok(Some(status)) => return Ended::Exited(status),
            Ok(None) => {}
            Err(error) => {
                stop(child);
                return Ended::Unwaitable(error);
            }
        }
        let now = Instant::now();
        if now >= deadline {
            stop(child);
            return Ended::TimedOut;
        }
        std::thread::sleep((deadline - now).min(Duration::from_millis(1)));
    }
}

/// Kill `child` and reap it. Errors are ignored: a child that already exited needs neither.
fn stop(child: &mut Child) {
    let _ = child.kill();
    let _ = child.wait();
}

/// How a worker process ended, in words.
fn how_it_ended(status: ExitStatus) -> String {
    #[cfg(unix)]
    {
        use std::os::unix::process::ExitStatusExt;
        if let Some(signal) = status.signal() {
            let name = match signal {
                4 => " (SIGILL)",
                6 => " (SIGABRT)",
                9 => " (SIGKILL)",
                11 => " (SIGSEGV)",
                15 => " (SIGTERM)",
                _ => "",
            };
            return format!("was ended by signal {signal}{name}");
        }
    }
    match status.code() {
        // A Windows status such as a stack overflow's is a 32-bit NTSTATUS: show it in hex too.
        Some(code) if !(0..=255).contains(&code) => {
            format!("exited with status {code} ({:#010x})", code as u32)
        }
        Some(code) => format!("exited with status {code}"),
        None => "ended without an exit status".to_owned(),
    }
}

/// The end of a worker's stderr, quoted, or nothing if it wrote none.
fn excerpt(stderr: &str) -> String {
    let trimmed = stderr.trim_end();
    if trimmed.is_empty() {
        return String::new();
    }
    let mut start = trimmed.len().saturating_sub(STDERR_EXCERPT_BYTES);
    while !trimmed.is_char_boundary(start) {
        start += 1;
    }
    format!(
        "; the end of what it wrote to stderr: {:?}",
        &trimmed[start..]
    )
}

/// The response a worker wrote, if it is exactly one well-formed JSON-RPC response to the
/// request whose id is `id`: its result, or its error.
fn parse_answer(bytes: &[u8], id: &Value) -> Result<Result<Value, RpcError>, String> {
    let text = std::str::from_utf8(bytes).map_err(|error| format!("not UTF-8 ({error})"))?;
    let mut values = serde_json::Deserializer::from_str(text).into_iter::<Value>();
    let response = match values.next() {
        None => return Err("it wrote nothing".to_owned()),
        Some(Err(error)) => return Err(format!("not JSON ({error})")),
        Some(Ok(response)) => response,
    };
    if values.next().is_some() {
        return Err("it wrote more than one value".to_owned());
    }
    let Value::Object(mut response) = response else {
        return Err("not a JSON object".to_owned());
    };
    if response.get("jsonrpc") != Some(&Value::String("2.0".to_owned())) {
        return Err("not JSON-RPC 2.0".to_owned());
    }
    if response.get("id") != Some(id) {
        return Err("it answers another request's id".to_owned());
    }
    match (response.remove("result"), response.remove("error")) {
        (Some(result), None) => Ok(Ok(result)),
        (None, Some(error)) => {
            let code = error
                .get("code")
                .and_then(Value::as_i64)
                .and_then(|code| i32::try_from(code).ok())
                .ok_or("its error has no 32-bit integer code")?;
            let message = error
                .get("message")
                .and_then(Value::as_str)
                .ok_or("its error has no message")?
                .to_owned();
            Ok(Err(RpcError {
                code,
                message,
                data: error.get("data").cloned(),
            }))
        }
        _ => Err("it carries neither or both of a result and an error".to_owned()),
    }
}

/// Run as a worker: arm the heap budget the first argument names, read one request from stdin,
/// answer it as the in-process server did (`answer` over `dispatch`, so a panic is still I001),
/// write the response to stdout, and exit.
pub(crate) fn serve_one(mut args: impl Iterator<Item = std::ffi::OsString>) -> ExitCode {
    let Some(budget) = args
        .next()
        .and_then(|arg| arg.into_string().ok())
        .and_then(|arg| arg.parse::<usize>().ok())
    else {
        eprintln!("sigil-mcp worker: the heap budget argument is missing or not a number");
        return ExitCode::from(BAD_REQUEST_EXIT);
    };
    heap_budget::arm(budget);

    // No size cap of its own: the server wrote this request from a frame it accepted (at most
    // `MAX_FRAME_BYTES`, though writing it again can lengthen it: `1e9` comes back as
    // `1000000000.0`), and the heap budget bounds what the worker holds.
    let mut input = Vec::new();
    if let Err(error) = io::stdin().lock().read_to_end(&mut input) {
        eprintln!("sigil-mcp worker: could not read the request: {error}");
        return ExitCode::from(BAD_REQUEST_EXIT);
    }
    let Job { policy, request } = match serde_json::from_slice(&input) {
        Ok(job) => job,
        Err(error) => {
            eprintln!(
                "sigil-mcp worker: the job is not a grant policy and a JSON-RPC request: {error}"
            );
            return ExitCode::from(BAD_REQUEST_EXIT);
        }
    };

    // The embedding chooses declarations once, as the server's `main` does for its own requests.
    let context = CompilerContext::default();
    let id = request.id.clone().unwrap_or(Value::Null);
    let response = answer(&request, id, &|request: &Request| {
        #[cfg(debug_assertions)]
        planted::fire_if_planted(request);
        dispatch(request, &context, &policy)
    });
    match write_response(&mut io::stdout().lock(), &response) {
        Ok(()) => ExitCode::SUCCESS,
        Err(error) => {
            eprintln!("sigil-mcp worker: could not write the answer: {error:#}");
            ExitCode::from(UNWRITTEN_ANSWER_EXIT)
        }
    }
}

/// Faults the protocol tests plant in a worker, one for each way a worker can end
/// (`crates/sigil-mcp/tests/protocol.rs`).
///
/// Not reachable in a release build: the module is compiled only where debug assertions are on,
/// which `cargo build --release` turns off, so a release binary holds neither the code nor the
/// variable's name. In a debug build it fires only when the server was started with
/// [`PLANT_ENV`] naming a fault AND the request's source is exactly [`PLANT_SOURCE`], so the
/// request after it is an ordinary one.
#[cfg(debug_assertions)]
pub(crate) mod planted {
    use std::time::Duration;

    use crate::Request;

    /// The variable that arms a fault, naming it.
    pub(crate) const PLANT_ENV: &str = "SIGIL_MCP_PLANTED_FAULT";

    /// The source text that fires an armed fault.
    pub(crate) const PLANT_SOURCE: &str = "planted fault";

    pub(crate) fn fire_if_planted(request: &Request) {
        let Ok(fault) = std::env::var(PLANT_ENV) else {
            return;
        };
        // The call as the dispatcher reads it, in either form of params, so a plant fires on
        // every spelling the server answers.
        let Ok(call) = crate::tools_call_params(&request.params) else {
            return;
        };
        let source = match &call.arguments {
            serde_json::Value::Object(arguments) => {
                arguments.get("source").and_then(serde_json::Value::as_str)
            }
            // In the array form a tool's arguments are its fields in order; `source` is the
            // first field of every tool that takes one.
            serde_json::Value::Array(arguments) => {
                arguments.first().and_then(serde_json::Value::as_str)
            }
            _ => None,
        };
        if source != Some(PLANT_SOURCE) {
            return;
        }
        match fault.as_str() {
            "panic" => panic!("planted: a panic in the worker"),
            "stack-overflow" => {
                std::hint::black_box(dive(0));
            }
            "abort" => std::process::abort(),
            "os-kill" => kill_this_process(),
            "time" => loop {
                std::thread::sleep(Duration::from_secs(1));
            },
            "heap" => {
                let mut hoard = Vec::new();
                loop {
                    hoard.push(std::hint::black_box(vec![1u8; 1 << 20]));
                }
            }
            other => panic!("`{PLANT_ENV}` names no planted fault: `{other}`"),
        }
    }

    /// Recurse until the stack runs out, 16 KiB a level.
    fn dive(depth: u64) -> u64 {
        let frame = std::hint::black_box([depth as u8; 16 * 1024]);
        if depth == u64::MAX {
            return 0;
        }
        u64::from(frame[0]) + dive(depth + 1)
    }

    /// Have the operating system kill this process, as it does under memory pressure: SIGKILL
    /// on Unix, `TerminateProcess` (through `taskkill /F`) on Windows. The killer is started
    /// with no stdio, so it holds none of the worker's pipes open.
    fn kill_this_process() -> ! {
        let pid = std::process::id().to_string();
        let mut killer = if cfg!(windows) {
            let mut command = std::process::Command::new("taskkill");
            command.args(["/F", "/PID", &pid]);
            command
        } else {
            let mut command = std::process::Command::new("kill");
            command.args(["-KILL", &pid]);
            command
        };
        let started = killer
            .stdin(std::process::Stdio::null())
            .stdout(std::process::Stdio::null())
            .stderr(std::process::Stdio::null())
            .status();
        if let Err(error) = started {
            panic!("could not plant an OS kill: {error}");
        }
        loop {
            std::thread::sleep(Duration::from_secs(1));
        }
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use serde_json::json;

    fn workers() -> Workers {
        Workers {
            program: PathBuf::from("/the/server/binary"),
            identity: None,
            limits: Limits {
                time: Duration::from_secs(120),
                heap_bytes: 1 << 30,
            },
        }
    }

    /// The worker is this binary, given the worker flag and its budget and nothing else: no
    /// shell, no source in its arguments, and the server's environment and working directory.
    #[test]
    fn a_worker_is_this_binary_with_no_source_in_its_arguments() {
        let command = workers().command();
        assert_eq!(command.get_program(), "/the/server/binary");
        let args: Vec<&std::ffi::OsStr> = command.get_args().collect();
        assert_eq!(args, [WORKER_FLAG, "1073741824"]);
        assert_eq!(
            command.get_envs().count(),
            0,
            "the environment is the server's"
        );
        assert_eq!(
            command.get_current_dir(),
            None,
            "so is the working directory"
        );
    }

    /// The worker gets the request the server parsed, field for field.
    #[test]
    fn a_request_reaches_the_worker_unchanged() {
        let sent = json!({
            "jsonrpc": "2.0", "id": 7, "method": "tools/call",
            "params": { "name": "sigil_forge", "arguments": {
                "source": "module m;\n", "grants": { "fs": ["/tmp"], "secret": ["K=v"] },
            } },
        });
        let parsed: Request = serde_json::from_value(sent.clone()).expect("a request");
        let job = JobFor {
            policy: &Policy::CallerGrants,
            request: &parsed,
        };
        let Job {
            policy,
            request: passed,
        } = serde_json::from_slice(&serde_json::to_vec(&job).expect("it serializes"))
            .expect("it parses again");
        assert_eq!(policy, Policy::CallerGrants, "and the policy beside it");
        assert_eq!(passed.id, Some(json!(7)));
        assert_eq!(passed.method, "tools/call");
        assert_eq!(passed.params, sent["params"]);
    }

    #[test]
    fn an_answer_is_used_only_when_it_is_one_response_to_this_request() {
        let id = json!(3);
        let ok = br#"{"jsonrpc":"2.0","id":3,"result":{"x":1}}
"#;
        assert_eq!(
            parse_answer(ok, &id)
                .expect("a response")
                .expect("a result"),
            json!({"x": 1})
        );
        let refused = br#"{"jsonrpc":"2.0","id":3,"error":{"code":-32602,"message":"no"}}"#;
        let error = parse_answer(refused, &id)
            .expect("a response")
            .expect_err("an error");
        assert_eq!((error.code, error.message.as_str()), (-32602, "no"));

        for (bytes, why) in [
            (&b""[..], "it wrote nothing"),
            (
                &b"{\"jsonrpc\":\"2.0\",\"id\":3,\"result\":{}"[..],
                "not JSON",
            ),
            (
                &br#"{"jsonrpc":"2.0","id":3,"result":1} {"jsonrpc":"2.0","id":3,"result":2}"#[..],
                "more than one value",
            ),
            (&br#"[1]"#[..], "not a JSON object"),
            (&br#"{"id":3,"result":1}"#[..], "not JSON-RPC 2.0"),
            (
                &br#"{"jsonrpc":"2.0","id":4,"result":1}"#[..],
                "another request's id",
            ),
            (&br#"{"jsonrpc":"2.0","id":3}"#[..], "neither or both"),
            (
                &br#"{"jsonrpc":"2.0","id":3,"result":1,"error":{}}"#[..],
                "neither or both",
            ),
            (
                &br#"{"jsonrpc":"2.0","id":3,"error":{"message":"no"}}"#[..],
                "integer code",
            ),
        ] {
            let refused = parse_answer(bytes, &id).expect_err(why);
            assert!(refused.contains(why), "{why}: {refused}");
        }
    }

    #[test]
    fn a_pipe_is_read_to_its_end_and_only_its_cap_is_kept() {
        let input = vec![b'x'; 300 * 1024];
        let head = capture(&input[..], 1000, false);
        assert!(head.overflowed && head.bytes.is_empty() && head.read_error.is_none());
        let fits = capture(&input[..100], 1000, false);
        assert!(!fits.overflowed && fits.bytes.len() == 100);

        let mut stream = vec![b'a'; 200 * 1024];
        stream.extend_from_slice(b"the last words");
        let tail = capture(&stream[..], 1000, true);
        assert_eq!(tail.bytes.len(), 1000);
        assert!(tail.bytes.ends_with(b"the last words"));
    }

    /// A limit that is set is a whole number in range, or the server does not start; unset, it
    /// is the default. (Through the real binary: `a_limit_that_cannot_be_read_stops_the_server_starting`.)
    #[test]
    fn a_limit_that_is_set_must_be_a_number_in_range() {
        let read = |value: Result<&str, std::env::VarError>| {
            read_setting("LIMIT", value.map(str::to_owned), 9, 10)
        };
        assert_eq!(read(Err(std::env::VarError::NotPresent)), Ok(9));
        assert_eq!(read(Ok("1")), Ok(1));
        assert_eq!(read(Ok("10")), Ok(10));
        for refused in ["0", "11", "-1", " 5", "5s", "", "1.5"] {
            let error = read(Ok(refused)).expect_err(refused);
            assert_eq!(
                error,
                format!("LIMIT must be a whole number from 1 to 10, got `{refused}`")
            );
        }
        let not_unicode = std::env::VarError::NotUnicode(std::ffi::OsString::from("x"));
        assert_eq!(
            read(Err(not_unicode)),
            Err("LIMIT is not valid Unicode".to_owned())
        );
    }
}
