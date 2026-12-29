//! Integration tests for the sigil-mcp JSON-RPC protocol.
//!
//! Spawns the compiled `sigil-mcp` binary, drives it over stdio with
//! line-delimited JSON-RPC messages, and asserts the responses round-trip
//! the expected envelope shape — exactly what an MCP-speaking agent
//! harness will see.

use std::io::{BufRead, BufReader, Write};
use std::process::{Child, ChildStdin, ChildStdout, Command, Stdio};

use serde_json::{Value, json};

fn binary() -> &'static str {
    env!("CARGO_BIN_EXE_sigil-mcp")
}

struct Server {
    child: Child,
    stdin: ChildStdin,
    stdout: BufReader<ChildStdout>,
    next_id: u64,
}

impl Server {
    fn spawn() -> Self {
        // The MCP test binary is built solver-off, so `sigil_forge` now fails
        // closed by default (P0: refuse to execute an unverified artifact).
        // These protocol tests exercise forge/check MECHANICS, not the solver
        // policy, so they opt into the documented override.
        // `spawn_strict` (no override) covers the fail-closed gate itself.
        //
        // They also choose their own grants (the R808 mechanics below), which a
        // server grants only when its operator opts out of the grant ceiling, so
        // they take that stated opt-out too. The default (no grants at all) and
        // a ceiling are covered under "the grant ceiling" at the end of the file.
        Self::spawn_with_env(true, &[(CALLER_GRANTS_ENV, "1")])
    }

    fn spawn_strict() -> Self {
        Self::spawn_with_override(false)
    }

    fn spawn_with_override(allow_unverified: bool) -> Self {
        Self::spawn_with_env(allow_unverified, &[])
    }

    /// A server whose environment sets `vars`, and none of the worker settings
    /// or grant-policy variables this file pins unless `vars` names it: without
    /// one, it is the server an operator gets by default, which grants nothing.
    fn spawn_with_env(allow_unverified: bool, vars: &[(&str, &str)]) -> Self {
        Self::spawn_program(binary(), allow_unverified, vars)
    }

    /// [`Server::spawn_with_env`], from the binary at `program`.
    fn spawn_program(
        program: impl AsRef<std::ffi::OsStr>,
        allow_unverified: bool,
        vars: &[(&str, &str)],
    ) -> Self {
        let mut cmd = Command::new(program);
        cmd.stdin(Stdio::piped())
            .stdout(Stdio::piped())
            .stderr(Stdio::piped());
        if allow_unverified {
            cmd.env("SIGIL_ALLOW_UNVERIFIED_CERT", "1");
        } else {
            cmd.env_remove("SIGIL_ALLOW_UNVERIFIED_CERT");
        }
        for name in [
            PLANT_ENV,
            TIME_LIMIT_ENV,
            HEAP_LIMIT_ENV,
            CEILING_ENV,
            CALLER_GRANTS_ENV,
        ] {
            cmd.env_remove(name);
        }
        cmd.envs(vars.iter().copied());
        let mut child = cmd.spawn().expect("failed to spawn sigil-mcp");
        let stdin = child.stdin.take().expect("child stdin");
        let stdout = BufReader::new(child.stdout.take().expect("child stdout"));
        Self {
            child,
            stdin,
            stdout,
            next_id: 1,
        }
    }

    fn request(&mut self, method: &str, params: Value) -> Value {
        let id = self.next_id;
        self.next_id += 1;
        let req = json!({
            "jsonrpc": "2.0",
            "id": id,
            "method": method,
            "params": params,
        });
        let line = serde_json::to_string(&req).unwrap();
        self.stdin
            .write_all(line.as_bytes())
            .expect("write request");
        self.stdin.write_all(b"\n").expect("write newline");
        self.stdin.flush().expect("flush stdin");

        let mut line = String::new();
        self.stdout.read_line(&mut line).expect("read response");
        let response: Value = serde_json::from_str(line.trim())
            .unwrap_or_else(|e| panic!("response was not valid JSON: {e}\nline: {line}"));
        assert_eq!(response["jsonrpc"], "2.0");
        assert_eq!(response["id"], id);
        response
    }

    fn call_tool(&mut self, name: &str, arguments: Value) -> Value {
        let response = self.request(
            "tools/call",
            json!({
                "name": name,
                "arguments": arguments,
            }),
        );
        let text = response["result"]["content"][0]["text"]
            .as_str()
            .unwrap_or_else(|| {
                panic!("tool {name} did not return a text content item: {response}")
            });
        serde_json::from_str(text)
            .unwrap_or_else(|e| panic!("tool {name} text was not valid JSON: {e}\ntext: {text}"))
    }

    fn shutdown(mut self) {
        // Closing stdin causes the server's read loop to exit cleanly.
        drop(self.stdin);
        let _ = self.child.wait();
    }
}

// ── initialize / tools/list ─────────────────────────────────────────────────

#[test]
fn initialize_returns_server_info() {
    let mut server = Server::spawn();
    let response = server.request("initialize", json!({}));
    let result = &response["result"];
    assert_eq!(result["protocolVersion"], "2024-11-05");
    assert_eq!(result["serverInfo"]["name"], "sigil-mcp");
    assert!(result["capabilities"]["tools"].is_object());
    server.shutdown();
}

#[test]
fn tools_list_returns_four_tools() {
    let mut server = Server::spawn();
    let response = server.request("tools/list", json!({}));
    let tools = response["result"]["tools"]
        .as_array()
        .expect("tools must be an array");
    let names: Vec<&str> = tools.iter().map(|t| t["name"].as_str().unwrap()).collect();
    assert_eq!(
        names,
        &[
            "sigil_check",
            "sigil_forge",
            "sigil_lookup_error",
            "sigil_inspect_uses",
        ]
    );
    // Each tool must have an inputSchema with `type: "object"`.
    for tool in tools {
        assert_eq!(tool["inputSchema"]["type"], "object");
    }
    server.shutdown();
}

// ── sigil_check ────────────────────────────────────────────────────────────

#[test]
fn sigil_check_success_envelope() {
    let mut server = Server::spawn();
    let envelope = server.call_tool(
        "sigil_check",
        json!({
            "source": "module sigil; fn boot() -> i64 { return 42; }"
        }),
    );
    // Phase 5a-1.5: schema bumped to v2 with timing field.
    assert_eq!(envelope["schema_version"], 2);
    assert_eq!(envelope["status"], "ok");
    assert_eq!(envelope["command"], "check");
    assert_eq!(envelope["data"]["primary_module"], "sigil");
    assert!(envelope["data"]["wasm_inner_bytes"].as_u64().unwrap() > 0);
    // I17: timing must be present on every compile-tool response.
    let timing = &envelope["data"]["timing"];
    assert!(
        timing["check_ms"].is_number(),
        "expected data.timing.check_ms"
    );
    assert!(timing["modules_seen"].is_number());
    assert!(timing["sigs_built"].is_number());
    assert_eq!(timing["partial"], false);
    server.shutdown();
}

#[test]
fn sigil_check_error_envelope_carries_timing_with_partial_true() {
    let mut server = Server::spawn();
    let envelope = server.call_tool(
        "sigil_check",
        json!({
            "source": "module sigil; fn boot() -> bool { return ready; }"
        }),
    );
    assert_eq!(envelope["status"], "error");
    // I17: error envelopes also carry timing, with partial: true.
    let timing = &envelope["data"]["timing"];
    assert!(timing["check_ms"].is_number());
    assert_eq!(timing["partial"], true);
    server.shutdown();
}

#[test]
fn sigil_inspect_uses_returns_real_use_decls_only() {
    let mut server = Server::spawn();
    let envelope = server.call_tool(
        "sigil_inspect_uses",
        json!({
            "source": r#"
module helpers; pub fn h() -> i64 { return 1; }
module main;
use sigil::helpers;
fn boot() -> i64 { return 0; }
"#,
        }),
    );
    assert_eq!(envelope["status"], "ok");
    assert_eq!(envelope["command"], "inspect_uses");
    let modules = &envelope["data"]["modules"];
    let main_imports = modules["main"].as_array().expect("main entry");
    assert_eq!(main_imports.len(), 1);
    assert_eq!(main_imports[0], "helpers");
    let helpers_imports = modules["helpers"].as_array().expect("helpers entry");
    assert!(helpers_imports.is_empty());
    server.shutdown();
}

#[test]
fn sigil_inspect_uses_ignores_commented_out_use() {
    // The classic regex-fooling case (AP18). A regex matcher would
    // accept this; the parse-aware tool does not.
    let mut server = Server::spawn();
    let envelope = server.call_tool(
        "sigil_inspect_uses",
        json!({
            "source": r#"
module helpers; pub fn h() -> i64 { return 1; }
module main;
// use sigil::helpers;
fn boot() -> i64 { return 0; }
"#,
        }),
    );
    assert_eq!(envelope["status"], "ok");
    let main_imports = envelope["data"]["modules"]["main"]
        .as_array()
        .expect("main entry");
    assert!(
        main_imports.is_empty(),
        "commented-out `use` must NOT appear; got: {main_imports:?}"
    );
    server.shutdown();
}

#[test]
fn sigil_check_error_envelope_carries_structured_diagnostics() {
    let mut server = Server::spawn();
    let envelope = server.call_tool(
        "sigil_check",
        json!({
            "source": "module sigil; fn boot() -> bool { return ready; }"
        }),
    );
    assert_eq!(envelope["status"], "error");
    let diagnostics = envelope["diagnostics"].as_array().unwrap();
    assert!(!diagnostics.is_empty());
    let first = &diagnostics[0];
    assert_eq!(first["code"], "T060");
    assert_eq!(first["title"], "Undefined local");
    assert!(first["hint"].is_string());
    assert_eq!(first["doc_url"], "sigil://errors/T060");
    assert!(first["location"]["line"].as_u64().unwrap() >= 1);
    server.shutdown();
}

// ── sigil_lookup_error ─────────────────────────────────────────────────────

#[test]
fn sigil_lookup_error_returns_registry_entry() {
    let mut server = Server::spawn();
    let envelope = server.call_tool("sigil_lookup_error", json!({ "code": "R001" }));
    assert_eq!(envelope["status"], "ok");
    assert_eq!(envelope["data"]["code"], "R001");
    assert_eq!(
        envelope["data"]["title"],
        "Outer-ring code cannot own capabilities"
    );
    assert!(envelope["data"]["default_hint"].is_string());
    assert_eq!(envelope["data"]["doc_url"], "sigil://errors/R001");
    assert_eq!(envelope["data"]["category"], "Ring");
    server.shutdown();
}

#[test]
fn sigil_lookup_error_unknown_code_returns_error_envelope() {
    let mut server = Server::spawn();
    let envelope = server.call_tool("sigil_lookup_error", json!({ "code": "X999" }));
    assert_eq!(envelope["status"], "error");
    let diagnostics = envelope["diagnostics"].as_array().unwrap();
    assert!(diagnostics[0]["message"].as_str().unwrap().contains("X999"));
    server.shutdown();
}

#[test]
fn sigil_lookup_error_suggests_near_codes_on_miss() {
    let mut server = Server::spawn();
    // `t071` is a case-typo of the real code T071 (edit distance 1); the miss
    // should return a Levenshtein-ranked did-you-mean list, not a dead end.
    let envelope = server.call_tool("sigil_lookup_error", json!({ "code": "t071" }));
    assert_eq!(envelope["status"], "error");
    let suggestions = envelope["did_you_mean"]
        .as_array()
        .expect("did_you_mean array present on a near-miss");
    let codes: Vec<&str> = suggestions.iter().filter_map(|v| v.as_str()).collect();
    assert!(
        codes.contains(&"T071"),
        "expected T071 in did_you_mean, got {codes:?}"
    );
    // A garbage code with no near neighbour returns an empty (but present) list.
    let far = server.call_tool("sigil_lookup_error", json!({ "code": "ZZZZZZ" }));
    assert_eq!(far["status"], "error");
    assert_eq!(
        far["did_you_mean"].as_array().expect("array present").len(),
        0
    );
    server.shutdown();
}

// ── sigil_forge ────────────────────────────────────────────────────────────

#[test]
fn sigil_forge_runs_a_trivial_tool() {
    let mut server = Server::spawn();
    let envelope = server.call_tool(
        "sigil_forge",
        json!({
            "source": "module tool; pub fn tool_main(input_ptr: i64, input_len: i64) -> i64 { return 0; }",
            "input": ""
        }),
    );
    assert_eq!(envelope["status"], "ok");
    assert_eq!(envelope["command"], "forge");
    assert_eq!(envelope["data"]["output_bytes"], 0);
    assert!(envelope["data"]["wasm_bytes"].as_u64().unwrap() > 0);
    server.shutdown();
}

#[test]
fn sigil_forge_rejects_oversized_source() {
    // P2: the advertised 64 KB tool-source cap must be enforced at the MCP entry
    // point (via compile_tool_with_limits), not merely bounded by the 8 MiB JSON
    // frame. A ~70 KB source must fail with S001 before compilation/execution.
    let mut server = Server::spawn();
    let big = format!(
        "module tool; pub fn tool_main(input_ptr: i64, input_len: i64) -> i64 {{ {} return 0; }}",
        "let _x: i64 = 0;\n".repeat(4200) // ~70 KB body, over the 64 KB cap
    );
    let envelope = server.call_tool("sigil_forge", json!({ "source": big, "input": "" }));
    assert_eq!(
        envelope["status"], "error",
        "oversized source must be rejected"
    );
    let diagnostics = envelope["diagnostics"].as_array().unwrap();
    assert!(
        diagnostics.iter().any(|d| d["code"] == "S001"),
        "expected S001 (source exceeds size cap); got {diagnostics:?}"
    );
    server.shutdown();
}

#[test]
fn sigil_check_rejects_oversized_source() {
    // P2 (post-512 review): the 64 KB cap must cover sigil_check too — otherwise
    // an ~8 MiB frame drives the full compile pipeline, side-stepping the cap by
    // choosing `check` instead of `forge`.
    let mut server = Server::spawn();
    let big = format!(
        "module tool; pub fn tool_main(input_ptr: i64, input_len: i64) -> i64 {{ {} return 0; }}",
        "let _x: i64 = 0;\n".repeat(4200) // ~70 KB, over the 64 KB cap
    );
    let envelope = server.call_tool("sigil_check", json!({ "source": big }));
    assert_eq!(
        envelope["status"], "error",
        "oversized check must be rejected"
    );
    let diagnostics = envelope["diagnostics"].as_array().unwrap();
    assert!(
        diagnostics.iter().any(|d| d["code"] == "S001"),
        "expected S001 from sigil_check; got {diagnostics:?}"
    );
    server.shutdown();
}

#[test]
fn sigil_inspect_uses_rejects_oversized_source() {
    // P2 (post-512 review): the same cap must cover sigil_inspect_uses (parser).
    let mut server = Server::spawn();
    let big = format!(
        "module tool; pub fn tool_main(input_ptr: i64, input_len: i64) -> i64 {{ {} return 0; }}",
        "let _x: i64 = 0;\n".repeat(4200)
    );
    let envelope = server.call_tool("sigil_inspect_uses", json!({ "source": big }));
    assert_eq!(
        envelope["status"], "error",
        "oversized inspect_uses must be rejected"
    );
    let diagnostics = envelope["diagnostics"].as_array().unwrap();
    assert!(
        diagnostics.iter().any(|d| d["code"] == "S001"),
        "expected S001 from sigil_inspect_uses; got {diagnostics:?}"
    );
    server.shutdown();
}

#[test]
fn sigil_forge_fails_closed_when_not_solver_verified() {
    // P0: a solver-off build must REFUSE to execute a tool rather than run code
    // whose Z3 flow-sensitive obligations were never discharged. `spawn_strict`
    // omits the SIGIL_ALLOW_UNVERIFIED_CERT override, so the gate is live. Even
    // a trivial, cleanly-compiling tool must be refused: a solver-off build
    // discharged NO capability-flow / refinement obligations, so
    // `solver_verified` is false regardless of the tool's content — which is
    // exactly why the audit's refinement-violating tool executed unchecked
    // before this gate existed.
    //
    // The gate's contract is a biconditional on the freshly-derived witness
    // (the server gates on `compile_result.solver_verified`), and which side
    // this build is on depends on feature resolution: CI's
    // `--no-default-features` lane is solver-off, but a plain local
    // `cargo test --workspace` unifies the workspace's default features and
    // links a solver-on compiler. Probe the SAME linked sigil-compiler the
    // server binary was built against — one cargo invocation resolves features
    // once for both binaries — and assert the branch the witness selects.
    let source =
        "module tool; pub fn tool_main(input_ptr: i64, input_len: i64) -> i64 { return 0; }";
    // Named to dodge the ET-M3 fence (`solver_verified_has_exactly_one_assignment_site`):
    // this is a READ of the witness, and the binding must not match the
    // fence's `solver_verified =` needle.
    let solver_verified_witness =
        sigil_compiler::compile_tool_with_limits(source, &sigil_compiler::CompileLimits::default())
            .expect("trivial tool must compile in the witness probe")
            .solver_verified;

    let mut server = Server::spawn_strict();
    let envelope = server.call_tool("sigil_forge", json!({ "source": source, "input": "" }));
    if solver_verified_witness {
        assert_eq!(
            envelope["status"], "ok",
            "a solver-verified build must forge without the override: {envelope}"
        );
    } else {
        assert_eq!(
            envelope["status"], "error",
            "solver-off forge must fail closed"
        );
        let diagnostics = envelope["diagnostics"].as_array().unwrap();
        assert!(
            diagnostics.iter().any(|d| d["code"] == "R817"),
            "expected R817 (not solver-verified); got {diagnostics:?}"
        );
    }
    server.shutdown();
}

#[test]
fn sigil_forge_compile_failure_returns_diagnostics() {
    let mut server = Server::spawn();
    let envelope = server.call_tool(
        "sigil_forge",
        json!({
            "source": "module tool; fn helper() -> i64 { return 0; }"
        }),
    );
    // Tool source is missing `pub fn tool_main` — should fail compile gate (S002).
    assert_eq!(envelope["status"], "error");
    let diagnostics = envelope["diagnostics"].as_array().unwrap();
    assert!(diagnostics.iter().any(|d| d["code"] == "S002"));
    server.shutdown();
}

// ── agent loop pattern ─────────────────────────────────────────────────────
//
// These tests don't exercise a single tool — they exercise the *sequence*
// an LLM agent harness runs over the lifetime of a single forge task:
//   1. agent generates initial source
//   2. agent calls sigil_check → reads diagnostics → fixes → loops
//   3. agent (optionally) calls sigil_lookup_error to learn more about a code
//   4. agent calls sigil_forge to actually execute under user-approved grants
//
// Treat them as worked examples for harness authors.

/// The full happy-path loop: broken source → diagnostic → fix → success → forge.
///
/// This mirrors what an agent harness does for one task: keep iterating on
/// the source using structured feedback until `sigil_check` returns
/// `status: ok`, then call `sigil_forge` to execute.
#[test]
fn agent_loop_iterates_from_diagnostic_to_forge() {
    let mut server = Server::spawn();

    // Attempt 1 — agent emits source with a typo (`ready` is not in scope).
    let attempt1 = server.call_tool(
        "sigil_check",
        json!({
            "source": r#"
                module tool;
                pub fn tool_main(input_ptr: i64, input_len: i64) -> i64 {
                    return ready;
                }
            "#
        }),
    );
    assert_eq!(attempt1["status"], "error");
    let diag = &attempt1["diagnostics"][0];
    // Diagnostic code drives the agent's fix.
    assert_eq!(diag["code"], "T060");
    assert_eq!(diag["title"], "Undefined local");
    assert!(diag["hint"].is_string());

    // Attempt 2 — agent reads code + hint, replaces `ready` with `0`.
    let attempt2 = server.call_tool(
        "sigil_check",
        json!({
            "source": r#"
                module tool;
                pub fn tool_main(input_ptr: i64, input_len: i64) -> i64 {
                    return 0;
                }
            "#
        }),
    );
    assert_eq!(attempt2["status"], "ok");

    // Now the agent forges (executes) the verified source.
    let forge = server.call_tool(
        "sigil_forge",
        json!({
            "source": r#"
                module tool;
                pub fn tool_main(input_ptr: i64, input_len: i64) -> i64 {
                    return 0;
                }
            "#,
            "input": ""
        }),
    );
    assert_eq!(forge["status"], "ok");
    assert_eq!(forge["data"]["output_bytes"], 0);

    server.shutdown();
}

/// Ring-violation loop: agent gets R001, looks up the code for context,
/// rewrites by dropping the owned capability, and verifies the rewrite
/// passes.
///
/// This exercises the path an agent takes when it doesn't know what a code
/// means: call `sigil_lookup_error` for the title + canonical fix recipe,
/// then re-emit.
#[test]
fn agent_loop_uses_lookup_error_for_context() {
    let mut server = Server::spawn();

    let attempt1 = server.call_tool(
        "sigil_check",
        json!({
            "source": "#[ring(outer)] module ext; cap type Token {} fn bad(t: Token) -> i64 { return 0; }"
        }),
    );
    assert_eq!(attempt1["status"], "error");
    assert_eq!(attempt1["diagnostics"][0]["code"], "R001");

    // Agent looks up the code to confirm the fix recipe.
    let lookup = server.call_tool("sigil_lookup_error", json!({ "code": "R001" }));
    assert_eq!(lookup["status"], "ok");
    assert!(
        lookup["data"]["default_hint"]
            .as_str()
            .unwrap()
            .contains("in an inner-ring module")
    );

    // Agent rewrites: drop the cap parameter entirely (simplest fix that
    // resolves R001 in this synthetic example — a real agent would more
    // likely move the code that owns the capability into an inner-ring
    // module, since a `grant` cannot carry it across the ring boundary).
    let attempt2 = server.call_tool(
        "sigil_check",
        json!({
            "source": "#[ring(outer)] module ext; cap type Token {} fn bad() -> i64 { return 0; }"
        }),
    );
    assert_eq!(attempt2["status"], "ok");

    server.shutdown();
}

/// Forge with an actual byte-level transformation (reverse a small input)
/// to exercise the full compile + execute + readback path through the MCP.
///
/// Demonstrates that the `output_text` field round-trips through the
/// envelope correctly.
#[test]
fn agent_loop_forge_returns_output_bytes() {
    let mut server = Server::spawn();

    // A tool that copies its input through unchanged. Exercises alloc,
    // load8, store8, and the packed-pointer return ABI.
    let source = r#"
        module tool;
        pub fn tool_main(input_ptr: i64, input_len: i64) -> i64 ! { Alloc } {
            let out_ptr = alloc(input_len);
            let mut i: i64 = 0;
            while i < input_len {
                let b = load8(input_ptr + i);
                store8(out_ptr + i, b);
                i = i + 1;
            }
            return out_ptr * 4294967296 + input_len;
        }
    "#;

    let forge = server.call_tool(
        "sigil_forge",
        json!({
            "source": source,
            "input": "hello"
        }),
    );
    assert_eq!(forge["status"], "ok", "envelope: {forge}");
    assert_eq!(forge["data"]["output_text"], "hello");
    assert_eq!(forge["data"]["output_bytes"], 5);
    assert!(forge["data"]["fuel_consumed"].as_u64().unwrap() > 0);

    server.shutdown();
}

// ── error handling ─────────────────────────────────────────────────────────

#[test]
fn unknown_method_returns_method_not_found() {
    let mut server = Server::spawn();
    let response = server.request("nope/nope", json!({}));
    let error = &response["error"];
    assert_eq!(error["code"], -32601);
    assert!(error["message"].as_str().unwrap().contains("nope/nope"));
    server.shutdown();
}

#[test]
fn malformed_tool_args_return_invalid_params() {
    let mut server = Server::spawn();
    // sigil_check requires `source: string` — pass an integer instead.
    let response = server.request(
        "tools/call",
        json!({
            "name": "sigil_check",
            "arguments": { "source": 42 }
        }),
    );
    let error = &response["error"];
    assert_eq!(error["code"], -32602);
    server.shutdown();
}

// ── IR-01 classes a, h, k (audit 2026-11-10) ────────────────────────────────

/// The three inputs with which a parser or lexer fault ended this server: an
/// impl block cut after `pub` (the parser read past its last token), 2,281
/// nested f-strings (the lexer recursed once per level) and 121 nested
/// constructors (a legal depth whose descent outgrew the main thread). Each
/// request is now answered with the diagnostics its source deserves, none of
/// them an internal error, and the server answers the request after it.
#[test]
fn the_audits_parser_and_lexer_inputs_are_answered_and_the_server_goes_on() {
    let nest = |open: &str, close: &str, levels: usize| {
        format!(
            "module m;\nenum E {{ V(i64), N }}\nfn f(x: i64, b: bool) -> i64 {{\nlet y = {}1{};\nreturn 0;\n}}\n",
            open.repeat(levels),
            close.repeat(levels)
        )
    };
    let cases: Vec<(&str, String, Vec<&str>)> = vec![
        (
            "a: impl block cut after `pub`",
            "module m;\nimpl T { pub".to_string(),
            vec!["P012", "P001"],
        ),
        (
            "h: 2,281 nested f-strings",
            nest("f\"{", "}\"", 2_281),
            vec!["S007", "P001"],
        ),
        (
            // Under the nesting cap, so it reaches the type checker: every
            // level but the innermost passes an `E` where `V` takes an `i64`.
            "k: 121 nested constructors",
            nest("E::V(", ")", 121),
            vec!["T071"; 120],
        ),
    ];
    let healthy =
        "module tool; pub fn tool_main(input_ptr: i64, input_len: i64) -> i64 { return 0; }";

    let mut server = Server::spawn();
    for (name, source, expected) in cases {
        let envelope = server.call_tool("sigil_check", json!({ "source": &source }));
        assert_eq!(envelope["status"], "error", "{name}");
        let codes: Vec<&str> = envelope["diagnostics"]
            .as_array()
            .unwrap_or_else(|| panic!("{name}: no diagnostics array: {envelope}"))
            .iter()
            .map(|d| d["code"].as_str().expect("a diagnostic code"))
            .collect();
        assert_eq!(codes, expected, "{name}");

        let next = server.call_tool("sigil_check", json!({ "source": healthy }));
        assert_eq!(
            next["status"], "ok",
            "{name}: the server must answer the next request"
        );

        // `sigil_inspect_uses` runs the parser on the same source: the same
        // parse diagnostics, and none where the fault lay past the parser
        // (class k). Until F1's review it parsed under the synthetic source
        // id, so a parse diagnostic that carries an edit tripped a debug
        // assertion in the JSON emitter and the tool answered I001.
        let parse_only: Vec<&str> = expected
            .iter()
            .copied()
            .filter(|code| code.starts_with('P') || code.starts_with('S'))
            .collect();
        let inspected = server.call_tool("sigil_inspect_uses", json!({ "source": source }));
        let inspected_codes: Vec<&str> = inspected["diagnostics"]
            .as_array()
            .map(|all| {
                all.iter()
                    .map(|d| d["code"].as_str().expect("a diagnostic code"))
                    .collect()
            })
            .unwrap_or_default();
        assert_eq!(inspected_codes, parse_only, "{name}: sigil_inspect_uses");
        assert_eq!(
            inspected["status"],
            if parse_only.is_empty() { "ok" } else { "error" },
            "{name}: sigil_inspect_uses"
        );
    }

    // The smallest input that did it: a missing `;`, whose P001 carries the
    // edit that inserts one.
    let missing_semicolon = "module m;\nfn f() -> i64 { return 1 }\n";
    let inspected = server.call_tool("sigil_inspect_uses", json!({ "source": missing_semicolon }));
    assert_eq!(inspected["status"], "error");
    let codes: Vec<&str> = inspected["diagnostics"]
        .as_array()
        .expect("diagnostics")
        .iter()
        .map(|d| d["code"].as_str().expect("a diagnostic code"))
        .collect();
    assert_eq!(codes, ["P001"]);
    assert!(
        inspected["diagnostics"][0]["suggested_edits"].is_array(),
        "the edit must reach the agent: {inspected}"
    );
    server.shutdown();
}

// ── grant roots (handed over by cars H2 and H3, 2026-11-10) ────────────────

const TRIVIAL_TOOL: &str =
    "module tool; pub fn tool_main(input_ptr: i64, input_len: i64) -> i64 { return 0; }";

/// The exact codes of a forge of the trivial tool under `grants`, with the
/// first diagnostic's message.
fn forge_under(server: &mut Server, grants: Value) -> (String, Vec<String>, String) {
    let envelope = server.call_tool(
        "sigil_forge",
        json!({ "source": TRIVIAL_TOOL, "input": "", "grants": grants }),
    );
    let diagnostics = envelope["diagnostics"]
        .as_array()
        .cloned()
        .unwrap_or_default();
    let codes = diagnostics
        .iter()
        .map(|d| d["code"].as_str().expect("a diagnostic code").to_string())
        .collect();
    let message = diagnostics
        .first()
        .and_then(|d| d["message"].as_str())
        .unwrap_or_default()
        .to_string();
    (
        envelope["status"].as_str().expect("a status").to_string(),
        codes,
        message,
    )
}

/// A grant root that does not resolve to an existing directory is refused
/// before the tool runs. Until 2026-11-11 the server kept the raw path when
/// `canonicalize` failed, so the forge ran with a grant that granted nothing
/// (and, for the empty root, the runtime's prefix test once granted
/// everything: HB-03). Between a grant that silently does nothing and a
/// refusal, refuse.
#[test]
fn a_grant_root_that_does_not_resolve_to_a_directory_is_refused() {
    let missing =
        std::env::temp_dir().join(format!("sigil-mcp-no-such-dir-{}", std::process::id()));
    let missing = missing.to_str().expect("a UTF-8 temp path").to_string();
    // A path that resolves, to a file: this test binary.
    let a_file = std::env::current_exe().expect("the test binary's path");
    let a_file = a_file.to_str().expect("a UTF-8 path").to_string();
    // A directory that exists.
    let existing = std::env::temp_dir();
    let existing = existing.to_str().expect("a UTF-8 temp path");

    // What each refusal says. A root that does not resolve quotes the OS's own
    // error, which differs by platform, so that message is pinned around it.
    enum Says {
        Exactly(String),
        Unresolved {
            category: &'static str,
            root: String,
        },
    }
    let unresolved = |category: &'static str, root: &str| Says::Unresolved {
        category,
        root: root.to_string(),
    };
    let not_a_directory = |category: &str, root: &str| {
        Says::Exactly(format!(
            "grant `{category}` root `{root}` is not a directory; a grant root must name one"
        ))
    };
    let no_separator = |category: &str, entry: &str| {
        Says::Exactly(format!(
            "grant `{category}` requires NAMESPACE=DIR, got `{entry}`"
        ))
    };
    let empty_half = |category: &str, entry: &str| {
        Says::Exactly(format!(
            "grant `{category}` requires a non-empty NAMESPACE and DIR, got `{entry}`"
        ))
    };
    let refused: Vec<(Value, Says)> = vec![
        (json!({ "fs": [missing] }), unresolved("fs", &missing)),
        (
            json!({ "fs_write": [missing] }),
            unresolved("fs_write", &missing),
        ),
        (
            json!({ "kv": [format!("ns={missing}")] }),
            unresolved("kv", &missing),
        ),
        (
            json!({ "kv_write": [format!("ns={missing}")] }),
            unresolved("kv_write", &missing),
        ),
        (json!({ "fs": [""] }), unresolved("fs", "")),
        (json!({ "fs": [a_file] }), not_a_directory("fs", &a_file)),
        (
            json!({ "fs_write": [a_file] }),
            not_a_directory("fs_write", &a_file),
        ),
        (
            json!({ "kv": [format!("ns={a_file}")] }),
            not_a_directory("kv", &a_file),
        ),
        // A kv descriptor that is not `NAMESPACE=DIR` (F1 review 1, S1). These
        // five were dropped, and the forge answered `ok` with the grant gone;
        // `sigil forge` refuses each, in these words.
        (json!({ "kv": ["ns="] }), empty_half("kv", "ns=")),
        (
            json!({ "kv": [format!("={existing}")] }),
            empty_half("kv", &format!("={existing}")),
        ),
        (json!({ "kv": ["nodir"] }), no_separator("kv", "nodir")),
        (
            json!({ "kv_write": ["ns="] }),
            empty_half("kv_write", "ns="),
        ),
        (
            json!({ "kv_write": [existing] }),
            no_separator("kv_write", existing),
        ),
    ];

    let mut server = Server::spawn();
    for (grants, says) in refused {
        let (status, codes, message) = forge_under(&mut server, grants.clone());
        assert_eq!(status, "error", "{grants}");
        assert_eq!(codes, ["R808"], "{grants}");
        match says {
            Says::Exactly(expected) => assert_eq!(message, expected, "{grants}"),
            Says::Unresolved { category, root } => {
                let before = format!(
                    "grant `{category}` root `{root}` does not resolve to an existing directory ("
                );
                assert!(
                    message.starts_with(&before)
                        && message.ends_with("); a grant root must name one"),
                    "{grants}: {message}"
                );
            }
        }
    }

    // Controls: a directory that exists, absolute or relative, is still granted.
    for grants in [
        json!({ "fs": [existing] }),
        json!({ "fs_write": [existing] }),
        json!({ "kv": [format!("ns={existing}")], "kv_write": [format!("ns={existing}")] }),
        json!({ "fs": ["."] }),
        json!({}),
    ] {
        let (status, codes, _) = forge_under(&mut server, grants.clone());
        assert_eq!((status.as_str(), codes.len()), ("ok", 0), "{grants}");
    }
    server.shutdown();
}

/// R808 is what an agent reads when its grant set is refused, so its title
/// and hint must describe every refusal that carries it, and the server must
/// not keep a second copy of them: the envelope's are the registry's.
#[test]
fn a_refused_grant_set_carries_the_registrys_wording() {
    let mut server = Server::spawn();
    let registry = server.call_tool("sigil_lookup_error", json!({ "code": "R808" }));
    assert_eq!(registry["status"], "ok");
    let title = registry["data"]["title"].as_str().expect("a title");
    let hint = registry["data"]["default_hint"].as_str().expect("a hint");
    // What the server reports is the compiler's registry entry, whole.
    let entry = sigil_compiler::diagnostics::registry::lookup(sigil_compiler::codes::R808)
        .expect("R808 is registered");
    assert_eq!(title, entry.title);
    assert_eq!(hint, entry.default_hint);
    // And that entry speaks of a refusal, not only of the cap it once named.
    assert_eq!(title, "I/O grant set refused before the tool ran");

    let too_many: Vec<String> = (0..257).map(|_| ".".to_string()).collect();
    for grants in [
        json!({ "fs": ["/sigil-mcp/no/such/dir"] }),
        json!({ "fs": too_many }),
    ] {
        let envelope = server.call_tool(
            "sigil_forge",
            json!({ "source": TRIVIAL_TOOL, "input": "", "grants": grants }),
        );
        assert_eq!(envelope["status"], "error");
        let diagnostic = &envelope["diagnostics"][0];
        assert_eq!(diagnostic["code"], "R808");
        assert_eq!(diagnostic["title"], title);
        assert_eq!(diagnostic["hint"], hint);
        assert_eq!(envelope["data"]["timing"]["partial"], true);
    }
    server.shutdown();
}

// ── the entry rule in sigil_check (handed over by car H3, 2026-11-10) ───────

/// `sigil_check` is what an agent runs before `sigil_forge`, so it must not
/// pass an entry the forge refuses. It applies the forge's entry rule through
/// the compiler's one function for it (`tool_entry_capabilities`, as
/// single-file `sigil check` does): a `tool_main` the forge cannot call, or
/// will not run because its result is declared above `@Public` (the label
/// rule every host applies, HB-02), is S002 from `sigil_check` too, and an
/// entry it can call is reported with the capability types the host would
/// have to grant.
#[test]
fn sigil_check_applies_the_forges_entry_rule() {
    let refused = [
        "module tool;\npub fn tool_main(input_ptr: i64, input_len: i64, extra: i64) -> i64 { return extra; }\n",
        "module tool;\npub fn tool_main(input_ptr: i64) -> i64 { return 0; }\n",
        "module tool;\npub fn tool_main(input_ptr: i64, input_len: i64) -> bool { return true; }\n",
        "module tool;\npub fn tool_main(input_ptr: bool, input_len: i64) -> i64 { return 0; }\n",
        "module tool;\npub fn tool_main(input_ptr: i64, input_len: i64) -> i64 @Secret { return 0; }\n",
    ];
    let mut server = Server::spawn();
    for source in refused {
        // The two tools agree, and `sigil_check` says it first.
        for tool in ["sigil_check", "sigil_forge"] {
            let envelope = server.call_tool(tool, json!({ "source": source, "input": "" }));
            assert_eq!(envelope["status"], "error", "{tool}: {source}");
            let codes: Vec<&str> = envelope["diagnostics"]
                .as_array()
                .unwrap_or_else(|| panic!("{tool}: no diagnostics array: {envelope}"))
                .iter()
                .map(|d| d["code"].as_str().expect("a diagnostic code"))
                .collect();
            assert_eq!(codes, ["S002"], "{tool}: {source}");
        }
    }

    // Entries the forge can call pass, and say what the host must grant:
    // nothing for the canonical ABI, each capability parameter in order, and
    // `null` for a module that exports no `tool_main` at all.
    let accepted = [
        (TRIVIAL_TOOL, json!([])),
        (
            "module tool;\ncap type Extra {}\npub fn tool_main(input_ptr: i64, input_len: i64, e: Extra) -> i64 { return 0; }\n",
            json!(["Extra"]),
        ),
        (
            "module sigil;\nfn boot() -> i64 { return 0; }\n",
            json!(null),
        ),
    ];
    for (source, entry_caps) in accepted {
        let envelope = server.call_tool("sigil_check", json!({ "source": source }));
        assert_eq!(envelope["status"], "ok", "{source}: {envelope}");
        assert_eq!(envelope["data"]["entry_caps"], entry_caps, "{source}");
    }
    server.shutdown();
}

// ── each request that takes source runs in a worker (car F3, 2026-11-12) ─────

/// The variable that arms a planted fault in a worker, and the source text
/// that fires it (`worker::planted` in the server; debug builds only).
const PLANT_ENV: &str = "SIGIL_MCP_PLANTED_FAULT";
const PLANT_SOURCE: &str = "planted fault";

/// The server's limits, as an operator sets them.
const TIME_LIMIT_ENV: &str = "SIGIL_MCP_TIME_LIMIT_SECS";
const HEAP_LIMIT_ENV: &str = "SIGIL_MCP_HEAP_LIMIT_MIB";

/// The server's grant policy, as an operator sets it (`ceiling` in the server):
/// the file that holds the ceiling, and the opt-out that grants a request
/// whatever it asks for.
const CEILING_ENV: &str = "SIGIL_MCP_GRANT_CEILING";
const CALLER_GRANTS_ENV: &str = "SIGIL_MCP_ALLOW_CALLER_GRANTS";

/// The codes and the first message of a tool response's envelope, which must
/// be the tools' error envelope with `isError: true`.
fn refusal_of(response: &Value, command: &str) -> (Vec<String>, String) {
    // A response that is not a refusal can be tens of megabytes: quote its start.
    let quoted: String = response.to_string().chars().take(600).collect();
    assert_eq!(response["result"]["isError"], true, "{quoted}");
    let text = response["result"]["content"][0]["text"]
        .as_str()
        .unwrap_or_else(|| panic!("no text envelope: {response}"));
    let envelope: Value = serde_json::from_str(text).expect("the envelope is JSON");
    assert_eq!(envelope["status"], "error", "{envelope}");
    assert_eq!(envelope["command"], command, "{envelope}");
    assert_eq!(envelope["data"]["timing"]["partial"], true, "{envelope}");
    let diagnostics = envelope["diagnostics"].as_array().expect("diagnostics");
    let codes = diagnostics
        .iter()
        .map(|d| d["code"].as_str().expect("a code").to_string())
        .collect();
    let message = diagnostics[0]["message"]
        .as_str()
        .expect("a message")
        .to_string();
    (codes, message)
}

/// Each way a worker can end, planted in the worker of each tool that takes
/// source, called in both forms of params (an object, and an array, which F3
/// first answered in the server: review 1, B1), through the real server
/// binary: the request is answered with the tools' error envelope at an exact
/// code, and the server answers the next request (a fresh worker's ordinary
/// `sigil_check`). Before F3 the same faults, met in-process, ended the server
/// (a stack overflow, an abort, a kill) or blocked it for good (the endless
/// request).
#[test]
#[cfg_attr(
    not(debug_assertions),
    ignore = "planted faults are compiled only where debug assertions are on"
)]
fn each_way_a_worker_can_end_is_answered_and_the_server_goes_on() {
    // (fault, extra environment, code, what the message must say). The
    // messages that name a signal are Unix's; elsewhere the code is pinned.
    type Case<'a> = (&'a str, &'a [(&'a str, &'a str)], &'a str, &'a str);
    let cases: [Case; 6] = [
        ("panic", &[], "I001", "planted: a panic in the worker"),
        ("stack-overflow", &[], "R824", "has overflowed its stack"),
        ("abort", &[], "R824", "signal 6 (SIGABRT)"),
        ("os-kill", &[], "R824", "signal 9 (SIGKILL)"),
        (
            "time",
            &[(TIME_LIMIT_ENV, "1")],
            "R823",
            "the server's time limit of 1 s",
        ),
        (
            "heap",
            &[(HEAP_LIMIT_ENV, "64")],
            "R823",
            "the server's heap limit of 64 MiB",
        ),
    ];
    for (fault, limits, code, says) in cases {
        let mut env = vec![(PLANT_ENV, fault)];
        env.extend_from_slice(limits);
        let mut server = Server::spawn_with_env(true, &env);
        for (tool, command) in [
            ("sigil_check", "check"),
            ("sigil_forge", "forge"),
            ("sigil_inspect_uses", "inspect_uses"),
        ] {
            for params in [
                json!({ "name": tool, "arguments": { "source": PLANT_SOURCE } }),
                json!([tool, { "source": PLANT_SOURCE }]),
            ] {
                let asked = std::time::Instant::now();
                let response = server.request("tools/call", params.clone());
                let took = asked.elapsed();
                let (codes, message) = refusal_of(&response, command);
                assert_eq!(codes, [code], "{fault} in {params}: {message}");
                if cfg!(unix) || code != "R824" {
                    assert!(message.contains(says), "{fault} in {params}: {message}");
                }
                assert!(
                    message.contains("The server is still running."),
                    "{fault} in {params}: {message}"
                );
                if fault == "time" {
                    assert!(
                        took >= std::time::Duration::from_secs(1)
                            && took < std::time::Duration::from_secs(30),
                        "stopped at the limit, not before it or long after: {took:?}"
                    );
                }

                let next = server.call_tool("sigil_check", json!({ "source": TRIVIAL_TOOL }));
                assert_eq!(
                    next["status"], "ok",
                    "{fault} in {params}: the server must answer the next request: {next}"
                );
            }
        }
        server.shutdown();
    }
}

/// A planted fault fires only when the server's environment arms it: the same
/// source without the variable is an ordinary program that does not parse.
#[test]
fn a_planted_fault_does_not_fire_unless_armed() {
    let mut server = Server::spawn();
    let envelope = server.call_tool("sigil_check", json!({ "source": PLANT_SOURCE }));
    assert_eq!(envelope["status"], "error");
    let codes: Vec<&str> = envelope["diagnostics"]
        .as_array()
        .expect("diagnostics")
        .iter()
        .map(|d| d["code"].as_str().expect("a code"))
        .collect();
    assert!(
        codes.iter().all(|code| code.starts_with('P')),
        "an unarmed plant is parsed like any source: {codes:?}"
    );
    server.shutdown();
}

/// In a build without debug assertions (`cargo test --release`) the planted
/// faults do not exist: arming one changes nothing.
#[test]
#[cfg_attr(
    debug_assertions,
    ignore = "this pins the release build, where debug assertions are off"
)]
fn a_release_build_holds_no_planted_fault() {
    for fault in [
        "panic",
        "stack-overflow",
        "abort",
        "os-kill",
        "time",
        "heap",
    ] {
        let mut server = Server::spawn_with_env(true, &[(PLANT_ENV, fault)]);
        let envelope = server.call_tool("sigil_check", json!({ "source": PLANT_SOURCE }));
        let codes: Vec<&str> = envelope["diagnostics"]
            .as_array()
            .expect("diagnostics")
            .iter()
            .map(|d| d["code"].as_str().expect("a code"))
            .collect();
        assert!(
            codes.iter().all(|code| code.starts_with('P')),
            "{fault}: {codes:?}"
        );
        server.shutdown();
    }
}

/// A limit the operator set that is not a whole number in range stops the
/// server from starting (exit 2) instead of being replaced by the default.
#[test]
fn a_limit_that_cannot_be_read_stops_the_server_starting() {
    for (name, value) in [
        (TIME_LIMIT_ENV, "0"),
        (TIME_LIMIT_ENV, "ten"),
        (TIME_LIMIT_ENV, "86401"),
        (HEAP_LIMIT_ENV, "0"),
        (HEAP_LIMIT_ENV, "-64"),
        (HEAP_LIMIT_ENV, "1048577"),
    ] {
        let output = Command::new(binary())
            .env(name, value)
            .stdin(Stdio::null())
            .output()
            .expect("the binary runs");
        assert_eq!(output.status.code(), Some(2), "{name}={value}");
        let stderr = String::from_utf8_lossy(&output.stderr);
        assert!(
            stderr.contains("sigil-mcp: refusing to start:") && stderr.contains(name),
            "{name}={value}: {stderr}"
        );
    }
    // The control: in range, it starts, and ends at the end of its input.
    let output = Command::new(binary())
        .env(TIME_LIMIT_ENV, "86400")
        .env(HEAP_LIMIT_ENV, "1048576")
        .stdin(Stdio::null())
        .output()
        .expect("the binary runs");
    assert_eq!(output.status.code(), Some(0));
}

/// The heap limit is named whichever allocation meets it. A 64 KB source of
/// `;` (65,526 diagnostics) at a 24 MiB budget meets it inside the compiler,
/// where the standard library's stderr lock needed an allocation of its own:
/// until the worker wrote the limit's marker to the descriptor directly, it
/// aborted before writing it, and this request was R824, an unexplained abort.
#[test]
fn the_heap_limit_is_named_when_the_compiler_meets_it() {
    let mut server = Server::spawn_with_env(true, &[(HEAP_LIMIT_ENV, "24")]);
    let source = format!("module m;\n{}", ";".repeat(65_526));
    let response = server.request(
        "tools/call",
        json!({ "name": "sigil_check", "arguments": { "source": source } }),
    );
    let (codes, message) = refusal_of(&response, "check");
    assert_eq!(codes, ["R823"], "{message}");
    assert!(
        message.contains("the server's heap limit of 24 MiB"),
        "{message}"
    );
    let next = server.call_tool("sigil_check", json!({ "source": TRIVIAL_TOOL }));
    assert_eq!(next["status"], "ok", "{next}");
    server.shutdown();
}

/// A `tools/call` whose params are a JSON array is a call like any other: the
/// server reads the tool with the same parse that answers the call, so the
/// array form goes to a worker too and meets the same limits (F3 review 1,
/// B1, the hub's row MC-1). Until then `route` read `params.name`, found none
/// in an array, and answered the call in the server, so a fault there ended it
/// and a slow source there ran past every limit. A source of `;` takes about
/// 17 s to check on a debug build; under a 1 s limit each spelling is R823.
#[test]
fn a_call_in_the_array_form_meets_the_workers_limits() {
    let mut server = Server::spawn_with_env(true, &[(TIME_LIMIT_ENV, "1")]);
    // One worker first, untimed: the operating system can hold back the first
    // starts of a freshly built binary (macOS assesses it), and a start is not
    // under the limit (`Workers::run`); the time asserted below is the limit's.
    let warm = server.call_tool("sigil_check", json!({ "source": TRIVIAL_TOOL }));
    assert_eq!(warm["status"], "ok", "{warm}");
    let source = format!("module m;\n{}", ";".repeat(65_526));
    for (tool, command) in [("sigil_check", "check"), ("sigil_forge", "forge")] {
        for params in [
            json!([tool, { "source": &source }]),
            json!([tool, [&source]]),
            json!({ "name": tool, "arguments": [&source] }),
        ] {
            let asked = std::time::Instant::now();
            let response = server.request("tools/call", params.clone());
            let took = asked.elapsed();
            let (codes, message) = refusal_of(&response, command);
            let spelling = &params.to_string()[..40];
            assert_eq!(codes, ["R823"], "{spelling}: {message}");
            assert!(
                message.contains("the server's time limit of 1 s"),
                "{spelling}: {message}"
            );
            assert!(
                took < std::time::Duration::from_secs(6),
                "{spelling}: stopped at the limit, not answered late: {took:?}"
            );
            let next = server.call_tool("sigil_check", json!({ "source": TRIVIAL_TOOL }));
            assert_eq!(next["status"], "ok", "{spelling}: {next}");
        }
    }
    server.shutdown();
}

/// A worker is the server's own build: once the binary the server started
/// from is replaced on disk (an upgrade in place, here a fresh copy renamed
/// over it), a request a worker would answer is refused with R824 until the
/// server is restarted, and the server still answers what it answers itself
/// (F3 review 1, S1: until then the replacement ran as the worker).
#[cfg(unix)]
#[test]
fn a_binary_replaced_on_disk_is_not_run_as_a_worker() {
    let dir = std::env::temp_dir().join(format!(
        "sigil-mcp-replaced-{}-{}",
        std::process::id(),
        std::time::SystemTime::now()
            .duration_since(std::time::UNIX_EPOCH)
            .expect("a clock after 1970")
            .as_nanos()
    ));
    std::fs::create_dir_all(&dir).expect("a scratch directory");
    let served = dir.join("sigil-mcp");
    std::fs::copy(binary(), &served).expect("a copy of the server binary");

    let mut server = Server::spawn_program(&served, true, &[]);
    let before = server.call_tool("sigil_check", json!({ "source": TRIVIAL_TOOL }));
    assert_eq!(before["status"], "ok", "{before}");

    // The same bytes under a new inode: what is refused is a different file, not different code.
    let staged = dir.join("sigil-mcp.new");
    std::fs::copy(binary(), &staged).expect("a second copy");
    std::fs::rename(&staged, &served).expect("the copy renamed over the served path");

    for tool in ["sigil_check", "sigil_forge", "sigil_inspect_uses"] {
        let response = server.request(
            "tools/call",
            json!({ "name": tool, "arguments": { "source": TRIVIAL_TOOL } }),
        );
        let command = tool.trim_start_matches("sigil_");
        let (codes, message) = refusal_of(&response, command);
        assert_eq!(codes, ["R824"], "{tool}: {message}");
        assert!(
            message.contains("was replaced on disk after the server started"),
            "{tool}: {message}"
        );
    }
    let lookup = server.call_tool("sigil_lookup_error", json!({ "code": "S007" }));
    assert_eq!(lookup["status"], "ok", "{lookup}");
    server.shutdown();
    let _ = std::fs::remove_dir_all(&dir);
}

// ── the grant ceiling (`ceiling` in the server) ────────────────────────────

/// A directory of one test's own, canonical (a ceiling compares canonical
/// paths, and a temp directory is often behind a symlink), removed when the
/// guard drops.
struct Scratch(std::path::PathBuf);

impl Scratch {
    fn new(name: &str) -> Self {
        static NEXT: std::sync::atomic::AtomicU32 = std::sync::atomic::AtomicU32::new(0);
        let dir = std::env::temp_dir().join(format!(
            "sigil-mcp-ceiling-{}-{}-{name}",
            std::process::id(),
            NEXT.fetch_add(1, std::sync::atomic::Ordering::Relaxed)
        ));
        std::fs::create_dir_all(&dir).expect("a scratch directory");
        Self(std::fs::canonicalize(&dir).expect("the scratch directory resolves"))
    }

    /// The directory `name` under this one, created, as a ceiling or a request names it.
    fn dir(&self, name: &str) -> String {
        let dir = self.0.join(name);
        std::fs::create_dir_all(&dir).expect("a scratch subdirectory");
        dir.to_str().expect("a UTF-8 scratch path").to_string()
    }

    /// The file `name` under this one, holding `text`, as the ceiling variable names it.
    fn file(&self, name: &str, text: &str) -> String {
        let file = self.0.join(name);
        std::fs::write(&file, text).expect("the scratch file is written");
        file.to_str().expect("a UTF-8 scratch path").to_string()
    }

    /// `ceiling`, in this directory's one ceiling file.
    fn ceiling(&self, ceiling: &Value) -> String {
        self.file("ceiling.json", &ceiling.to_string())
    }
}

impl Drop for Scratch {
    fn drop(&mut self) {
        let _ = std::fs::remove_dir_all(&self.0);
    }
}

/// A tool whose one output byte says whether the wall clock answered it: `Y`
/// under a `time` grant, `N` without one (the host's refusal is negative).
const CLOCK_TOOL: &str = r#"
#[ring(outer)] #[trusted] module tool;
extern "C" fn time_now() -> i64 ! { FFI, Unsafe };

pub fn tool_main(input_ptr: i64, input_len: i64) -> i64 ! { Alloc, FFI, Unsafe } {
    let ms: i64 @Internal = time_now();
    let buf: i64 @Internal = alloc(1);
    if ms > 0 { store8(buf, 89); } else { store8(buf, 78); }
    return (buf * 4294967296) + 1;
}
"#;

/// The envelope of a forge the server answered `ok`.
fn forged(server: &mut Server, arguments: Value) -> Value {
    let envelope = server.call_tool("sigil_forge", arguments.clone());
    assert_eq!(envelope["status"], "ok", "{arguments}: {envelope}");
    envelope
}

/// The code and message of a forge the server refused before the tool ran:
/// one diagnostic, and nothing of a run in the envelope.
fn refused_forge(server: &mut Server, arguments: Value) -> (String, String) {
    let envelope = server.call_tool("sigil_forge", arguments.clone());
    assert_eq!(envelope["status"], "error", "{arguments}: {envelope}");
    assert_eq!(envelope["data"]["timing"]["partial"], true, "{envelope}");
    for of_a_run in [
        "fuel_budget",
        "fuel_consumed",
        "output_bytes",
        "output_text",
    ] {
        assert!(
            envelope["data"].get(of_a_run).is_none(),
            "{arguments}: a refused forge reports `{of_a_run}`: {envelope}"
        );
    }
    let diagnostics = envelope["diagnostics"].as_array().expect("diagnostics");
    assert_eq!(diagnostics.len(), 1, "{arguments}: {envelope}");
    (
        diagnostics[0]["code"].as_str().expect("a code").to_string(),
        diagnostics[0]["message"]
            .as_str()
            .expect("a message")
            .to_string(),
    )
}

/// The trivial tool, asked to run under `grants`.
fn under(grants: Value) -> Value {
    json!({ "source": TRIVIAL_TOOL, "input": "", "grants": grants })
}

/// The server an operator gets by setting nothing grants nothing. A tool that
/// asks for no grant runs; a request that names one grant, in any category, is
/// refused whole at R825 before its tool runs, in the registry's words. Until
/// this policy the same request was granted whatever it named, a bare `*` host
/// included, on the caller's word alone.
#[test]
fn a_server_without_a_ceiling_runs_a_tool_and_grants_nothing() {
    let scratch = Scratch::new("closed");
    let dir = scratch.dir("data");
    let mut server = Server::spawn_with_env(true, &[]);

    for grants in [json!({}), json!({ "fs": [], "net": [], "secret": [] })] {
        forged(&mut server, under(grants));
    }
    forged(
        &mut server,
        json!({ "source": TRIVIAL_TOOL, "input": "", "fuel": 5000 }),
    );
    // The clock tool runs, and the clock refuses it: no grant, no time.
    let clock = forged(&mut server, json!({ "source": CLOCK_TOOL, "input": "" }));
    assert_eq!(clock["data"]["output_text"], "N", "{clock}");

    const CALLERS: &str = "a-value-no-refusal-repeats";
    let refused: Vec<(Value, &str)> = vec![
        (json!({ "fs": [dir] }), "`fs`"),
        (json!({ "fs_write": [dir] }), "`fs_write`"),
        (json!({ "net": ["api.example"] }), "`net`"),
        (json!({ "kv": [format!("ns={dir}")] }), "`kv`"),
        (json!({ "kv_write": [format!("ns={dir}")] }), "`kv_write`"),
        (json!({ "time": ["wall"] }), "`time`"),
        (json!({ "random": ["secure"] }), "`random`"),
        (
            json!({ "secret": [format!("TOKEN={CALLERS}")] }),
            "`secret`",
        ),
        (json!({ "net": ["*"], "time": ["wall"] }), "`net`, `time`"),
        // Refused for being a grant at all: a closed server does not read it.
        (json!({ "fs": ["/sigil-mcp/no/such/dir"] }), "`fs`"),
    ];
    for (grants, categories) in refused {
        let (code, message) = refused_forge(&mut server, under(grants.clone()));
        assert_eq!(code, "R825", "{grants}");
        assert_eq!(
            message,
            format!(
                "this server was started without a grant ceiling, so it grants nothing, and the request asks for grants ({categories}); the request is refused whole and the tool did not run"
            ),
            "{grants}"
        );
    }
    // The clock tool again, asking for the clock: refused, not run without it.
    let (code, _) = refused_forge(
        &mut server,
        json!({ "source": CLOCK_TOOL, "input": "", "grants": { "time": ["wall"] } }),
    );
    assert_eq!(code, "R825");

    // One copy of the wording: the envelope's title and hint are the registry's.
    let entry = sigil_compiler::diagnostics::registry::lookup(sigil_compiler::codes::R825)
        .expect("the refusal's code is registered");
    let lookup = server.call_tool("sigil_lookup_error", json!({ "code": "R825" }));
    assert_eq!(lookup["data"]["title"], entry.title);
    assert_eq!(lookup["data"]["default_hint"], entry.default_hint);
    let envelope = server.call_tool("sigil_forge", under(json!({ "net": ["*"] })));
    assert_eq!(envelope["diagnostics"][0]["title"], entry.title);
    assert_eq!(envelope["diagnostics"][0]["hint"], entry.default_hint);
    server.shutdown();
}

/// Under a ceiling a request is granted what it asks for when every entry is
/// within the ceiling, and refused whole (R825) when one is not; a descriptor
/// that is malformed in itself is still R808. The operator holds each secret's
/// value and each namespace's directory, so a request names those alone, and no
/// answer repeats a held value.
#[test]
fn a_ceiling_grants_what_is_within_it_and_refuses_the_rest() {
    const HELD: &str = "held-value-no-envelope-repeats";
    const CALLERS: &str = "a-value-no-refusal-repeats";
    let scratch = Scratch::new("within");
    let readable = scratch.dir("readable");
    let nested = scratch.dir("readable/project/data");
    let writable = scratch.dir("writable");
    let cache = scratch.dir("cache");
    let elsewhere = scratch.dir("elsewhere");
    let above = scratch.dir("");
    let file = scratch.ceiling(&json!({
        "fs": [readable],
        "fs_write": [writable],
        "net": ["*.api.example", "exact.example"],
        "kv": [format!("cache={cache}")],
        "kv_write": [format!("cache={cache}")],
        "time": ["wall"],
        "secret": [format!("TOKEN={HELD}")],
        "max_fuel": 50000,
    }));
    let mut server = Server::spawn_with_env(true, &[(CEILING_ENV, &file)]);
    let mut answers: Vec<String> = Vec::new();

    // Everything the ceiling allows, asked for at once, at the most fuel.
    let within = json!({
        "fs": [nested, readable],
        "fs_write": [writable],
        "net": ["v1.api.example", "api.example", "*.api.example", "*.eu.api.example", "exact.example"],
        "kv": ["cache"],
        "kv_write": [format!("cache={cache}")],
        "time": ["wall"],
        "secret": ["TOKEN"],
    });
    let envelope = forged(
        &mut server,
        json!({ "source": TRIVIAL_TOOL, "input": "", "grants": within, "fuel": 50000 }),
    );
    assert_eq!(envelope["data"]["fuel_budget"], 50000);
    answers.push(envelope.to_string());
    // No fuel named: the default is over this ceiling's maximum, so the maximum.
    let envelope = forged(&mut server, under(json!({})));
    assert_eq!(envelope["data"]["fuel_budget"], 50000);
    // The grant reaches the tool: the clock answers under it, and not without it.
    for (grants, says) in [(json!({ "time": ["wall"] }), "Y"), (json!({}), "N")] {
        let clock = forged(
            &mut server,
            json!({ "source": CLOCK_TOOL, "input": "", "grants": grants }),
        );
        assert_eq!(clock["data"]["output_text"], says, "{clock}");
    }

    let outside = |category: &str, entry: &str, allows: &str| {
        format!(
            "grant `{category}` entry `{entry}` is outside the operator's grant ceiling, which allows {allows} for `{category}`; the request is refused whole and the tool did not run"
        )
    };
    let hosts = "`*.api.example`, `exact.example`";
    let refused: Vec<(Value, String)> = vec![
        (
            json!({ "fs": [elsewhere] }),
            outside("fs", &elsewhere, &format!("`{readable}`")),
        ),
        // The directory the allowed root is in is not in the allowed root.
        (
            json!({ "fs": [above] }),
            outside("fs", &above, &format!("`{readable}`")),
        ),
        // A root the ceiling lets a tool read is not one it lets a tool write.
        (
            json!({ "fs_write": [readable] }),
            outside("fs_write", &readable, &format!("`{writable}`")),
        ),
        (json!({ "net": ["*"] }), outside("net", "*", hosts)),
        (
            json!({ "net": ["*.example"] }),
            outside("net", "*.example", hosts),
        ),
        (
            json!({ "net": ["xapi.example"] }),
            outside("net", "xapi.example", hosts),
        ),
        // One entry outside refuses the request whole, whatever stands beside it.
        (
            json!({ "net": ["exact.example", "evil.example"], "time": ["wall"] }),
            outside("net", "evil.example", hosts),
        ),
        (
            json!({ "kv": ["sessions"] }),
            outside("kv", "sessions", "`cache`"),
        ),
        (
            json!({ "kv_write": [format!("cache={elsewhere}")] }),
            format!(
                "grant `kv_write` entry `cache={elsewhere}` names a directory other than the one the operator bound namespace `cache` to; ask for the namespace by NAME alone; the request is refused whole and the tool did not run"
            ),
        ),
        (
            json!({ "time": ["monotonic"] }),
            outside("time", "monotonic", "`wall`"),
        ),
        (
            json!({ "random": ["secure"] }),
            outside("random", "secure", "nothing"),
        ),
        (
            json!({ "secret": ["OTHER"] }),
            outside("secret", "OTHER", "`TOKEN`"),
        ),
        (
            json!({ "secret": [format!("TOKEN={CALLERS}")] }),
            "grant `secret` entry `TOKEN` carries a value, and under a grant ceiling the operator holds every secret's value: ask for the secret by NAME alone (the ceiling holds `TOKEN`); the request is refused whole and the tool did not run".to_string(),
        ),
    ];
    for (grants, says) in refused {
        let (code, message) = refused_forge(&mut server, under(grants.clone()));
        assert_eq!(code, "R825", "{grants}");
        assert_eq!(message, says, "{grants}");
        answers.push(message);
    }
    let (code, message) = refused_forge(
        &mut server,
        json!({ "source": TRIVIAL_TOOL, "input": "", "fuel": 50001 }),
    );
    assert_eq!(code, "R825");
    assert_eq!(
        message,
        "fuel 50001 is over the operator's grant ceiling, which allows at most 50000; the request is refused whole and the tool did not run"
    );

    // Malformed in itself, under a ceiling as under none: the older code.
    let (code, message) = refused_forge(
        &mut server,
        under(json!({ "fs": ["/sigil-mcp/no/such/dir"] })),
    );
    assert_eq!(code, "R808", "{message}");

    for answer in &answers {
        assert!(
            !answer.contains(HELD) && !answer.contains(CALLERS),
            "an answer repeats a secret's value: {answer}"
        );
    }
    // And after every refusal the server still grants what is within.
    forged(&mut server, under(json!({ "net": ["exact.example"] })));
    server.shutdown();
}

/// The exit code and stderr of a server started with `vars` and no input.
fn started_with(vars: &[(&str, &str)]) -> (Option<i32>, String) {
    let mut cmd = Command::new(binary());
    cmd.stdin(Stdio::null());
    for name in [
        PLANT_ENV,
        TIME_LIMIT_ENV,
        HEAP_LIMIT_ENV,
        CEILING_ENV,
        CALLER_GRANTS_ENV,
    ] {
        cmd.env_remove(name);
    }
    let output = cmd
        .envs(vars.iter().copied())
        .output()
        .expect("the binary runs");
    (
        output.status.code(),
        String::from_utf8_lossy(&output.stderr).into_owned(),
    )
}

/// A grant policy the server cannot honour stops it from starting (exit 2,
/// with the reason on stderr) instead of starting under another policy: a
/// ceiling that cannot be read or does not stand, an opt-out that is not `1`,
/// both at once, and a ceiling a tool it grants could rewrite. No refusal
/// repeats a secret's value. The policy in force is on stderr when it starts.
#[test]
fn a_grant_policy_the_server_cannot_honour_stops_it_starting() {
    const HELD: &str = "held-value-no-log-repeats";
    let scratch = Scratch::new("boot");
    let writable = scratch.dir("writable");
    let store = scratch.dir("store");
    let missing = scratch.0.join("no-such-ceiling.json");
    let missing = missing.to_str().expect("a UTF-8 scratch path");
    let servers_dir = std::path::Path::new(binary())
        .parent()
        .expect("the server binary is in a directory");
    let servers_dir = servers_dir.to_str().expect("a UTF-8 target path");

    let held_twice = json!({ "secret": [format!("TOKEN={HELD}"), format!("TOKEN={HELD}")] });
    let ceilings: Vec<(&str, String, &str)> = vec![
        (
            "not-json.json",
            "{ fs: ".to_string(),
            "is not a grant ceiling",
        ),
        (
            "unknown-key.json",
            json!({ "nett": ["api.example"] }).to_string(),
            "unknown field `nett`",
        ),
        (
            "relative-root.json",
            json!({ "fs": ["data"] }).to_string(),
            "is not an absolute path",
        ),
        (
            "upper-case-host.json",
            json!({ "net": ["API.example"] }).to_string(),
            "has an upper-case letter",
        ),
        (
            "a-url.json",
            json!({ "net": ["https://api.example"] }).to_string(),
            "is not a host",
        ),
        (
            "no-such-kind.json",
            json!({ "time": ["frozen"] }).to_string(),
            "is not a kind this server grants",
        ),
        (
            "no-fuel.json",
            json!({ "max_fuel": 0 }).to_string(),
            "`max_fuel` is 0",
        ),
        (
            "held-twice.json",
            held_twice.to_string(),
            "`secret` holds `TOKEN` twice",
        ),
        (
            "unnamed-secret.json",
            json!({ "secret": [HELD] }).to_string(),
            "`secret` entry 0 is not NAME=VALUE",
        ),
        // A tool granted the root could rewrite the ceiling the next start reads.
        (
            "writable/ceiling.json",
            json!({ "fs_write": [writable] }).to_string(),
            "the ceiling file",
        ),
        (
            "store/ceiling.json",
            json!({ "kv_write": [format!("ns={store}")] }).to_string(),
            "the ceiling file",
        ),
        // Or replace the build that enforces it.
        (
            "over-the-binary.json",
            json!({ "fs_write": [servers_dir] }).to_string(),
            "the server's binary",
        ),
    ];
    let mut refusals: Vec<(Vec<(&str, String)>, &str)> = vec![
        (
            vec![(CALLER_GRANTS_ENV, "true".to_string())],
            "the only value it takes is `1`",
        ),
        (
            vec![(CALLER_GRANTS_ENV, String::new())],
            "the only value it takes is `1`",
        ),
        (
            vec![(CEILING_ENV, "ceiling.json".to_string())],
            "must be an absolute path",
        ),
        (vec![(CEILING_ENV, missing.to_string())], "cannot be read"),
    ];
    for (name, text, says) in &ceilings {
        refusals.push((vec![(CEILING_ENV, scratch.file(name, text))], says));
    }
    let good = scratch.ceiling(&json!({
        "net": ["exact.example"],
        "time": ["wall"],
        "secret": [format!("TOKEN={HELD}")],
        "max_fuel": 50000,
    }));
    refusals.push((
        vec![
            (CEILING_ENV, good.clone()),
            (CALLER_GRANTS_ENV, "1".to_string()),
        ],
        "are both set, and they contradict",
    ));

    for (vars, says) in &refusals {
        let vars: Vec<(&str, &str)> = vars.iter().map(|(k, v)| (*k, v.as_str())).collect();
        let (code, stderr) = started_with(&vars);
        assert_eq!(code, Some(2), "{vars:?}: {stderr}");
        assert!(
            stderr.contains("sigil-mcp: refusing to start:") && stderr.contains(says),
            "{vars:?}: {stderr}"
        );
        assert!(!stderr.contains(HELD), "{vars:?}: {stderr}");
    }

    // The controls: each policy that can be honoured starts, says which it is,
    // and ends at the end of its input.
    let started: [(Vec<(&str, &str)>, &str); 3] = [
        (
            vec![],
            "sigil-mcp: no grant ceiling: a request that carries grants is refused",
        ),
        (
            vec![(CALLER_GRANTS_ENV, "1")],
            "sigil-mcp: SIGIL_MCP_ALLOW_CALLER_GRANTS=1: every request is granted whatever it asks for",
        ),
        (
            vec![(CEILING_ENV, &good)],
            "sigil-mcp: grant ceiling in force: 0 fs, 0 fs_write, 1 net, 0 kv, 0 kv_write, 1 secret, wall clock allowed, secure random refused, fuel at most 50000",
        ),
    ];
    for (vars, says) in &started {
        let (code, stderr) = started_with(vars);
        assert_eq!(code, Some(0), "{vars:?}: {stderr}");
        assert!(stderr.contains(says), "{vars:?}: {stderr}");
        assert!(!stderr.contains(HELD), "{vars:?}: {stderr}");
    }
}

/// The ceiling in force is the one the server read when it started. A ceiling
/// file rewritten while the server runs, by a tool it granted or by anyone,
/// widens nothing: each request's worker is handed the server's ceiling and
/// never reads the file. The control is a server started after the rewrite,
/// which grants what the first still refuses, so the rewrite was a real one.
#[test]
fn a_ceiling_file_rewritten_after_the_server_started_widens_nothing() {
    let scratch = Scratch::new("rewritten");
    let file = scratch.ceiling(&json!({ "net": ["exact.example"] }));
    let mut server = Server::spawn_with_env(true, &[(CEILING_ENV, &file)]);
    let (code, _) = refused_forge(&mut server, under(json!({ "net": ["evil.example"] })));
    assert_eq!(code, "R825");

    scratch.ceiling(&json!({ "net": ["*"], "time": ["wall"] }));
    for grants in [
        json!({ "net": ["evil.example"] }),
        json!({ "net": ["*"] }),
        json!({ "time": ["wall"] }),
    ] {
        let (code, message) = refused_forge(&mut server, under(grants.clone()));
        assert_eq!(code, "R825", "{grants}: {message}");
    }
    forged(&mut server, under(json!({ "net": ["exact.example"] })));
    server.shutdown();

    let mut later = Server::spawn_with_env(true, &[(CEILING_ENV, &file)]);
    forged(
        &mut later,
        under(json!({ "net": ["evil.example"], "time": ["wall"] })),
    );
    later.shutdown();
}
