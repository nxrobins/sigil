//! Untrusted compiler inputs run in a killable subprocess: a hang, panic or
//! stack overflow is a test failure, never an indefinitely stuck test runner.
use std::process::{Command, Stdio};
use std::time::{Duration, Instant};

const DEADLINE: Duration = Duration::from_secs(10);

/// The stack of the child's compile thread, unless a test names another.
const CHILD_STACK_BYTES: usize = 32 * 1024 * 1024;

fn compile_bounded(source: &str) -> Vec<String> {
    compile_with_deadline(source, DEADLINE, false, CHILD_STACK_BYTES).unwrap()
}

/// Compile `source` in the subprocess, on a compile thread of `stack` bytes.
fn compile_on_stack(source: &str, stack: usize) -> Vec<String> {
    compile_with_deadline(source, DEADLINE, false, stack).unwrap()
}

fn compile_with_deadline(
    source: &str,
    deadline: Duration,
    stalled_worker: bool,
    stack: usize,
) -> Result<Vec<String>, String> {
    let dir = tempfile::tempdir().unwrap();
    let input = dir.path().join("input.sigil");
    let output = dir.path().join("result.json");
    let errors = dir.path().join("stderr.txt");
    std::fs::write(&input, source).unwrap();
    let mut child = Command::new(std::env::current_exe().unwrap())
        .args(["--exact", "frontend_case_child", "--nocapture"])
        .env("SIGIL_FRONTEND_TEST_INPUT", &input)
        .env("SIGIL_FRONTEND_TEST_OUTPUT", &output)
        .env(
            "SIGIL_FRONTEND_TEST_STALL",
            if stalled_worker { "1" } else { "0" },
        )
        .env("SIGIL_FRONTEND_TEST_STACK", stack.to_string())
        .stdout(Stdio::null())
        .stderr(std::fs::File::create(&errors).unwrap())
        .spawn()
        .unwrap();
    let start = Instant::now();
    loop {
        if let Some(status) = child.try_wait().unwrap() {
            assert!(
                status.success(),
                "compiler subprocess failed: {status}\n{}",
                std::fs::read_to_string(errors).unwrap()
            );
            return Ok(serde_json::from_slice(&std::fs::read(output).unwrap()).unwrap());
        }
        if start.elapsed() >= deadline {
            child.kill().unwrap();
            child.wait().unwrap();
            return Err(format!(
                "compiler exceeded {deadline:?}; subprocess killed and reaped"
            ));
        }
        std::thread::sleep(Duration::from_millis(10));
    }
}

#[test]
fn frontend_case_child() {
    let Ok(input) = std::env::var("SIGIL_FRONTEND_TEST_INPUT") else {
        return;
    };
    if std::env::var("SIGIL_FRONTEND_TEST_STALL").as_deref() == Ok("1") {
        std::thread::sleep(Duration::from_secs(60));
    }
    let source = std::fs::read_to_string(input).unwrap();
    let stack = std::env::var("SIGIL_FRONTEND_TEST_STACK")
        .expect("the parent names the compile thread's stack")
        .parse::<usize>()
        .expect("a stack size in bytes");
    let codes = std::thread::Builder::new()
        .stack_size(stack)
        .spawn(
            move || match sigil_compiler::compile_named_module("work_limit", source) {
                Ok(_) => Vec::new(),
                Err(error) => error
                    .diagnostics()
                    .iter()
                    .map(|d| d.code().as_str().to_owned())
                    .collect::<Vec<_>>(),
            },
        )
        .unwrap()
        .join()
        .unwrap();
    std::fs::write(
        std::env::var("SIGIL_FRONTEND_TEST_OUTPUT").unwrap(),
        serde_json::to_vec(&codes).unwrap(),
    )
    .unwrap();
}

#[test]
fn branching_generic_work_is_bounded() {
    let source = "module work_limit;
        record Left<T> { value: T }
        record Right<T> { value: T }
        fn boom<T>(x: T) -> i64 {
            let a = boom(Left { value: x });
            let b = boom(Right { value: x });
            return a + b;
        }
        pub fn tool_main() -> i64 { return boom(1); }";
    let codes = compile_bounded(source);
    assert!(
        codes.iter().any(|c| c == "T151"),
        "expected specialization budget rejection, got {codes:?}"
    );
}

#[test]
fn ordinary_generic_identity_is_accepted() {
    let codes = compile_bounded(
        "module work_limit; fn identity<T>(x:T)->T { return x; } pub fn tool_main()->i64 { return identity(42); }",
    );
    assert!(codes.is_empty(), "ordinary generic rejected: {codes:?}");
}

#[test]
fn growing_generic_type_is_bounded_before_mangling() {
    let codes = compile_bounded(
        "module work_limit;
        fn grow<T>(x:T)->i64 { return grow((x,x)); }
        pub fn tool_main()->i64 { return grow(1); }",
    );
    assert!(
        codes.iter().any(|c| c == "T151"),
        "expected type size rejection: {codes:?}"
    );
}

#[test]
fn branching_generic_methods_are_bounded() {
    let codes = compile_bounded(
        "module work_limit;
        record Left<T> { value:T }
        record Right<T> { value:T }
        record Cell<T> { value:T }
        impl Cell<T> {
            fn boom(self:Cell<T>)->i64 {
                let left = Cell { value:Left { value:self.value } };
                let right = Cell { value:Right { value:self.value } };
                return left.boom() + right.boom();
            }
        }
        pub fn tool_main()->i64 { let c = Cell { value:1 }; return c.boom(); }",
    );
    assert!(
        codes.iter().any(|c| c == "T151"),
        "expected method budget rejection: {codes:?}"
    );
}

#[test]
fn branching_generic_associated_functions_are_bounded() {
    let codes = compile_bounded(
        "module work_limit;
        record Left<T> { value:T }
        record Right<T> { value:T }
        record Box<T> { value:T }
        impl Box<T> {
            pub fn boom(x:T)->i64 {
                let a = Box::boom(Left { value:x });
                let b = Box::boom(Right { value:x });
                return a + b;
            }
        }
        pub fn tool_main()->i64 { return Box::boom(1); }",
    );
    assert!(
        codes.iter().any(|c| c == "T151"),
        "expected associated-function budget rejection: {codes:?}"
    );
}

fn alias_source(depth: usize, branching: bool) -> String {
    let mut source = String::from("module work_limit; type A0 = i64;\n");
    for n in 1..=depth {
        let prev = n - 1;
        let body = if branching {
            format!("(A{prev}, A{prev})")
        } else {
            format!("A{prev}")
        };
        source.push_str(&format!("type A{n} = {body};\n"));
    }
    source.push_str(&format!(
        "fn consume(x:A{depth})->i64 {{ return 1; }}\npub fn tool_main()->i64 {{ return 1; }}"
    ));
    source
}

#[test]
fn branching_alias_expansion_is_bounded() {
    let codes = compile_bounded(&alias_source(30, true));
    assert!(
        codes.iter().any(|c| c == "T151"),
        "expected alias size rejection: {codes:?}"
    );
}

#[test]
fn long_acyclic_alias_chain_is_bounded() {
    let codes = compile_bounded(&alias_source(5000, false));
    assert!(
        codes.iter().any(|c| c == "T151"),
        "expected alias depth rejection: {codes:?}"
    );
}

#[test]
fn ordinary_aliases_are_accepted() {
    for branching in [false, true] {
        let codes = compile_bounded(&alias_source(5, branching));
        assert!(codes.is_empty(), "ordinary aliases rejected: {codes:?}");
    }
}

#[test]
fn parser_and_lexer_adversarial_inputs_terminate() {
    for source in [
        "module work_limit; actor Calc { actor Init { fn init() {} } }".to_owned(),
        "module work_limit; actor Calc { fn init() {} }".to_owned(),
        format!(
            "module work_limit; fn f()->i64 {{ return {}1{}; }}",
            "(".repeat(5000),
            ")".repeat(5000)
        ),
        "é\u{00a0}\u{feff}💯".to_owned(),
    ] {
        assert!(!compile_bounded(&source).is_empty());
    }
}

#[test]
fn deadline_detector_kills_and_reaps_a_stalled_worker() {
    let result = compile_with_deadline("", Duration::from_millis(100), true, CHILD_STACK_BYTES);
    assert!(result.unwrap_err().contains("killed and reaped"));
}

#[test]
fn unicode_errors_cover_whole_codepoints() {
    let text = "é\u{00a0}\u{feff}💯";
    let sf = sigil_compiler::source::SourceFile::new("unicode", text);
    let (_, diagnostics) = sigil_compiler::lexer::lex(&sf);
    assert_eq!(diagnostics.len(), text.chars().count());
    for (d, (start, ch)) in diagnostics.iter().zip(text.char_indices()) {
        let span = d.span().unwrap();
        assert_eq!((span.start, span.end), (start, start + ch.len_utf8()));
        assert_eq!(sf.span_text(span), ch.to_string());
        sf.line_col(span.start);
        sf.line_col(span.end);
    }
}

#[test]
fn long_flat_operator_chain_is_bounded() {
    let source = format!(
        "module work_limit; pub fn tool_main()->i64 {{ return {}1; }}",
        "1+".repeat(10000)
    );
    let codes = compile_bounded(&source);
    assert!(
        codes.iter().any(|c| c == "S007"),
        "expected AST depth rejection: {codes:?}"
    );
}

#[test]
fn long_flat_postfix_chain_is_bounded() {
    let source = format!(
        "module work_limit;
        record R {{ x:i64 }}
        impl R {{ pub fn id(self:R)->R {{ return self; }} }}
        fn make()->R {{ return R {{ x:1 }}; }}
        pub fn tool_main()->i64 {{ return make(){}.x; }}",
        ".id()".repeat(10000)
    );
    let codes = compile_bounded(&source);
    assert!(
        codes.iter().any(|c| c == "S007"),
        "expected AST depth rejection: {codes:?}"
    );
}

fn balanced_sum(leaves: usize) -> String {
    if leaves == 1 {
        "1".to_owned()
    } else {
        let left = leaves / 2;
        let right = leaves - left;
        format!("({}+{})", balanced_sum(left), balanced_sum(right))
    }
}

#[test]
fn wide_shallow_expression_remains_accepted() {
    let source = format!(
        "module work_limit; pub fn tool_main()->i64 {{ return {}; }}",
        balanced_sum(512)
    );
    let codes = compile_bounded(&source);
    assert!(
        codes.is_empty(),
        "wide shallow expression rejected: {codes:?}"
    );
}

/// The shape of SO-1's witnesses and controls: a generic `f` that calls itself at a growing
/// instance (`Option::Some(x)`), the call `depth` blocks deep in nested `if`s (`if_nest`, the
/// witnesses), in nested call arguments (`arg_nest`) or directly (`bare`, the plain growing
/// recursion). The `_written` shapes write the growing type in the body
/// (`let o: Option<T> = Option::Some(x);`) and pass `o` on, the last of them inside `depth`
/// nested closures annotated `Option<T>` (`closure_nest_written`): such a written type resolves
/// to the instance's type since LA-1 (car C8's last commit), so these reach the same recursion.
fn growing(shape: &str, depth: usize) -> String {
    let (params, body, call) = match shape {
        "if_nest" => (
            "x: T, n: i64",
            format!(
                "{}return f(Option::Some(x), n);{} return 0;",
                "if n > 0 { ".repeat(depth),
                " }".repeat(depth)
            ),
            "f(k, 1)",
        ),
        "arg_nest" => (
            "x: T",
            format!(
                "return {}f(Option::Some(x)){};",
                "idn(".repeat(depth),
                ")".repeat(depth)
            ),
            "f(k)",
        ),
        "bare" => ("x: T", "return f(Option::Some(x));".to_owned(), "f(k)"),
        "if_nest_written" => (
            "x: T, n: i64",
            format!(
                "let o: Option<T> = Option::Some(x); {}return f(o, n);{} return 0;",
                "if n > 0 { ".repeat(depth),
                " }".repeat(depth)
            ),
            "f(k, 1)",
        ),
        "arg_nest_written" => (
            "x: T",
            format!(
                "let o: Option<T> = Option::Some(x); return {}f(o){};",
                "idn(".repeat(depth),
                ")".repeat(depth)
            ),
            "f(k)",
        ),
        "closure_nest_written" => {
            let mut inner = format!("return f(y{});", depth - 1);
            for level in (0..depth - 1).rev() {
                inner = format!(
                    "let g{next} = fn(y{next}: Option<T>) -> i64 {{ {inner} }}; return g{next}(y{level});",
                    next = level + 1
                );
            }
            (
                "x: T",
                format!(
                    "let o: Option<T> = Option::Some(x); let g0 = fn(y0: Option<T>) -> i64 {{ {inner} }}; return g0(o);"
                ),
                "f(k)",
            )
        }
        other => panic!("no such shape: {other}"),
    };
    format!(
        "module work_limit;\nfn idn(v: i64) -> i64 {{ return v; }}\nfn f<T>({params}) -> i64 {{ {body} }}\npub fn tool_main(input_ptr: i64, input_len: i64) -> i64 {{ let k: i64 = 1; return {call}; }}\n"
    )
}

/// SO-1 (car C7's second commit; C6's last review, its B2): a generic that calls itself at a
/// growing instance, the call a few blocks deep, ran the CLI's stack out before the depth limit
/// (64) refused it, and the process ended by a signal where T151 is meant: the call 4 and 32 blocks
/// deep ended the debug CLI by signal 6 at its default 8 MiB stack, and main's release CLI at 32
/// blocks. The type checker now runs on a stack it provisions, and each instance entry refuses with
/// T151 when that stack's reserve runs low. Each program here is compiled on a 1 MiB caller thread,
/// the size of the Windows lane's main thread and smaller than any lane's test thread: the check
/// must not use the caller's stack at all, so every one ends with a diagnostic, on every lane,
/// debug and release. The subprocess turns a stack overflow into a test failure, never a crashed
/// runner. The written-type witnesses (a written `Option<T>` passed on, the last five rows) reach
/// the same recursion since LA-1, car C8's last commit, which resolves such a written type. An
/// ordinary generic still compiles on that stack. Codes are pinned exactly, as measured.
#[test]
fn a_generic_growing_its_instance_ends_with_t151_on_a_one_mib_caller_stack() {
    const ONE_MIB: usize = 1024 * 1024;
    let cases: [(&str, String); 11] = [
        ("the call 4 blocks deep (a witness)", growing("if_nest", 4)),
        (
            "the call 32 blocks deep (a witness)",
            growing("if_nest", 32),
        ),
        ("the call 16 blocks deep", growing("if_nest", 16)),
        (
            "four nested call arguments (a control)",
            growing("arg_nest", 4),
        ),
        ("64 nested call arguments", growing("arg_nest", 64)),
        (
            "the plain growing recursion (a control)",
            growing("bare", 0),
        ),
        (
            "a written `Option<T>`, the call 4 blocks deep (a witness)",
            growing("if_nest_written", 4),
        ),
        (
            "a written `Option<T>`, the call 32 blocks deep (a witness)",
            growing("if_nest_written", 32),
        ),
        (
            "a written `Option<T>`, 64 nested call arguments (a witness)",
            growing("arg_nest_written", 64),
        ),
        (
            "a written `Option<T>`, 4 nested closures (a witness)",
            growing("closure_nest_written", 4),
        ),
        (
            "a written `Option<T>`, 32 nested closures (a witness)",
            growing("closure_nest_written", 32),
        ),
    ];
    let mut wrong: Vec<String> = Vec::new();
    for (label, source) in &cases {
        let codes = compile_on_stack(source, ONE_MIB);
        if codes != ["T151"] {
            wrong.push(format!("{label}: got {codes:?}, want [\"T151\"]\n{source}"));
        }
    }
    let ordinary = compile_on_stack(
        "module work_limit; fn identity<T>(x:T)->T { return x; } pub fn tool_main()->i64 { return identity(42); }",
        ONE_MIB,
    );
    if !ordinary.is_empty() {
        wrong.push(format!("an ordinary generic: got {ordinary:?}, want []"));
    }
    assert!(
        wrong.is_empty(),
        "{} programs answer wrongly:\n\n{}",
        wrong.len(),
        wrong.join("\n\n")
    );
}

/// S2's shapes (C7's first review): a generic recursion through an associated function
/// (`Bx::grow`) or through a method's own type parameter (`self.grow`), the call `depth` blocks
/// deep; and a right program at the edge, `chain` generics each calling the next from `depth`
/// nested method-call arguments, the last returning 1040.
fn growing_method(shape: &str, depth: usize, chain: usize) -> String {
    let ifs = "if n > 0 { ".repeat(depth);
    let closes = " }".repeat(depth);
    match shape {
        "associated" => format!(
            "module work_limit;\nrecord Bx<T> {{ val: T }}\nimpl Bx<T> {{ fn grow(x: T, n: i64) -> i64 {{ {ifs}return Bx::grow(Option::Some(x), n);{closes} return 0; }} }}\npub fn tool_main(input_ptr: i64, input_len: i64) -> i64 {{ let k: i64 = 1; return Bx::grow(k, 1); }}\n"
        ),
        "method_own" => format!(
            "module work_limit;\nrecord R0 {{ n: i64 }}\nimpl R0 {{ fn grow<U>(self: R0, u: U, n: i64) -> i64 {{ {ifs}return self.grow(Option::Some(u), n);{closes} return 0; }} }}\npub fn tool_main(input_ptr: i64, input_len: i64) -> i64 {{ let k: i64 = 1; return R0 {{ n: 1 }}.grow(k, 1); }}\n"
        ),
        "method_chain" => {
            let mut source = String::from(
                "module work_limit;\nrecord R0 { n: i64 }\nimpl R0 { fn un(self: R0, v: i64) -> i64 { return v; } }\n",
            );
            for level in 0..chain {
                source.push_str(&format!(
                    "fn c{level}<T>(x: T) -> i64 {{ let r: R0 = R0 {{ n: 1 }}; return {}c{}(Option::Some(x)){}; }}\n",
                    "r.un(".repeat(depth),
                    level + 1,
                    ")".repeat(depth)
                ));
            }
            source.push_str(&format!(
                "fn c{chain}<T>(x: T) -> i64 {{ return 1040; }}\npub fn tool_main(input_ptr: i64, input_len: i64) -> i64 {{ let k: i64 = 1; return 0 - c0(k); }}\n"
            ));
            source
        }
        other => panic!("no such shape: {other}"),
    }
}

/// S2 (C7's first review), a cost of SO-1's bound stated in tests/attack/KNOWN_GAPS.md: the bound
/// is measured, the stack an instance entry has left, so where a program sits at its edge the
/// verdict depends on the build, whose frames differ. A recursion through an associated function
/// or a method's own type parameter is refused by the stack's reserve in a debug build (T151) and
/// by the depth limit first in a release build (T150, the method sites' depth code); and a right
/// program at the edge, twelve generics each calling the next from 100 nested method-call
/// arguments, is T151 in debug and compiles in release (its value 1040). Refusing is the
/// fail-closed direction: before the bound each of them ended the process by a signal on the
/// CLI's default stack. What holds on every lane, and is pinned here on a 1 MiB caller thread:
/// none ends by a signal, each recursion is refused with exactly one of the two codes, and the
/// right program is either accepted or refused with exactly T151. A deterministic nesting budget,
/// whose verdict no build changes, is a design item for R1.
#[test]
fn the_stack_bound_is_measured_so_its_verdict_at_the_edge_depends_on_the_build() {
    const ONE_MIB: usize = 1024 * 1024;
    let refused_either: [(&str, String); 2] = [
        (
            "an associated function, the call 32 blocks deep",
            growing_method("associated", 32, 0),
        ),
        (
            "a method's own type parameter, the call 32 blocks deep",
            growing_method("method_own", 32, 0),
        ),
    ];
    let mut wrong: Vec<String> = Vec::new();
    for (label, source) in &refused_either {
        let codes = compile_on_stack(source, ONE_MIB);
        if codes != ["T150"] && codes != ["T151"] {
            wrong.push(format!(
                "{label}: got {codes:?}, want [\"T150\"] or [\"T151\"]\n{source}"
            ));
        }
    }
    let edge = growing_method("method_chain", 100, 12);
    let codes = compile_on_stack(&edge, ONE_MIB);
    if !codes.is_empty() && codes != ["T151"] {
        wrong.push(format!(
            "twelve generics, 100 nested method-call arguments each: got {codes:?}, want [] or [\"T151\"]"
        ));
    }
    assert!(
        wrong.is_empty(),
        "{} programs answer wrongly:\n\n{}",
        wrong.len(),
        wrong.join("\n\n")
    );
}
