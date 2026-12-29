//! Finding P1 regression: the parser's recursive descent must be depth-
//! bounded. Before the S007 cap, a few hundred nested parens (or ~1000
//! unary operators) — a source far under the 5 MB cap — overflowed the
//! stack and aborted the whole process. These tests assert the parser now
//! raises S007 instead. Crucially, the tests *completing at all* (rather
//! than aborting the test binary with a stack overflow) is the core
//! assertion: an unbounded parser would take the process down with it.

use sigil_compiler::compile_named_module;

fn wrap_expr(expr: &str) -> String {
    format!(
        "module sigil;\n\
         entry actor Main {{\n\
         \x20   on Tick() -> i64 {{\n\
         \x20       let r: i64 = {expr};\n\
         \x20       return 1;\n\
         \x20   }}\n\
         }}\n"
    )
}

fn emitted_codes(source: String) -> Vec<String> {
    // `cargo test` runs each test on a spawned thread whose default stack
    // (~2 MB) is far smaller than the main-thread stack (8 MB) the CLI
    // compiles on. The parser no longer depends on that (it descends on a
    // stack it provisions; `the_nesting_cap_does_not_depend_on_the_callers_stack`
    // below), but `compile_named_module` runs the whole pipeline, and the
    // passes after the parser walk the tree on the caller's stack. Run the
    // compile on a thread with a generous stack so this test reproduces the
    // real deployment. If the cap ever regressed, a thread would
    // stack-overflow and abort the whole test process — which is itself the
    // failure signal.
    std::thread::Builder::new()
        .stack_size(32 * 1024 * 1024)
        .spawn(
            move || match compile_named_module("depth_cap".to_string(), source) {
                Ok(_) => Vec::new(),
                Err(err) => err
                    .diagnostics()
                    .iter()
                    .map(|d| d.code().as_str().to_string())
                    .collect(),
            },
        )
        .expect("spawn parse thread")
        .join()
        .expect("parse thread panicked")
}

#[test]
fn deeply_nested_parens_raise_s007_not_stack_overflow() {
    // ~5000 deep: without the cap this reliably stack-overflowed.
    let expr = format!("{}1{}", "(".repeat(5000), ")".repeat(5000));
    let codes = emitted_codes(wrap_expr(&expr));
    assert!(
        codes.iter().any(|c| c == "S007"),
        "expected S007 for deep paren nesting, got {codes:?}"
    );
}

#[test]
fn deep_unary_chain_raises_s007_not_stack_overflow() {
    // ~5000 unary minus: the other reported overflow vector.
    let expr = format!("{}1", "-".repeat(5000));
    let codes = emitted_codes(wrap_expr(&expr));
    assert!(
        codes.iter().any(|c| c == "S007"),
        "expected S007 for deep unary chain, got {codes:?}"
    );
}

#[test]
fn moderate_nesting_is_accepted() {
    // Well under the cap — must still compile cleanly, so the cap does not
    // regress ordinary (even generously nested) code.
    let expr = format!("{}1{}", "(".repeat(32), ")".repeat(32));
    let codes = emitted_codes(wrap_expr(&expr));
    assert!(
        !codes.iter().any(|c| c == "S007"),
        "moderate nesting must not trip the depth cap, got {codes:?}"
    );
}

#[test]
fn deeply_nested_if_statements_raise_s007_not_stack_overflow() {
    // `if true { if true { … return 1; … } }` — statement-BLOCK nesting, a
    // recursion path (block → statement → if → block) entirely separate from
    // expression nesting. Before the block guard this still overflowed.
    let n = 5000;
    let src = format!(
        "module sigil;\nentry actor Main {{\n  on Tick() -> i64 {{\n{}    return 1;\n{}  }}\n}}\n",
        "    if true {\n".repeat(n),
        "    }\n".repeat(n),
    );
    let codes = emitted_codes(src);
    assert!(
        codes.iter().any(|c| c == "S007"),
        "deep if-statement nesting must raise S007, got {codes:?}"
    );
}

#[test]
fn deeply_nested_type_expression_raises_s007_not_stack_overflow() {
    // `let r: (((( … i64 … )))) = 1;` — type-expression grouping nesting, which
    // recurses through parse_type_expr, again separate from expression nesting.
    let n = 5000;
    let ty = format!("{}i64{}", "(".repeat(n), ")".repeat(n));
    let src = format!(
        "module sigil;\nentry actor Main {{\n  on Tick() -> i64 {{\n    let r: {ty} = 1;\n    return 1;\n  }}\n}}\n"
    );
    let codes = emitted_codes(src);
    assert!(
        codes.iter().any(|c| c == "S007"),
        "deep type-expression nesting must raise S007, got {codes:?}"
    );
}

/// The exact parser diagnostic codes for `text`, parsed on a thread whose stack
/// is `caller_stack` bytes. A descent that needs more than the caller has takes
/// the whole test process down, which is the failure signal.
fn parse_codes_on(caller_stack: usize, text: String) -> Vec<String> {
    use sigil_compiler::{parser, source::SourceFile};
    std::thread::Builder::new()
        .stack_size(caller_stack)
        .spawn(move || {
            let (_program, diagnostics) = parser::parse(&SourceFile::new("depth_cap.sigil", text));
            diagnostics
                .iter()
                .map(|d| d.code().as_str().to_string())
                .collect()
        })
        .expect("spawn caller thread")
        .join()
        .expect("caller thread panicked")
}

fn nested_enum_constructors(n: usize) -> String {
    format!(
        "module m;\nenum E {{ V(i64), N }}\nfn f(x: i64, b: bool) -> i64 {{\nlet y = {}1{};\nreturn 0;\n}}\n",
        "E::V(".repeat(n),
        ")".repeat(n)
    )
}

#[test]
fn deeply_nested_fstrings_raise_s007_not_stack_overflow() {
    // IR-01 class h: `f"{f"{f"{ … }"}"}"`. Each hole re-entered the LEXER
    // (`lex_fstring` -> `lex_one_token` -> `lex_fstring`), which ran before the
    // parser and had no depth bound: 2,281 levels overflowed the debug build's
    // 8 MB stack, and 20,000 overflow this thread's 32 MB. The lexer now keeps
    // the enclosing f-strings on an explicit stack, so the parser's cap is
    // reached and gives the verdict.
    let n = 20_000;
    let expr = format!("{}1{}", "f\"{".repeat(n), "}\"".repeat(n));
    let codes = emitted_codes(wrap_expr(&expr));
    // Exactly the codes of any expression nest past the cap: the S007, then
    // the enclosing block reporting the input the cap skipped.
    assert_eq!(codes, ["S007", "P001"]);
}

#[test]
fn the_nesting_cap_does_not_depend_on_the_callers_stack() {
    // IR-01 class k: 121 nested `E::V(...)` is UNDER the cap, and its descent
    // needed more than the 8 MB main thread of the debug build, so a legal
    // program aborted the process (and any deeper one aborted before S007
    // could fire). The cap is only a bound if the stack under it has a known
    // size: the parser now runs its descent on a stack it provisions itself.
    //
    // 512 KiB is a quarter of a default Rust thread and a sixteenth of the main
    // thread: far too little for either input below on the caller's own stack.
    const CALLER_STACK: usize = 512 * 1024;

    // The audit's reproduction: legal, so it parses with no diagnostic at all.
    let legal = parse_codes_on(CALLER_STACK, nested_enum_constructors(121));
    assert_eq!(
        legal,
        Vec::<String>::new(),
        "121 nested constructors are under the cap and must parse clean"
    );

    // Past the cap: one S007, then the enclosing block reports the input the
    // cap skipped. Same codes as on a 32 MB stack.
    let over = parse_codes_on(CALLER_STACK, nested_enum_constructors(400));
    assert_eq!(over, vec!["S007".to_string(), "P001".to_string()]);
    assert_eq!(
        over,
        parse_codes_on(32 * 1024 * 1024, nested_enum_constructors(400)),
        "the verdict must not depend on the caller's stack"
    );
}

// ── every recursion in the parser passes the cap (F1 review 1, B1) ──────────
//
// Nested actors showed that a recursion the cap never sees is not bounded by a
// larger stack, only delayed: `parse_actor`'s misplaced-item branch called
// `parse_item`, which calls `parse_actor`, with no nesting guard, and 8,000
// `actor A{` (64,010 bytes, inside forge's cap) overflowed the parser's own
// 64 MiB stack. The shape is pinned below; the fence after it reads the
// parser's source and holds the rule for every recursion, found or not.

#[test]
fn deeply_nested_actors_raise_s007_not_stack_overflow() {
    let source = format!("module m;\n{}", "actor A{".repeat(8_000));
    let codes = emitted_codes(source);
    // The whole sequence, as runs of one code. 129 actors are opened: the
    // outermost, then one for each of the cap's 128 levels. Each actor after
    // the first is refused as an item of an actor's body (P011), the 130th
    // included, and that one is where the cap stops the descent (S007). The
    // 129 that were opened then each lack their `}` (P001).
    let mut runs: Vec<(&str, usize)> = Vec::new();
    for code in &codes {
        match runs.last_mut() {
            Some((last, count)) if *last == code.as_str() => *count += 1,
            _ => runs.push((code.as_str(), 1)),
        }
    }
    assert_eq!(runs, [("P011", 129), ("S007", 1), ("P001", 129)]);
}

use std::collections::{BTreeMap, BTreeSet};

/// The methods of `impl Parser` in `source`, each with the methods it calls
/// OUTSIDE a nesting guard, and the set of methods that take a guard.
///
/// Read from the text, line by line, the way the other source fences here do.
///
/// A CALL is a method's name written right after `.` or `::`, whatever the
/// receiver and wherever the line breaks: `self.name(`, the chain rustfmt
/// splits as `self` / `.name(`, `Self::name(self)`, `Parser::name(self)`, and
/// the method passed as a value. Those are the ways Rust spells a call to an
/// inherent method. The first version matched `self.name(` on one line and
/// missed five live calls (F1 review 2). This reading errs toward MORE edges:
/// a name after `.` or `::` in a string or a trailing comment, or a field or
/// another type's method of the same name, adds one.
///
/// A call is GUARDED when it sits between a line that tests
/// `self.enter_nesting()` and the next `self.exit_nesting()` of the same
/// method. That half is by position: it does not prove the guard is held on
/// every path to the call, which is why the fence pins the methods that take a
/// guard, so that a new guard site is read by a person. A guard whose own call
/// is split across lines is not read as one (its calls count as unguarded),
/// and a method whose guards and exits do not pair up is refused here.
///
/// What a green run does NOT show: a method that recursed through a function
/// outside `impl Parser`, or by building a second parser, whose nesting count
/// would start again at zero. Neither exists in the source this was written
/// against (the type is named only where it is defined and where an entry
/// builds it); the scan would not report either.
fn unguarded_parser_calls(source: &str) -> (BTreeMap<String, BTreeSet<String>>, BTreeSet<String>) {
    let lines: Vec<&str> = source.lines().collect();
    let start = lines
        .iter()
        .position(|l| l.starts_with("impl Parser {"))
        .expect("the source has an `impl Parser` block");
    let end = start
        + lines[start..]
            .iter()
            .position(|l| *l == "}")
            .expect("the `impl Parser` block closes");

    let method_name = |line: &str| -> Option<String> {
        let rest = line.strip_prefix("    ")?;
        let rest = rest
            .strip_prefix("pub(crate) ")
            .or_else(|| rest.strip_prefix("pub "))
            .unwrap_or(rest);
        let rest = rest.strip_prefix("fn ")?;
        let name: String = rest
            .chars()
            .take_while(|c| c.is_alphanumeric() || *c == '_')
            .collect();
        (!name.is_empty()).then_some(name)
    };
    let names: BTreeSet<String> = lines[start..end]
        .iter()
        .filter_map(|l| method_name(l))
        .collect();

    let mut calls: BTreeMap<String, BTreeSet<String>> = BTreeMap::new();
    let mut guards: BTreeSet<String> = BTreeSet::new();
    let mut current: Option<String> = None;
    let mut guarded = false;
    let mut open_guards = 0i64;
    // The code line before this one, for a name that starts a line.
    let mut previous = "";
    for line in &lines[start + 1..end] {
        if let Some(name) = method_name(line) {
            assert_eq!(open_guards, 0, "a guard is left open before `{name}`");
            calls.entry(name.clone()).or_default();
            current = Some(name);
            guarded = false;
            previous = "";
            continue;
        }
        let Some(method) = &current else { continue };
        if line.trim_start().starts_with("//") {
            continue;
        }
        if line.contains("self.enter_nesting()") && method != "enter_nesting" {
            guarded = true;
            open_guards += 1;
            guards.insert(method.clone());
        }
        for (before, word) in identifiers(line) {
            let before = match before.trim_end() {
                "" => previous,
                text => text,
            };
            let called = before.ends_with('.') || before.ends_with("::");
            if called && names.contains(word) && !guarded {
                calls
                    .entry(method.clone())
                    .or_default()
                    .insert(word.to_string());
            }
        }
        previous = line.trim_end();
        if line.contains("self.exit_nesting()") && method != "exit_nesting" {
            guarded = false;
            open_guards -= 1;
        }
    }
    assert_eq!(
        open_guards, 0,
        "a guard is left open at the end of the block"
    );
    (calls, guards)
}

/// The identifiers of `line`, each with the text of the line before it.
fn identifiers(line: &str) -> Vec<(&str, &str)> {
    let mut found = Vec::new();
    let mut start = None;
    let ends = line
        .char_indices()
        .chain(std::iter::once((line.len(), ' ')));
    for (at, c) in ends {
        match (start, c.is_alphanumeric() || c == '_') {
            (None, true) => start = Some(at),
            (Some(from), false) => {
                found.push((&line[..from], &line[from..at]));
                start = None;
            }
            _ => {}
        }
    }
    found
}

/// A cycle among `calls`, as the methods on it, or `None`.
fn a_cycle(calls: &BTreeMap<String, BTreeSet<String>>) -> Option<Vec<String>> {
    fn visit(
        node: &str,
        calls: &BTreeMap<String, BTreeSet<String>>,
        path: &mut Vec<String>,
        done: &mut BTreeSet<String>,
    ) -> Option<Vec<String>> {
        if let Some(at) = path.iter().position(|n| n == node) {
            return Some(path[at..].to_vec());
        }
        if done.contains(node) {
            return None;
        }
        path.push(node.to_string());
        for callee in calls.get(node).into_iter().flatten() {
            if let Some(cycle) = visit(callee, calls, path, done) {
                return Some(cycle);
            }
        }
        path.pop();
        done.insert(node.to_string());
        None
    }
    let mut done = BTreeSet::new();
    calls
        .keys()
        .find_map(|start| visit(start, calls, &mut Vec::new(), &mut done))
}

/// THE RULE: the parser has no recursion that avoids `enter_nesting`. With the
/// guarded calls removed, its call graph must have no cycle: a cycle there is
/// a descent whose depth only the stack bounds.
#[test]
fn every_recursion_in_the_parser_passes_the_nesting_cap() {
    let (calls, guards) = unguarded_parser_calls(include_str!("../src/parser.rs"));
    // Anti-vacuity: the scan found the parser, and its guards.
    assert!(calls.len() > 200, "only {} methods found", calls.len());
    assert_eq!(
        a_cycle(&calls),
        None,
        "these parser methods call each other in a cycle that never passes \
         `enter_nesting`: nesting there is bounded only by the stack. Guard \
         one call on the cycle, as `parse_prefix_expr` does."
    );
    assert_eq!(
        guards.into_iter().collect::<Vec<_>>(),
        [
            "parse_actor",
            "parse_braced_block",
            "parse_if_statement",
            "parse_prefix_expr",
            "parse_type_expr",
        ],
        "the set of methods that take a nesting guard changed: check the new \
         site pairs its guard with an exit, then update this list"
    );
}

/// SC-P4: the fence above is an absence claim, so its detector is proven here
/// on planted sources: an unguarded cycle is found, the same cycle with a
/// guard is not, and a guard on a DIFFERENT call does not hide it.
#[test]
fn the_recursion_fence_detects_a_planted_cycle() {
    let planted = |b_body: &str| {
        format!(
            "impl Parser {{\n    fn a(&mut self) {{\n        self.b();\n    }}\n    fn b(&mut self) {{\n{b_body}    }}\n    fn c(&mut self) {{}}\n}}\n"
        )
    };
    let cycle = |source: String| a_cycle(&unguarded_parser_calls(&source).0);

    assert_eq!(
        cycle(planted("        self.a();\n")),
        Some(vec!["a".to_string(), "b".to_string()])
    );
    assert_eq!(
        cycle(planted(
            "        if !self.enter_nesting() {\n            return;\n        }\n        self.a();\n        self.exit_nesting();\n"
        )),
        None
    );
    assert_eq!(
        cycle(planted(
            "        if self.enter_nesting() {\n            self.c();\n            self.exit_nesting();\n        }\n        self.a();\n"
        )),
        Some(vec!["a".to_string(), "b".to_string()])
    );

    // Every spelling of the call (F1 review 2). The first is the one rustfmt
    // produces for a long chain, and five live calls in the parser have it.
    for spelling in [
        "        return self\n            .a()\n            .map(Item::Planted);\n",
        "        Self::a(self);\n",
        "        Parser::a(self);\n",
        "        let again = Self::a;\n        again(self);\n",
        "        self.\n            a();\n",
    ] {
        assert_eq!(
            cycle(planted(spelling)),
            Some(vec!["a".to_string(), "b".to_string()]),
            "this spelling of an unguarded call to `a` was not seen:\n{spelling}"
        );
    }
    // The control for the split spelling: under a guard it is no cycle.
    assert_eq!(
        cycle(planted(
            "        if !self.enter_nesting() {\n            return;\n        }\n        self\n            .a();\n        self.exit_nesting();\n"
        )),
        None
    );
}

/// The same proof on the parser itself, for the shape that found B1: an
/// unguarded `self.parse_item()` planted in an item parser that `parse_item`
/// reaches. Four of the five are reached only through a call rustfmt split
/// after `self`, which the first version of the fence did not read, so it
/// reported no cycle for them.
#[test]
fn the_recursion_fence_detects_a_planted_item_recursion_in_the_parser() {
    let parser = include_str!("../src/parser.rs");
    for method in [
        "parse_impl_block",
        "parse_cap_type",
        "parse_state_def",
        "parse_type_alias",
        "parse_trait",
    ] {
        let header = format!("    fn {method}(");
        let at = parser
            .find(&header)
            .unwrap_or_else(|| panic!("the parser has a method `{method}`"));
        let body = at + parser[at..].find(" {\n").expect("the method's body opens") + " {\n".len();
        let planted = format!(
            "{}        self.parse_item();\n{}",
            &parser[..body],
            &parser[body..]
        );
        let mut on_cycle = a_cycle(&unguarded_parser_calls(&planted).0)
            .unwrap_or_else(|| panic!("an unguarded `parse_item` in `{method}` was not seen"));
        on_cycle.sort();
        let mut expected = ["parse_item", method];
        expected.sort();
        assert_eq!(
            on_cycle, expected,
            "the planted recursion is the cycle reported"
        );
    }
}
