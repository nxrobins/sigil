//! Known gaps registered by the audit of 2026-11-22 (measured on `ebee71b3`): the executed half.
//!
//! WHY THIS FILE EXISTS. `crates/sigil-compiler/tests/known_gaps_2026_11_22.rs` pins wrong
//! VERDICTS. The gaps here are wrong VALUES: each program is accepted, as it should be or as its
//! verdict twin already pins, and then computes something its source does not mean. Only running
//! it shows that, so each test compiles a tool, runs it through `execute_ephemeral` with no
//! grants, and asserts the exact outcome beside a control one edit away that behaves correctly.
//!
//! HOW TO READ A FAILURE. Each `known_gap_*` test is written to FAIL on the day its gap closes
//! (the value becomes the control's, or the run traps where a trap is the right answer). The
//! closing change moves the entry in `tests/attack/KNOWN_GAPS.md` to CLOSED with it. Every value
//! is the one measured on `ebee71b3`; none depends on the input's length or on an address.
//!
//! Failure direction: these tests guard nothing anyone should rely on. Deleting one hides an
//! open gap.

use sigil_compiler::compile_tool;
use sigil_runtime::ephemeral::ToolError;
use sigil_runtime::execute_ephemeral;
use sigil_runtime::grants::IoGrants;

/// What one run of a tool did.
#[derive(Debug, PartialEq, Eq)]
enum Outcome {
    /// `tool_main` returned `0 - value`: the harness's way to read one integer back.
    Value(i64),
    /// The module trapped (a bounds check, a region limit, `unreachable`).
    Trap,
    /// `tool_main` returned a buffer.
    Output(Vec<u8>),
}

/// Compile `source` as `sigil forge` does, run it on `input` with no grants, and classify the
/// result. A program that does not compile, or that runs out of fuel, is a broken test.
fn run(source: &str, input: &[u8]) -> Outcome {
    let tool = compile_tool(source).unwrap_or_else(|error| {
        panic!("the program must compile: {error:?}\n--- source ---\n{source}")
    });
    match execute_ephemeral(&tool.wasm, input, 2_000_000, &IoGrants::none()) {
        Ok(result) => Outcome::Output(result.output),
        Err(ToolError::Trapped { message }) => {
            let prefix = "tool returned error (";
            match message.find(prefix) {
                Some(start) => {
                    let rest = &message[start + prefix.len()..];
                    let end = rest
                        .find(')')
                        .unwrap_or_else(|| panic!("malformed sentinel: {message}"));
                    Outcome::Value(
                        rest[..end]
                            .parse()
                            .unwrap_or_else(|error| panic!("bad sentinel in {message:?}: {error}")),
                    )
                }
                None => Outcome::Trap,
            }
        }
        Err(other) => panic!("unexpected failure: {other:?}\n--- source ---\n{source}"),
    }
}

// ── Code generation ────────────────────────────────────────────────────────────────────────

/// KNOWN GAP, OPEN (`tests/attack/KNOWN_GAPS.md`, "`alloc` truncates its size to 32 bits"):
/// `Vec::with_capacity(2^29 + 1)` asks for 2^32 + 8 bytes and gets 8, with the full capacity
/// recorded. The second push lands on the vector's own header and the third on element 0 of an
/// unrelated vector. With a capacity that fits, the other vector keeps its 1111.
#[test]
fn known_gap_vec_with_capacity_past_four_gib_overwrites_another_vector() {
    let program = |capacity: &str| {
        format!(
            "module tool;\n\
             pub fn tool_main(input_ptr: i64, input_len: i64) -> i64 ! {{ Alloc }} {{\n\
             \x20   let mut u: Vec<i64> = Vec::new();\n\
             \x20   u.push(1111);\n\
             \x20   let z: i64 = input_len - input_len;\n\
             \x20   let mut w: Vec<i64> = Vec::with_capacity({capacity} + z);\n\
             \x20   w.push(0);\n\
             \x20   w.push(u.buf - 16);\n\
             \x20   w.push(4242);\n\
             \x20   return 0 - u.get(0);\n}}\n"
        )
    };
    assert_eq!(
        run(&program("4"), b""),
        Outcome::Value(1111),
        "the control: a capacity that fits leaves the other vector alone"
    );
    assert_eq!(
        run(&program("536870913"), b""),
        Outcome::Value(4242),
        "known gap moved: update tests/attack/KNOWN_GAPS.md (\"`alloc` truncates its size to 32 bits\")"
    );
}

/// KNOWN GAP, OPEN ("A `Vec` grown inside a region is freed with the region"): the fifth push
/// reallocates inside the region, the region's end rewinds the allocator, and the array made
/// afterwards lands on the vector's storage. The same pushes in an ordinary block keep
/// 10, 40 and 50.
#[test]
fn known_gap_a_vec_grown_inside_a_region_is_freed_with_it() {
    let program = |open: &str, close: &str| {
        format!(
            "module tool;\n\
             pub fn tool_main(input_ptr: i64, input_len: i64) -> i64 ! {{ Alloc }} {{\n\
             \x20   let v: Vec<i64> = Vec::new();\n\
             \x20   v.push(10);\n\
             \x20   {open}\n\
             \x20       let a: i64 = v.push(20);\n\
             \x20       let b: i64 = v.push(30);\n\
             \x20       let c: i64 = v.push(40);\n\
             \x20       let d: i64 = v.push(50);\n\
             \x20   {close}\n\
             \x20   let pad: [i64; 8] = [7, 7, 7, 7, 7, 7, 7, 7];\n\
             \x20   return 0 - (v.get(0) * 1000000 + v.get(3) * 1000 + v.get(4));\n}}\n"
        )
    };
    assert_eq!(
        run(&program("if input_len >= 0 {", "}"), b""),
        Outcome::Value(10_040_050),
        "the control: the same pushes outside a region"
    );
    assert_eq!(
        run(&program("region scratch(4096) {", "};"), b""),
        Outcome::Value(30_094_865_915_843_072),
        "known gap moved: update tests/attack/KNOWN_GAPS.md (\"A `Vec` grown inside a region is freed with the region\")"
    );
}

/// KNOWN GAP, OPEN ("A 64-bit index is truncated before its bounds check"): index 2^32 reads
/// element 0 of a four-element array. Index 4 traps, as it should.
#[test]
fn known_gap_a_64_bit_index_is_truncated_before_its_bounds_check() {
    let program = |index: &str| {
        format!(
            "module tool;\n\
             pub fn tool_main(input_ptr: i64, input_len: i64) -> i64 ! {{ Alloc }} {{\n\
             \x20   let a: [i64; 4] = [11, 22, 33, 44];\n\
             \x20   let idx: i64 = {index} + input_len;\n\
             \x20   return 0 - a[idx];\n}}\n"
        )
    };
    assert_eq!(
        run(&program("4"), b""),
        Outcome::Trap,
        "the control: one past the end traps"
    );
    assert_eq!(
        run(&program("4294967296"), b""),
        Outcome::Value(11),
        "known gap moved: update tests/attack/KNOWN_GAPS.md (\"A 64-bit index is truncated before its bounds check\")"
    );
}

/// KNOWN GAP, OPEN ("`first()` and `last()` on a slice of 8-byte elements store past their
/// cell"): the `Option` cell is sized for a 4-byte payload and the element is stored at 8, so the
/// next allocation's first word overwrites the payload's high half. Read before that allocation
/// the high half is 0x01234567; read after it, it is the next array's length.
#[test]
fn known_gap_slice_first_stores_past_its_option_cell() {
    let program = |which: &str| {
        format!(
            "module tool;\n\
             fn get(o: Option<i64>) -> i64 {{\n\
             \x20   match o {{\n\
             \x20       Some(v) => {{ return v; }},\n\
             \x20       None => {{ return 0 - 1; }}\n\
             \x20   }}\n}}\n\
             pub fn tool_main(input_ptr: i64, input_len: i64) -> i64 ! {{ Alloc }} {{\n\
             \x20   let arr: [i64; 3] = [81985529216486895, 2, 3];\n\
             \x20   let s: &[i64] = &arr[0..3];\n\
             \x20   let f = s.first();\n\
             \x20   let before = get(f);\n\
             \x20   let other: [i64; 2] = [7, 8];\n\
             \x20   let after = get(f);\n\
             \x20   return 0 - ({which} >> 32);\n}}\n"
        )
    };
    assert_eq!(
        run(&program("before"), b""),
        Outcome::Value(19_088_743),
        "the control: the same cell read before the next allocation"
    );
    assert_eq!(
        run(&program("after"), b""),
        Outcome::Value(2),
        "known gap moved: update tests/attack/KNOWN_GAPS.md (\"`first()` and `last()` on a slice of 8-byte elements store past their cell\")"
    );
}

/// KNOWN GAP, OPEN ("`?` leaves a region without its limit check, and a negative limit is no
/// limit"), first half: 1000 bytes allocated in `region r(8)` trap at the region's end, unless
/// the body leaves through `?` (an explicit `return` there is refused as unsupported control
/// flow).
#[test]
fn known_gap_try_leaves_a_region_without_its_limit_check() {
    let program = |exit: &str| {
        format!(
            "module tool;\n\
             fn inner(o: Option<i64>) -> Option<i64> ! {{ Alloc }} {{\n\
             \x20   region r(8) {{\n\
             \x20       let big = alloc(1000);\n\
             \x20       {exit}\n\
             \x20       store8(big, v);\n\
             \x20   }};\n\
             \x20   return Some(1);\n}}\n\
             pub fn tool_main(input_ptr: i64, input_len: i64) -> i64 ! {{ Alloc }} {{\n\
             \x20   let n: Option<i64> = None;\n\
             \x20   match inner(n) {{\n\
             \x20       Some(x) => {{ return 0 - 1; }},\n\
             \x20       None => {{ return 0 - 2; }},\n\
             \x20   }}\n}}\n"
        )
    };
    assert_eq!(
        run(&program("let v = 5;"), b""),
        Outcome::Trap,
        "the control: the region's end checks its limit"
    );
    assert_eq!(
        run(&program("let v = o?;"), b""),
        Outcome::Value(2),
        "known gap moved: update tests/attack/KNOWN_GAPS.md (\"`?` leaves a region without its limit check, and a negative limit is no limit\")"
    );
}

/// The same entry, second half: a limit computed to -1 is compared unsigned after truncation, so
/// it allows about 4 GiB. A limit of 8 traps on the same 64 bytes.
#[test]
fn known_gap_a_negative_region_limit_is_no_limit() {
    let program = |limit: &str| {
        format!(
            "module tool;\n\
             pub fn tool_main(input_ptr: i64, input_len: i64) -> i64 ! {{ Alloc }} {{\n\
             \x20   let z: i64 = input_len - input_len;\n\
             \x20   region r({limit}) {{\n\
             \x20       let t = alloc(64);\n\
             \x20   }};\n\
             \x20   return 0 - 3;\n}}\n"
        )
    };
    assert_eq!(
        run(&program("z + 8"), b""),
        Outcome::Trap,
        "the control: 64 bytes exceed a limit of 8"
    );
    assert_eq!(
        run(&program("z - 1"), b""),
        Outcome::Value(3),
        "known gap moved: update tests/attack/KNOWN_GAPS.md (\"`?` leaves a region without its limit check, and a negative limit is no limit\")"
    );
}

// ── Names ──────────────────────────────────────────────────────────────────────────────────

/// KNOWN GAP, OPEN ("A user module named like a standard one replaces it inside the standard
/// library"): the injected `BoundedSet_str_16` calls `strings::str_bytes_eq`. A user module
/// named `strings` suppresses the standard one, and the set then uses the user's function, here
/// one that calls every pair of strings equal.
#[test]
fn known_gap_a_user_module_named_strings_replaces_the_standard_one() {
    let program = |user_module: &str| {
        format!(
            "module tool;\n\
             pub fn tool_main(input_ptr: i64, input_len: i64) -> i64 {{\n\
             \x20   let mut s = BoundedSet_str_16::new();\n\
             \x20   let a: bool = s.insert(\"apple\");\n\
             \x20   if s.contains(\"pear\") {{ return 0 - 5; }} else {{ return 0 - 6; }}\n}}\n\
             {user_module}"
        )
    };
    assert_eq!(
        run(&program(""), b""),
        Outcome::Value(6),
        "the control: a set holding \"apple\" does not contain \"pear\""
    );
    assert_eq!(
        run(
            &program(
                "module strings;\npub fn str_bytes_eq(a: str, b: str) -> bool { return true; }\n"
            ),
            b""
        ),
        Outcome::Value(5),
        "known gap moved: update tests/attack/KNOWN_GAPS.md (\"A user module named like a standard one replaces it inside the standard library\")"
    );
}

// The executed half of "A free function named like a mangled method defeats the effect check" is
// not in this file. The committed self-hosted compiler emitted a different module for that
// program than production did, and the never-diverge gate reads every program a test file here
// holds, so the program and its pin, a regression since remediation car C8 closed the entry
// (`shp_a_function_named_like_a_mangled_method_is_refused_by_production`), live in
// `selfhost_backend_parity.rs`, the one file that gate does not read.

// ── Type checker and information flow, executed ────────────────────────────────────────────

/// The executed half of "A pattern's enum name is not checked against the scrutinee's type":
/// `A::Deny` and `B::Allow` share tag 0, so a `match` on an `A` written with `B`'s patterns
/// answers Allow (1) for Deny. Written with `A`'s patterns it answers 0.
#[test]
fn known_gap_a_deny_value_takes_the_other_enums_allow_arm() {
    let program = |enum_in_pattern: &str| {
        format!(
            "module tool;\n\
             enum A {{ Deny, Allow }}\n\
             enum B {{ Allow, Deny }}\n\
             fn decide(a: A) -> i64 {{\n\
             \x20   match a {{\n\
             \x20       {enum_in_pattern}::Allow => {{ return 1; }},\n\
             \x20       {enum_in_pattern}::Deny => {{ return 0; }}\n\
             \x20   }}\n\
             \x20   return 9;\n}}\n\
             pub fn tool_main(input_ptr: i64, input_len: i64) -> i64 {{\n\
             \x20   let v: A = A::Deny;\n\
             \x20   return 0 - (decide(v) + 100);\n}}\n"
        )
    };
    assert_eq!(
        run(&program("A"), b""),
        Outcome::Value(100),
        "the control: the scrutinee's own enum in the patterns"
    );
    assert_eq!(
        run(&program("B"), b""),
        Outcome::Value(101),
        "known gap moved: update tests/attack/KNOWN_GAPS.md (\"A pattern's enum name is not checked against the scrutinee's type\")"
    );
}

/// The executed half of "A `let` label is not a floor for what the binding holds": the accepted
/// tool's only write to its output goes through a local declared @Secret, and the host receives
/// the input byte. Two inputs, so the test cannot pass on a constant.
#[test]
fn known_gap_an_accepted_tool_returns_the_byte_it_declared_secret() {
    let source = "module tool;\n\
         pub fn tool_main(input_ptr: i64, input_len: i64) -> i64 ! { Alloc } {\n\
         \x20   let out: i64 = alloc(1);\n\
         \x20   let mut key: i64 @Secret = 0;\n\
         \x20   key = load8(input_ptr);\n\
         \x20   store8(out, key);\n\
         \x20   return out * 4294967296 + 1;\n}\n";
    for input in [b"A", b"z"] {
        assert_eq!(
            run(source, input),
            Outcome::Output(input.to_vec()),
            "known gap moved: update tests/attack/KNOWN_GAPS.md (\"A `let` label is not a floor for what the binding holds\")"
        );
    }
}

// ── Host ───────────────────────────────────────────────────────────────────────────────────

/// KNOWN GAP, OPEN ("`fs_read` and `fs_list` tell existing paths from missing ones without a
/// grant"): with no grant at all, a path that exists is denied (403) and a path that does not is
/// "not found" (404), because the path is resolved before the grant is consulted. README: with
/// no grants "every FFI call returns 403".
#[test]
fn known_gap_fs_read_tells_existing_from_missing_paths_without_a_grant() {
    let source = "#[ring(outer)] #[trusted] module tool;\n\
         extern \"C\" fn fs_read(path: i32, path_len: i32) -> i64 ! { FFI, Unsafe };\n\
         pub fn tool_main(input_ptr: i32, input_len: i32) -> i64 ! { FsIO, Alloc, FFI, Unsafe } {\n\
         \x20   return fs_read(input_ptr, input_len);\n}\n";
    let existing = concat!(env!("CARGO_MANIFEST_DIR"), "/Cargo.toml");
    let missing = concat!(
        env!("CARGO_MANIFEST_DIR"),
        "/no-such-file-for-the-known-gap"
    );
    assert!(
        std::path::Path::new(existing).is_file() && !std::path::Path::new(missing).exists(),
        "the two probe paths must be one real file and one absent path"
    );
    assert_eq!(
        run(source, existing.as_bytes()),
        Outcome::Value(403),
        "the control: an existing file is denied without a grant"
    );
    assert_eq!(
        run(source, missing.as_bytes()),
        Outcome::Value(404),
        "known gap moved: update tests/attack/KNOWN_GAPS.md (\"`fs_read` and `fs_list` tell existing paths from missing ones without a grant\")"
    );
}
