//! Source fence for the walker blind-spot class (F005 — the recurring
//! "structural walker forgot an arm" defect: PRs #29, #89, #343, #418, #463).
//!
//! The primary defense is compile-time: every security-relevant `Type`
//! walker is a TOTAL match (no `_` arm), so a new `Type` variant fails to
//! compile until each walker classifies it. Each walker is pinned with
//! `#[deny(clippy::wildcard_enum_match_arm)]` so a wildcard can't come back
//! without tripping the CI clippy gate (`-D warnings`).
//!
//! THIS test pins the pin: deleting one of those attributes (which would
//! silently re-open the wildcard path) fails here until the census below is
//! deliberately edited. Feature-INDEPENDENT pure source scan — house
//! pattern: z3_guard_fences.rs.

use std::fs;
use std::path::{Path, PathBuf};

fn compiler_src() -> PathBuf {
    Path::new(env!("CARGO_MANIFEST_DIR")).join("src")
}

/// (file, walker fn name) pairs that MUST carry the deny attribute.
/// Adding a new security walker (any `Type` walker whose verdict feeds an
/// accept/reject decision)? Add it here AND give it a total match — see the
/// fn docs on `type_contains_cap` for the classification rules.
const FENCED_WALKERS: &[(&str, &str)] = &[
    ("type_check/resolve.rs", "type_contains_cap"),
    ("type_check/resolve.rs", "type_contains_never"),
    ("type_check/resolve.rs", "type_contains_typestate"),
    ("type_check/resolve.rs", "type_contains_wide_int"),
    // SD-1 (owner decision b): the `==`/`!=` operand classifier behind T055.
    ("type_check/resolve.rs", "equality_operand"),
    // IR-01 f: the total match moved from the `type_is_reassignable` wrapper into its
    // visited-set walk.
    ("type_check/resolve.rs", "reassignable_walk"),
    // Remediation defect ST-1, C3 review 1: the walk behind `fills_unknown_part`, which refuses a
    // value written into a part its place leaves unknown.
    ("type_check/resolve.rs", "unknown_part_filled"),
    ("ring_check.rs", "is_owned_cap"),
    ("ring_check.rs", "contains_cap_ref"),
];

const DENY_ATTR: &str = "#[deny(clippy::wildcard_enum_match_arm)]";

/// True if `line` is the DEFINITION line of `name` (not a call site or a
/// prose mention in a doc comment), at any of the visibilities a walker has:
/// `equality_operand` is `pub(crate)` because the AIR lowering calls it too.
fn is_fn_def(line: &str, name: &str) -> bool {
    let t = line.trim_start();
    ["", "pub(super) ", "pub(crate) "]
        .iter()
        .any(|vis| t.starts_with(&format!("{vis}fn {name}(")))
}

/// The source of `file` under the compiler's `src/`.
fn read_src(file: &str) -> String {
    let path = compiler_src().join(file);
    fs::read_to_string(&path).unwrap_or_else(|e| panic!("read {} failed: {e}", path.display()))
}

/// The index of `fn name`'s definition line in `lines`.
fn fn_def_line(lines: &[&str], name: &str) -> Option<usize> {
    lines.iter().position(|l| is_fn_def(l, name))
}

/// Whether the definition at `fn_line` is immediately preceded by `DENY_ATTR` (within the two
/// lines above it).
fn carries_deny_attr(lines: &[&str], fn_line: usize) -> bool {
    lines[fn_line.saturating_sub(2)..fn_line]
        .iter()
        .any(|l| l.trim() == DENY_ATTR)
}

/// The index of the first line in the body of the fn defined at `fn_line` that re-opens the
/// wildcard path (a `_ =>` arm, or an `#[allow]` of the lint), walking the body by brace depth.
fn first_wildcard_line(lines: &[&str], fn_line: usize) -> Option<usize> {
    let mut depth = 0i32;
    let mut entered = false;
    for (off, line) in lines[fn_line..].iter().enumerate() {
        for ch in line.chars() {
            match ch {
                '{' => {
                    depth += 1;
                    entered = true;
                }
                '}' => depth -= 1,
                _ => {}
            }
        }
        let code = line.split("//").next().unwrap_or("").trim();
        if code.starts_with("_ =>") || code.contains("#[allow(clippy::wildcard_enum_match_arm)]") {
            return Some(fn_line + off);
        }
        if entered && depth == 0 {
            break;
        }
    }
    None
}

#[test]
fn every_security_walker_carries_the_wildcard_deny_attribute() {
    for (file, name) in FENCED_WALKERS {
        let src = read_src(file);
        let lines: Vec<&str> = src.lines().collect();
        let fn_line = fn_def_line(&lines, name).unwrap_or_else(|| {
            panic!(
                "`fn {name}` not found in {file} — if the walker moved or was \
                 renamed, update FENCED_WALKERS in walker_fence.rs"
            )
        });
        assert!(
            carries_deny_attr(&lines, fn_line),
            "{file}: `fn {name}` must be immediately preceded by `{DENY_ATTR}` — \
             the walker blind-spot fence (F005). A wildcard arm in a security \
             walker is exactly how the T183/T184/T186/T242 cap-smuggling class \
             regressed; if you believe this walker no longer needs the fence, \
             edit FENCED_WALKERS deliberately and say why in the PR."
        );
    }
}

/// The walkers' matches must stay TOTAL: no wildcard arm inside any fenced
/// walker's body. (Clippy enforces this too via the deny attribute; this
/// text-level check also fires in `cargo test` where clippy doesn't run,
/// and catches a `#[allow]` sneaked between the deny and the match.)
#[test]
fn fenced_walker_bodies_have_no_wildcard_arm() {
    for (file, name) in FENCED_WALKERS {
        let src = read_src(file);
        let lines: Vec<&str> = src.lines().collect();
        let fn_line = fn_def_line(&lines, name).expect("definition located by the sibling test");
        if let Some(line) = first_wildcard_line(&lines, fn_line) {
            panic!(
                "{file}: `fn {name}` line {} re-opens the wildcard path — the \
                 walker blind-spot fence (F005) requires a TOTAL match; classify \
                 the variant explicitly instead",
                line + 1,
            );
        }
    }
}

/// SC-P4: both tests above assert an ABSENCE, so each detector is shown catching an omission
/// planted in a real fenced walker, `unknown_part_filled` (remediation defect ST-1, C3 review 2,
/// N-a, which planted the first two by hand: each turned one test above red). The unedited walker
/// is the control: it passes both detectors, so neither is passing by flagging everything.
#[test]
fn the_fence_detectors_catch_an_omission_planted_in_a_walker() {
    let name = "unknown_part_filled";
    let src = read_src("type_check/resolve.rs");
    let lines: Vec<&str> = src.lines().collect();
    let fn_line = fn_def_line(&lines, name).expect("the walker is fenced above");
    assert!(
        carries_deny_attr(&lines, fn_line),
        "control: the walker is fenced"
    );
    assert_eq!(
        first_wildcard_line(&lines, fn_line),
        None,
        "control: the walker is total"
    );
    let match_line = (fn_line..lines.len())
        .find(|&i| lines[i].trim_start().starts_with("match "))
        .expect("the walker's body is a match");

    // The deny attribute deleted.
    let without_attr: Vec<&str> = lines
        .iter()
        .enumerate()
        .filter(|&(i, l)| !(i < fn_line && i + 2 >= fn_line && l.trim() == DENY_ATTR))
        .map(|(_, l)| *l)
        .collect();
    let moved = fn_def_line(&without_attr, name).expect("still defined");
    assert!(
        !carries_deny_attr(&without_attr, moved),
        "a deleted deny attribute must be caught"
    );

    // A wildcard arm planted as the match's first arm, and an `#[allow]` of the lint planted
    // above the match: each is caught at the line it was planted on.
    for planted in [
        "        _ => false,",
        "    #[allow(clippy::wildcard_enum_match_arm)]",
    ] {
        let at = if planted.contains("_ =>") {
            match_line + 1
        } else {
            match_line
        };
        let mut edited = lines.clone();
        edited.insert(at, planted);
        assert_eq!(
            first_wildcard_line(&edited, fn_line),
            Some(at),
            "a planted `{}` must be caught",
            planted.trim()
        );
    }
}
