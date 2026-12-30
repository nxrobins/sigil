//! Scratch: fuel-ceiling census and AIR label dump for the Handwired
//! experiment (the dated `handwired-2026-10-29` experiment write-up). An
//! example binary
//! run by hand, not a gate:
//!
//!     cargo run -p sigil-compiler --no-default-features --example fuel_census -- census <root>...
//!     cargo run -p sigil-compiler --no-default-features --example fuel_census -- labels <file.sigil>
//!     cargo run -p sigil-compiler --no-default-features --example fuel_census -- functions <root>...
//!     cargo run -p sigil-compiler --no-default-features --example fuel_census -- concat <file.sigil>...
//!
//! `census` walks every `.sigil` under the roots, compiles each with
//! `compile_module`, and prints one TSV row per file: whether
//! `FuelPlan::is_workload_ceiling` holds, and which of the five
//! ceiling-clearing shapes the post-insertion AIR contains (an unbounded
//! block carrying a fuel or call site, an indirect call, an actor op,
//! `str ==`, a call-graph cycle). The shape set is re-derived here and
//! compared with the planner's verdict in the `agree` column; a `no` there
//! means this re-derivation has drifted from `fuel::insert` and the row's
//! shape column is untrusted (the `ceiling` column is still the planner's).
//! The last column, `codes`, is `-` for a compiling file so that no row
//! ends in a tab (the hygiene lane's whitespace check covers `.tsv`).
//!
//! `functions` prints one TSV row per AIR FUNCTION instead of per file: the
//! frame unit of the actor-live model (docs/specs/actor-live.md AL-1: the fuel
//! grant is restored before each top-level dispatch and a synchronous call
//! tree shares it). A function's `frame_ceiling` is true when its own body
//! and every function its direct-call tree reaches are free of unbounded
//! blocks, indirect calls, `str ==` and cycles. Sends, asks and spawns are
//! NOT poison here — they bill another actor's dispatch, i.e. they are the
//! frame boundary — and are counted in `actor_ops` instead. This is a
//! different question from the planner's whole-module flag, not a
//! re-derivation of it, so there is no `agree` column.
//!
//! `concat` joins several files into one module the way the selfhost
//! differentials do (keep the first file's `module` line, drop the others')
//! and prints `functions` rows for the result — the only way the
//! self-hosted compiler compiles, since its files are one logical module.
//!
//! `labels` prints the AIR label contract of every value the compiler kept
//! a contract for, as JSON. It is the ONLY SIGIL input the Handwired demo's
//! gradient mask reads: an `Inferred` contract is printed as such and the
//! demo refuses to treat it as readable (fail closed).

use std::collections::BTreeSet;
use std::env;
use std::fs;
use std::path::{Path, PathBuf};
use std::process::ExitCode;

use sigil_compiler::air::{AirFunction, AirFunctionKind, AirLabelContract, AirProgram, AirStmt};
use sigil_compiler::compile_module;

fn main() -> ExitCode {
    let args: Vec<String> = env::args().skip(1).collect();
    match args.split_first() {
        Some((mode, rest)) if mode == "census" && !rest.is_empty() => census(rest),
        Some((mode, rest)) if mode == "labels" && rest.len() == 1 => labels(Path::new(&rest[0])),
        Some((mode, rest)) if mode == "functions" && !rest.is_empty() => functions(rest),
        Some((mode, rest)) if mode == "concat" && !rest.is_empty() => concat(rest),
        _ => {
            eprintln!(
                "usage: fuel_census census <root>... | labels <file.sigil> | functions <root>... | concat <file.sigil>..."
            );
            ExitCode::from(2)
        }
    }
}

fn collect(roots: &[String]) -> Vec<PathBuf> {
    let mut files = Vec::new();
    for root in roots {
        let path = PathBuf::from(root);
        if path.is_file() {
            files.push(path);
        } else {
            walk(&path, &mut files);
        }
    }
    files.sort();
    files
}

fn census(roots: &[String]) -> ExitCode {
    println!("path\tclass\tceiling\tshapes\tagree\tfunctions\tsites\tbudget\teffects\tcodes");
    for path in collect(roots) {
        let display = path.to_string_lossy().replace('\\', "/");
        let Ok(source) = fs::read_to_string(&path) else {
            println!("{display}\tnon-utf8\t\t\t\t\t\t\t\t");
            continue;
        };
        match compile_module(&source) {
            Ok(c) => {
                let shapes = ceiling_clearing_shapes(&c.air);
                let ceiling = c.fuel_plan.is_workload_ceiling;
                let agree = if shapes.is_empty() == ceiling {
                    "yes"
                } else {
                    "no"
                };
                println!(
                    "{display}\tok\t{ceiling}\t{}\t{agree}\t{}\t{}\t{}\t{}\t-",
                    join(shapes.iter().copied()),
                    c.air.functions.len(),
                    c.fuel_plan.inserted_sites,
                    c.fuel_plan.recommended_budget,
                    c.effects_required.join(","),
                );
            }
            Err(e) => {
                let codes: BTreeSet<String> = e
                    .diagnostics()
                    .iter()
                    .map(|d| format!("{:?}", d.code()))
                    .collect();
                println!(
                    "{display}\treject\t\t\t\t\t\t\t\t{}",
                    join(codes.iter().map(String::as_str))
                );
            }
        }
    }
    ExitCode::SUCCESS
}

fn join<'a>(items: impl Iterator<Item = &'a str>) -> String {
    items.collect::<Vec<_>>().join(",")
}

fn walk(dir: &Path, out: &mut Vec<PathBuf>) {
    let Ok(entries) = fs::read_dir(dir) else {
        eprintln!("skipping unreadable directory {}", dir.display());
        return;
    };
    for entry in entries.flatten() {
        let path = entry.path();
        if path.is_dir() {
            walk(&path, out);
        } else if path.extension().is_some_and(|x| x == "sigil") {
            out.push(path);
        }
    }
}

/// The five AIR shapes that make `fuel::insert` clear `is_workload_ceiling`,
/// re-derived from the post-insertion program. Mirrors the planner's own
/// per-site rule: an unbounded block (no static multiplicity) only counts
/// when it carries a fuel decrement or a direct call.
fn ceiling_clearing_shapes(program: &AirProgram) -> BTreeSet<&'static str> {
    let mut shapes = BTreeSet::new();
    let count = program.functions.len();
    let mut edges: Vec<Vec<usize>> = vec![Vec::new(); count];
    for (index, function) in program.functions.iter().enumerate() {
        for block in &function.blocks {
            let multiplicity = function
                .block_static_multiplicity
                .get(block.id.0 as usize)
                .copied()
                .flatten();
            for stmt in &block.stmts {
                match stmt {
                    AirStmt::FuelDecrement { .. } => {
                        if multiplicity.is_none() {
                            shapes.insert("unbounded");
                        }
                    }
                    AirStmt::Call { func, .. } => {
                        if (func.0 as usize) < count {
                            edges[index].push(func.0 as usize);
                        }
                        if multiplicity.is_none() {
                            shapes.insert("unbounded");
                        }
                    }
                    AirStmt::CallIndirect { .. } => {
                        shapes.insert("indirect");
                    }
                    AirStmt::MessageSend { .. }
                    | AirStmt::MessageAsk { .. }
                    | AirStmt::SpawnActor { .. } => {
                        shapes.insert("actor");
                    }
                    AirStmt::StrBytesEq { .. } => {
                        shapes.insert("str_eq");
                    }
                    _ => {}
                }
            }
        }
    }
    if has_cycle(&edges) {
        shapes.insert("cycle");
    }
    shapes
}

fn has_cycle(edges: &[Vec<usize>]) -> bool {
    // 0 = unvisited, 1 = on the current path, 2 = finished.
    let mut state = vec![0u8; edges.len()];
    for start in 0..edges.len() {
        if state[start] != 0 {
            continue;
        }
        let mut stack: Vec<(usize, usize)> = vec![(start, 0)];
        state[start] = 1;
        while let Some(&mut (node, ref mut next)) = stack.last_mut() {
            if *next < edges[node].len() {
                let target = edges[node][*next];
                *next += 1;
                match state[target] {
                    1 => return true,
                    0 => {
                        state[target] = 1;
                        stack.push((target, 0));
                    }
                    _ => {}
                }
            } else {
                state[node] = 2;
                stack.pop();
            }
        }
    }
    false
}

const FUNCTION_HEADER: &str = "source\tfunction\tkind\tring\tframe_ceiling\ttree_shapes\town_sites\ttree_sites\ttree_fns\tactor_ops";

fn functions(roots: &[String]) -> ExitCode {
    println!("{FUNCTION_HEADER}");
    for path in collect(roots) {
        let display = path.to_string_lossy().replace('\\', "/");
        let Ok(source) = fs::read_to_string(&path) else {
            continue;
        };
        // Rejected files have no AIR; they are the census's `reject` rows.
        if let Ok(c) = compile_module(&source) {
            print_function_rows(&display, &c.air);
        }
    }
    ExitCode::SUCCESS
}

fn concat(paths: &[String]) -> ExitCode {
    let mut text = String::new();
    for (index, path) in paths.iter().enumerate() {
        let part = match fs::read_to_string(path) {
            Ok(s) => s,
            Err(e) => {
                eprintln!("read error {path}: {e}");
                return ExitCode::from(2);
            }
        };
        if index == 0 {
            text.push_str(&part);
        } else {
            for line in part.lines() {
                if !line.trim_start().starts_with("module ") {
                    text.push_str(line);
                }
                text.push('\n');
            }
        }
    }
    let label = paths
        .iter()
        .map(|p| {
            Path::new(p)
                .file_name()
                .map_or(p.clone(), |n| n.to_string_lossy().into_owned())
        })
        .collect::<Vec<_>>()
        .join("+");
    match compile_module(&text) {
        Ok(c) => {
            println!("{FUNCTION_HEADER}");
            print_function_rows(&label, &c.air);
            ExitCode::SUCCESS
        }
        Err(e) => {
            eprintln!("FAILED: {} diagnostics", e.diagnostics().len());
            for d in e.diagnostics().iter().take(12) {
                eprintln!("  {:?}: {}", d.code(), d.message());
            }
            ExitCode::from(1)
        }
    }
}

/// Per-function facts the frame analysis composes along direct-call edges.
struct Own {
    shapes: BTreeSet<&'static str>,
    sites: usize,
    actor_ops: usize,
    callees: Vec<usize>,
}

fn own_facts(function: &AirFunction, count: usize) -> Own {
    let mut own = Own {
        shapes: BTreeSet::new(),
        sites: 0,
        actor_ops: 0,
        callees: Vec::new(),
    };
    for block in &function.blocks {
        let multiplicity = function
            .block_static_multiplicity
            .get(block.id.0 as usize)
            .copied()
            .flatten();
        for stmt in &block.stmts {
            match stmt {
                AirStmt::FuelDecrement { .. } => {
                    own.sites += 1;
                    if multiplicity.is_none() {
                        own.shapes.insert("unbounded");
                    }
                }
                AirStmt::Call { func, .. } => {
                    if (func.0 as usize) < count {
                        own.callees.push(func.0 as usize);
                    }
                    if multiplicity.is_none() {
                        own.shapes.insert("unbounded");
                    }
                }
                AirStmt::CallIndirect { .. } => {
                    own.shapes.insert("indirect");
                }
                AirStmt::MessageSend { .. }
                | AirStmt::MessageAsk { .. }
                | AirStmt::SpawnActor { .. } => {
                    own.actor_ops += 1;
                }
                AirStmt::StrBytesEq { .. } => {
                    own.shapes.insert("str_eq");
                }
                _ => {}
            }
        }
    }
    own
}

/// Every function the direct-call tree from `start` reaches (itself included),
/// and whether that subgraph contains a cycle.
fn reachable(start: usize, own: &[Own]) -> (Vec<usize>, bool) {
    let mut state = vec![0u8; own.len()];
    let mut order = Vec::new();
    let mut cyclic = false;
    let mut stack: Vec<(usize, usize)> = vec![(start, 0)];
    state[start] = 1;
    order.push(start);
    while let Some(&mut (node, ref mut next)) = stack.last_mut() {
        if *next < own[node].callees.len() {
            let target = own[node].callees[*next];
            *next += 1;
            match state[target] {
                1 => cyclic = true,
                0 => {
                    state[target] = 1;
                    order.push(target);
                    stack.push((target, 0));
                }
                _ => {}
            }
        } else {
            state[node] = 2;
            stack.pop();
        }
    }
    (order, cyclic)
}

fn kind_name(kind: &AirFunctionKind) -> &'static str {
    match kind {
        AirFunctionKind::ModuleInit => "ModuleInit",
        AirFunctionKind::ModuleFunction => "ModuleFunction",
        AirFunctionKind::ActorInit { .. } => "ActorInit",
        AirFunctionKind::ActorHandler { .. } => "ActorHandler",
        AirFunctionKind::Closure => "Closure",
    }
}

fn print_function_rows(source: &str, program: &AirProgram) {
    let count = program.functions.len();
    let own: Vec<Own> = program
        .functions
        .iter()
        .map(|f| own_facts(f, count))
        .collect();
    for (index, function) in program.functions.iter().enumerate() {
        let (tree, cyclic) = reachable(index, &own);
        let mut shapes = BTreeSet::new();
        let mut tree_sites = 0;
        let mut actor_ops = 0;
        for &node in &tree {
            shapes.extend(own[node].shapes.iter().copied());
            tree_sites += own[node].sites;
            actor_ops += own[node].actor_ops;
        }
        if cyclic {
            shapes.insert("cycle");
        }
        println!(
            "{source}\t{}\t{}\t{:?}\t{}\t{}\t{}\t{tree_sites}\t{}\t{actor_ops}",
            function.name,
            kind_name(&function.kind),
            function.ring,
            shapes.is_empty(),
            join(shapes.iter().copied()),
            own[index].sites,
            tree.len(),
        );
    }
}

fn labels(path: &Path) -> ExitCode {
    let source = match fs::read_to_string(path) {
        Ok(s) => s,
        Err(e) => {
            eprintln!("read error: {e}");
            return ExitCode::from(2);
        }
    };
    let compilation = match compile_module(&source) {
        Ok(c) => c,
        Err(e) => {
            eprintln!("FAILED: {} diagnostics", e.diagnostics().len());
            for d in e.diagnostics() {
                eprintln!("  {:?}: {}", d.code(), d.message());
            }
            return ExitCode::from(1);
        }
    };
    println!("{{");
    println!(
        "  \"file\": \"{}\",",
        path.to_string_lossy().replace('\\', "/")
    );
    println!("  \"functions\": [");
    let functions = &compilation.air.functions;
    for (index, function) in functions.iter().enumerate() {
        print_function(function, index + 1 == functions.len());
    }
    println!("  ]");
    println!("}}");
    ExitCode::SUCCESS
}

fn print_function(function: &AirFunction, last: bool) {
    println!("    {{");
    println!("      \"name\": \"{}\",", function.name);
    println!("      \"export_name\": \"{}\",", function.export_name);
    println!("      \"ring\": \"{:?}\",", function.ring);
    println!(
        "      \"return\": \"{}\",",
        contract(&function.security.return_contract)
    );
    println!("      \"values\": [");
    let params: BTreeSet<u32> = function.params.iter().map(|(var, _)| var.0).collect();
    let contracts: Vec<_> = function.security.value_contracts.iter().collect();
    for (position, (var, label)) in contracts.iter().enumerate() {
        let name = function
            .debug_names
            .get(var)
            .map_or("null".to_string(), |n| format!("\"{n}\""));
        println!(
            "        {{\"var\": {}, \"name\": {name}, \"label\": \"{}\", \"param\": {}}}{}",
            var.0,
            contract(label),
            params.contains(&var.0),
            if position + 1 == contracts.len() {
                ""
            } else {
                ","
            }
        );
    }
    println!("      ]");
    println!("    }}{}", if last { "" } else { "," });
}

fn contract(label: &AirLabelContract) -> String {
    match label {
        AirLabelContract::Inferred => "Inferred".to_string(),
        AirLabelContract::Concrete(l) => format!("{l:?}"),
        AirLabelContract::Flow => "Flow".to_string(),
    }
}
