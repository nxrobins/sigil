//! Exercise the exact tool linker and memory helpers in private Wasmtime
//! stores. The second pass uses the public tool endpoint, including startup.
use sigil_runtime::{IoGrants, ToolError, execute_ephemeral_with_memory_budget};
use wasmtime::{
    Caller, Engine, Error as WasmtimeError, Linker, Module, Result as WasmtimeResult, Store,
    StoreLimits, StoreLimitsBuilder, Val,
};
mod alloc_size;
use alloc_size::AllocBytes;

struct EphemeralData {
    guest_handles: Option<(wasmtime::Memory, wasmtime::Global)>,
    fuel_remaining: u64,
    fuel_exhausted: bool,
    memory_budget: usize,
    limits: StoreLimits,
}
include!("internal.rs");

fn engine() -> Engine {
    let mut c = wasmtime::Config::new();
    c.consume_fuel(true);
    Engine::new(&c).unwrap()
}
fn store(e: &Engine, fuel: u64, limit: usize) -> Store<EphemeralData> {
    let mut s = Store::new(
        e,
        EphemeralData {
            guest_handles: None,
            fuel_remaining: fuel,
            fuel_exhausted: false,
            memory_budget: limit,
            limits: StoreLimitsBuilder::new()
                .memory_size(limit)
                .memories(1)
                .instances(1)
                .trap_on_grow_failure(true)
                .build(),
        },
    );
    s.limiter(|x| &mut x.limits);
    s.set_fuel(100000).unwrap();
    s
}

const SIGS: [(&str, &str, &str); 9] = [
    ("fuel_decrement", "i32", ""),
    ("fuel_exhausted", "", ""),
    ("alloc", "i32", "i32"),
    ("send", "i32 i32 i32 i32", ""),
    ("ask", "i32 i32 i32 i32 i64", "i64"),
    ("spawn", "i32 i32 i32 i32 i32", "i32"),
    ("cap_restrict", "i32 i32", "i32"),
    ("cap_split", "i32 i64", "i32"),
    ("cap_mint", "", "i32"),
];
fn decl(i: usize) -> String {
    let (name, params, result) = SIGS[i];
    format!(r#"(import "sigil" "{name}" (func $f{i} (param {params}) (result {result})))"#)
}
fn body(i: usize, arg: &str) -> String {
    let (_, params, result) = SIGS[i];
    let mut code = if i == 0 || i == 2 {
        arg.to_string()
    } else {
        params
            .split_whitespace()
            .map(|t| format!("{t}.const 42 "))
            .collect()
    };
    code += &format!(" call $f{i} ");
    if !result.is_empty() {
        code += "drop ";
    }
    code
}
// Reuse the same cached exports across allocations and a guest bump change.
// This is a native check in addition to the historical single-call projection.
fn repeated_allocations() {
    let e = engine();
    let mut linker = Linker::new(&e);
    link_sigil_imports(&mut linker).unwrap();
    let source = format!(
        r#"(module {} (memory (export "memory") 1 3)
        (global (export "BUMP_PTR") (mut i32) (i32.const 65535))
        (func (export "reserve") (param i32) (result i32) local.get 0 call $f2))"#,
        decl(2)
    );
    let m = Module::new(&e, source).unwrap();
    let mut s = store(&e, 42, 131072);
    let instance = linker.instantiate(&mut s, &m).unwrap();
    let reserve = instance
        .get_typed_func::<i32, i32>(&mut s, "reserve")
        .unwrap();
    let memory = instance.get_memory(&mut s, "memory").unwrap();
    let bump = instance.get_global(&mut s, "BUMP_PTR").unwrap();
    assert!(s.data().guest_handles.is_none());
    assert_eq!(reserve.call(&mut s, 2).unwrap(), 65535);
    assert!(s.data().guest_handles.is_some());
    assert_eq!(memory.data_size(&s), 131072);
    assert_eq!(reserve.call(&mut s, 7).unwrap(), 65537);
    bump.set(&mut s, Val::I32(131071)).unwrap();
    assert!(reserve.call(&mut s, 2).is_err());
    assert_eq!(bump.get(&mut s).unwrap_i32(), 131071);
    assert_eq!(reserve.call(&mut s, 1).unwrap(), 131071);
    assert_eq!(bump.get(&mut s).unwrap_i32(), 131072);
}

fn direct() {
    let e = engine();
    let mut linker = Linker::new(&e);
    link_sigil_imports(&mut linker).unwrap();
    let imports = (0..9).map(decl).collect::<String>();
    let mut calls = String::new();
    for i in 0..9 {
        let instr = if i == 2 {
            "local.get 0 call $f2".into()
        } else {
            body(i, "local.get 0") + "i32.const 0"
        };
        calls += &format!(r#"(func (export "c{i}") (param i32) (result i32) {instr})"#);
    }
    for (j, (memory, bump, mutable, max)) in [
        (false, true, true, 4),
        (true, false, true, 4),
        (true, true, false, 4),
        (true, true, true, 1),
        (true, true, true, 4),
    ]
    .into_iter()
    .enumerate()
    {
        for ptr in [0, 1024, 65535, 65536, 65537, u32::MAX] {
            let mem = if memory { r#"(export "memory")"# } else { "" };
            let g = if bump { r#"(export "BUMP_PTR")"# } else { "" };
            let ty = if mutable { "(mut i32)" } else { "i32" };
            let source = format!(
                r#"(module {imports} (memory (export "view") {mem} 1 {max})
      (global (export "old") {g} {ty} (i32.const {ptr})) {calls})"#
            );
            let m = Module::new(&e, source).unwrap();
            for i in 0..9 {
                if i != 2 && (ptr != 1024 || j != 4) {
                    continue;
                }
                for &n in &[
                    -2147483648i32,
                    -1,
                    0,
                    1,
                    2,
                    65535,
                    65536,
                    131072,
                    2147483647,
                ] {
                    if i != 2 && i != 0 && n != 0 {
                        continue;
                    }
                    for fuel in [0, 1, 42, 2147483647, u64::MAX] {
                        if i == 2 && fuel != 42 {
                            continue;
                        }
                        for limit in [65536, 65537, 131071, 131072, 262144] {
                            if i != 2 && limit != 65536 {
                                continue;
                            }
                            let mut s = store(&e, fuel, limit);
                            let inst = linker.instantiate(&mut s, &m).unwrap();
                            let v = inst.get_memory(&mut s, "view").unwrap();
                            let old = inst.get_global(&mut s, "old").unwrap();
                            v.data_mut(&mut s).fill(93);
                            let fun = inst
                                .get_typed_func::<i32, i32>(&mut s, &format!("c{i}"))
                                .unwrap();
                            let out = match fun.call(&mut s, n) {
                                Ok(x) => i64::from(x),
                                Err(err) => {
                                    let msg = format!("{err:#}");
                                    if i == 0 && n < 0 {
                                        assert!(
                                            msg.contains("fuel decrement must be non-negative")
                                        );
                                    }
                                    if i == 2 && n < 0 {
                                        assert!(msg.contains(&format!(
                                            "alloc size must be non-negative, found `{n}`"
                                        )));
                                    }
                                    if i >= 3 {
                                        assert!(msg.contains(&format!(
                                            "`{}` is not available in the forge",
                                            SIGS[i].0
                                        )));
                                    }
                                    -1
                                }
                            };
                            let end = old.get(&mut s).unwrap_i32() as u32;
                            let bytes = v.data(&s);
                            assert!(bytes[..65536].iter().all(|&x| x == 93));
                            assert!(bytes[65536..].iter().all(|&x| x == 0));
                            let size = bytes.len();
                            let left = s.data().fuel_remaining;
                            let flag = u8::from(s.data().fuel_exhausted);
                            println!(
                                "[{j},{ptr},{i},{n},{fuel},{limit},{out},{end},{size},{left},{flag}]"
                            );
                        }
                    }
                }
            }
        }
    }
}
fn endpoint() {
    for i in 0..9 {
        for (j, amount) in [-1, 0, 1, 2, 65536].into_iter().enumerate() {
            if (i != 0 && i != 2) && j != 1 {
                continue;
            }
            for at_start in [false, true] {
                let extra = if i == 0 { String::new() } else { decl(i) };
                let func = body(i, &format!("i32.const {amount}"));
                let (init, exec) = if at_start {
                    (format!("(func $boot {func})(start $boot)"), String::new())
                } else {
                    (String::new(), func)
                };
                let wasm = format!(
                    r#"(module {} {extra}
       (memory (export "memory") 1 3)
       (global (export "BUMP_PTR") (mut i32) (i32.const 1024))
       {init}
       (func (export "tool__tool_main") (param i32 i32) (result i64)
         i32.const 1 call $f0 {exec} i32.const 1 call $f0 i64.const 0))"#,
                    decl(0)
                );
                for limit in [65536, 65537, 131072] {
                    for fuel in [0, 1, 2, 3, 4, 65539] {
                        let result = execute_ephemeral_with_memory_budget(
                            wasm.as_bytes(),
                            &[],
                            fuel,
                            limit,
                            &IoGrants::default(),
                        );
                        let (tag, k) = match result {
                            Ok(t) => {
                                assert!(t.output.is_empty());
                                (0, t.fuel_consumed)
                            }
                            Err(ToolError::FuelExhausted { consumed }) => (1, consumed),
                            Err(ToolError::Trapped { .. }) => (2, 0),
                            x => panic!("{x:?}"),
                        };
                        let boot = u8::from(at_start);
                        println!("[{i},{amount},{boot},{limit},{fuel},{tag},{k}]");
                    }
                }
            }
        }
    }
}
fn main() {
    assert_eq!(AllocBytes::from_host_len(0).get(), 0);
    repeated_allocations();
    direct();
    println!("---");
    endpoint();
}
