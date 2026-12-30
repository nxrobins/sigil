//! Exercise callback export resolution, then the public runtime with the exact outer guest.
//! The replay driver supplies the extracted source and its pinned dependencies.
use sigil_runtime::{FsGrant, IoGrants, ToolError, execute_ephemeral};
use std::fs;
use wasmtime::{
    Caller, Config, Engine, Linker, Module, Store, StoreLimits, StoreLimitsBuilder, Val,
};

mod alloc_size;
use alloc_size::AllocBytes;
mod trace {
    pub fn shim_exit(_: &str, _: i64, _: u32) {
        panic!("unexpected shim diagnostic");
    }
}
include!("bodies.rs");

fn callback() {
    let engine = Engine::new(Config::new().consume_fuel(true)).unwrap();
    let mut linker = Linker::new(&engine);
    linker
        .func_wrap(
            "test",
            "export",
            |caller: Caller<'_, EphemeralData>, p: i32, n: i32| {
                Guest::run(caller, |guest| {
                    guest.caller.data_mut().fuel_remaining -= 1;
                    if p < 0 || n < 0 {
                        return Err(400);
                    }
                    if p != 1024 {
                        return Err(403);
                    }
                    Ok(pack_ptr_len(p as u32, n as u32))
                })
            },
        )
        .unwrap();
    for m in [
        "",
        r#"(func (export "memory"))"#,
        r#"(memory (export "memory") 1)"#,
    ] {
        for g in [
            "",
            r#"(func (export "BUMP_PTR"))"#,
            r#"(global (export "BUMP_PTR") (mut i32) (i32.const 1024))"#,
        ] {
            let text = format!(
                r#"(module
              (import "test" "export" (func $f (param i32 i32) (result i64)))
              {m} {g}
              (func (export "call") (param i32 i32) (result i64)
                local.get 0 local.get 1 call $f))"#
            );
            let module = Module::from_binary(&engine, &wat::parse_str(text).unwrap()).unwrap();
            let mut store = Store::new(&engine, store_data(1000, &IoGrants::default(), 1 << 24));
            store.limiter(|s| &mut s.limits);
            store.set_fuel(100000).unwrap();
            let instance = linker.instantiate(&mut store, &module).unwrap();
            let f = instance
                .get_typed_func::<(i32, i32), i64>(&mut store, "call")
                .unwrap();
            for p in [i32::MIN, -1, 0, 1024, i32::MAX] {
                for n in [i32::MIN, -1, 0, 1, 3] {
                    let before = store.data().fuel_remaining;
                    let value = f.call(&mut store, (p, n)).unwrap();
                    let calls = before - store.data().fuel_remaining;
                    println!("[1,{value},{calls}]");
                }
            }
        }
    }
}

fn grant(count: usize) -> IoGrants {
    IoGrants {
        fs: vec![
            FsGrant {
                root: fs::canonicalize("a").unwrap()
            };
            count
        ],
        ..Default::default()
    }
}

fn main() {
    callback();
    fs::create_dir("a").unwrap();
    let images = include_bytes!("images.bin");
    assert_eq!(images.len(), 1546);
    let guest = &images[297..773];
    for count in [1, 256, 257] {
        let g = grant(count);
        for xs in [
            &[][..],
            &[10],
            &[13],
            &[44, 10],
            &[65, 0, 255, 13, 66],
            b"a,b\nx\n",
        ] {
            fs::write("a/b", xs).unwrap();
            let len = xs.len() as u64;
            for b in [0, 1, len, len + 1, 10] {
                let result = execute_ephemeral(guest, b"a/b", b, &g);
                match result {
                    Ok(v) => {
                        print!("[2,0,{}", v.fuel_consumed);
                        for x in v.output {
                            print!(",{x}");
                        }
                        println!("]");
                    }
                    Err(ToolError::FuelExhausted { consumed }) => println!("[2,801,{consumed}]"),
                    Err(ToolError::Trapped { message }) => {
                        assert_eq!(count, 257);
                        assert_eq!(message, g.validate().unwrap_err().to_string());
                        println!("[2,3,0]");
                    }
                    _ => panic!("missing entry"),
                }
            }
        }
    }
    // Invalid UTF-8 never requires path lookup. A 400 or 413 here proves
    // the public runtime reached the shim, before any provider payload.
    for n in [
        1, 64511, 64512, 64513, 65535, 65536, 65537, 16776192, 16776193, 16777216, 16777217,
    ] {
        let Err(ToolError::Trapped { message }) =
            execute_ephemeral(guest, &vec![255; n], 10, &grant(1))
        else {
            panic!("boundary")
        };
        let code = match message.as_str() {
            "tool returned error (400)" if n <= 65536 => 13,
            "tool returned error (413)" if n > 65536 => 13,
            "guest allocation exceeds forge memory limit" => 10,
            "tool input length exceeds forge memory limit" => 8,
            _ => panic!("unexpected trap {message}"),
        };
        println!("[3,{code}]");
    }
}
