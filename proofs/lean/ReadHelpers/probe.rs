//! Exercise the checked helper bodies against in-memory Wasmtime instances.
//! The replay driver supplies the extracted source and its pinned dependencies.
use sigil_runtime::IoGrants;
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

fn fixture(engine: &Engine, top: usize, mutable: bool, ptr: u32) -> Module {
    let ty = if mutable { "(mut i32)" } else { "i32" };
    let text = format!(
        r#"(module
        (import "test" "helper" (func $helper (param i32 i32 i32) (result i64)))
        (memory (export "memory") 1 {top})
        (global (export "BUMP_PTR") {ty} (i32.const {ptr}))
        (func (export "call") (param i32 i32 i32) (result i64)
          local.get 0 local.get 1 local.get 2 call $helper))"#
    );
    Module::from_binary(engine, &wat::parse_str(text).unwrap()).unwrap()
}

fn fresh(engine: &Engine, cap: usize) -> Store<EphemeralData> {
    let mut state = Store::new(engine, store_data(1000, &IoGrants::default(), cap));
    state.limiter(|d| &mut d.limits);
    state.set_fuel(100_000_000).unwrap();
    state
}

fn byte(i: usize) -> u8 {
    (i % 251 + 1) as u8
}

fn main() {
    let engine = Engine::new(Config::new().consume_fuel(true)).unwrap();
    let mut linker = Linker::new(&engine);
    linker
        .func_wrap(
            "test",
            "helper",
            |caller: Caller<'_, EphemeralData>, kind: i32, p: i32, n: i32| {
                Guest::run(caller, |guest| {
                    if kind == 1 {
                        let block = (0..usize::try_from(n).unwrap())
                            .map(byte)
                            .collect::<Vec<_>>();
                        return guest.output(&block, None);
                    }
                    let s = guest.string((p, n), MAX_FFI_STRING_BYTES)?;
                    let offset = usize::try_from(p).unwrap();
                    let end = offset + usize::try_from(n).unwrap();
                    assert_eq!(s.as_bytes(), &guest.memory.data(&guest.caller)[offset..end]);
                    Ok(s.len() as i64)
                })
            },
        )
        .unwrap();

    let mut source = fresh(&engine, 131072);
    let guest = linker
        .instantiate(&mut source, &fixture(&engine, 2, true, 0))
        .unwrap();
    let memory = guest.get_memory(&mut source, "memory").unwrap();
    memory.grow(&mut source, 1).unwrap();
    let input = guest
        .get_typed_func::<(i32, i32, i32), i64>(&mut source, "call")
        .unwrap();
    for w in 0..=u16::MAX {
        memory.write(&mut source, 0, &w.to_le_bytes()).unwrap();
        println!("[0,{}]", input.call(&mut source, (0, 0, 2)).unwrap());
    }
    memory
        .write(&mut source, 0, &0x80989ff0_u32.to_le_bytes())
        .unwrap();
    for p in [i32::MIN, -1, 0, 1, 131071, 131072, i32::MAX] {
        for n in [i32::MIN, -1, 0, 1, 2, 4, 65536, 65537, i32::MAX] {
            println!("[0,{}]", input.call(&mut source, (0, p, n)).unwrap());
        }
    }
    assert_eq!(memory.size(&source), 2);
    assert_eq!(
        guest
            .get_global(&mut source, "BUMP_PTR")
            .unwrap()
            .get(&mut source)
            .unwrap_i32(),
        0
    );
    for top in [1, 3] {
        for cap in [65536, 131071, 131072, 196608] {
            for mutable in [false, true] {
                for p in [0, 1027, 65535, 65536, u32::MAX] {
                    let module = fixture(&engine, top, mutable, p);
                    for n in [0, 1, 2, 64509, 64510, 65536, 65537, 131072] {
                        let mut state = fresh(&engine, cap);
                        let inst = linker.instantiate(&mut state, &module).unwrap();
                        let mem = inst.get_memory(&mut state, "memory").unwrap();
                        let bump = inst.get_global(&mut state, "BUMP_PTR").unwrap();
                        let call = inst
                            .get_typed_func::<(i32, i32, i32), i64>(&mut state, "call")
                            .unwrap();
                        mem.data_mut(&mut state).fill(0xa5);
                        let reply = call.call(&mut state, (1, 0, n)).unwrap();
                        let after = bump.get(&mut state).unwrap_i32() as u32;
                        let start = p as usize;
                        for (i, &v) in mem.data(&state).iter().enumerate() {
                            let expected = if reply >= 0 && (start..start + n as usize).contains(&i)
                            {
                                byte(i - start)
                            } else if i < WASM_PAGE_SIZE {
                                0xa5
                            } else {
                                0
                            };
                            assert_eq!(v, expected);
                        }
                        println!("[1,{reply},{},{after}]", mem.size(&state));
                    }
                }
            }
        }
    }
}
