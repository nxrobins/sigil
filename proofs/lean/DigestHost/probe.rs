//! Compare both installed callback bodies. Memory, export lookup, writer
//! success and the trace sink are controlled observations.
use std::cell::RefCell;

struct EphemeralData {
    bytes: Vec<u8>,
    exports: bool,
}
struct Caller<'a, T>(&'a T);
mod wasmtime {
    pub struct Memory;
    pub struct Global;
    pub trait AsContext {
        fn memory(&self) -> &[u8];
    }
    impl AsContext for super::Caller<'_, super::EphemeralData> {
        fn memory(&self) -> &[u8] {
            &self.0.bytes
        }
    }
    impl Memory {
        pub fn data<'a>(&self, ctx: &'a impl AsContext) -> &'a [u8] {
            ctx.memory()
        }
    }
}

mod trace {
    pub enum GrantDecision {
        NotRequired,
    }
    pub fn shim_entry(name: &str, _: GrantDecision) {
        super::update(|x| {
            assert_eq!(name, x.name);
            assert_eq!(x.lookups, 0);
            x.entries += 1;
        });
    }
    pub fn shim_exit(name: &str, v: i64, n: u32) {
        super::update(|x| {
            assert_eq!(name, x.name);
            assert_eq!(x.writes, 1);
            x.exits += 1;
            x.exit = v;
            x.size = n;
        });
    }
}
fn get_guest_memory_and_bump(
    caller: &mut Caller<'_, EphemeralData>,
) -> Result<(wasmtime::Memory, wasmtime::Global), ()> {
    update(|x| {
        assert_eq!(x.entries, 1);
        x.lookups += 1;
    });
    caller
        .0
        .exports
        .then_some((wasmtime::Memory, wasmtime::Global))
        .ok_or(())
}

#[derive(Default)]
struct Record {
    name: &'static str,
    mode: usize,
    entries: usize,
    lookups: usize,
    writes: usize,
    exits: usize,
    exit: i64,
    size: u32,
    data: Vec<u8>,
}
thread_local! { static LOG: RefCell<Record> = RefCell::default(); }
fn update<T>(f: impl FnOnce(&mut Record) -> T) -> T {
    LOG.with_borrow_mut(f)
}

fn write_to_guest(
    _: &wasmtime::Memory,
    _: &wasmtime::Global,
    c: &mut Caller<'_, EphemeralData>,
    bs: &[u8],
) -> Result<u32, ()> {
    update(|x| {
        assert_eq!(x.lookups, 1);
        x.writes += 1;
        x.data = bs.to_vec();
        (x.mode == 0).then_some(c.0.bytes.len() as u32).ok_or(())
    })
}

mod extracted {
    use super::*;
    include!("digest.rs");
}

fn main() {
    for (k, name) in ["crypto_sha256", "crypto_sha512"].into_iter().enumerate() {
        for (case, n) in [
            0, 1, 2, 3, 7, 31, 32, 54, 55, 56, 57, 63, 64, 65, 110, 111, 112, 113, 127, 128, 129,
            257, 0, 0, 0, 0, 0, 0,
        ]
        .into_iter()
        .enumerate()
        {
            let mut bytes = vec![90];
            if n == 3 {
                bytes.extend(b"abc")
            } else {
                bytes.extend((0..n).map(|i| ((i * 37 + 11) % 256) as u8))
            }
            bytes.push(15);
            let c = EphemeralData {
                bytes,
                exports: case != 22,
            };
            let (p, len) = match case {
                23 => (-1, 5242881),
                24 => (1, -1),
                25 => (1, 5242881),
                26 => (2, 1),
                27 => (i32::MAX, 0),
                _ => (1, n),
            };
            for mode in 0..4 {
                update(|x| {
                    *x = Record {
                        name,
                        mode,
                        ..Record::default()
                    }
                });
                let code = extracted::callback(Caller(&c), k as u8, p, len);
                update(|x| {
                    assert_eq!(x.lookups, 1);
                    let mut row = vec![
                        k as i64,
                        case as i64,
                        mode as i64,
                        code,
                        x.entries as i64,
                        x.writes as i64,
                        x.exits as i64,
                        x.exit,
                        x.size as i64,
                    ];
                    row.extend(x.data.iter().copied().map(i64::from));
                    println!("{row:?}");
                });
            }
        }
    }
}
