//! Execute the installed callback body with the real grant predicate and
//! controlled memory, backend and instrumentation observations.
use sigil_runtime::{IoGrants, Z3Grant};
use std::cell::RefCell;

struct EphemeralData {
    grants: IoGrants,
    bytes: Vec<u8>,
    exports: bool,
}
struct Caller<'a, T>(&'a T);
impl<T> Caller<'_, T> {
    fn data(&self) -> &T {
        update(|x| x.event(1));
        self.0
    }
}

#[derive(Default)]
struct Record {
    mode: usize,
    events: Vec<u8>,
    query: Vec<u8>,
}
impl Record {
    fn event(&mut self, n: u8) {
        self.events.push(n)
    }
}
thread_local! { static LOG: RefCell<Record> = RefCell::default(); }
fn update<T>(f: impl FnOnce(&mut Record) -> T) -> T {
    LOG.with_borrow_mut(f)
}

mod wasmtime {
    pub struct Memory;
    pub struct Global;
    pub trait AsContext {
        fn memory(&self) -> &[u8];
    }
    impl AsContext for super::Caller<'_, super::EphemeralData> {
        fn memory(&self) -> &[u8] {
            super::update(|x| x.event(4));
            &self.0.bytes
        }
    }
    impl Memory {
        pub fn data<'a>(&self, ctx: &'a impl AsContext) -> &'a [u8] {
            ctx.memory()
        }
    }
}

fn get_guest_memory_and_bump(
    caller: &mut Caller<'_, EphemeralData>,
) -> Result<(wasmtime::Memory, wasmtime::Global), ()> {
    update(|x| x.event(3));
    caller
        .0
        .exports
        .then_some((wasmtime::Memory, wasmtime::Global))
        .ok_or(())
}

mod trace {
    pub fn shim_exit(name: &str, code: i64, n: u32) {
        assert_eq!((name, code, n), ("z3_check", -403, 0));
        super::update(|x| x.event(2));
    }
}

mod z3 {
    use super::update;
    pub enum SatResult {
        Unknown,
        Unsat,
        Sat,
    }
    macro_rules! resource {
        ($ty:ident,$create:literal,$drop:literal) => {
            pub struct $ty;
            impl $ty {
                pub fn new_internal() -> Self {
                    update(|x| x.event($create));
                    Self
                }
            }
            impl Drop for $ty {
                fn drop(&mut self) {
                    update(|x| x.event($drop));
                }
            }
        };
    }
    resource!(Config, 5, 18);
    resource!(Context, 6, 17);
    resource!(Solver, 7, 16);
    resource!(Params, 8, 15);
    impl Config {
        pub fn new() -> Self {
            Self::new_internal()
        }
    }
    impl Context {
        pub fn new(_: &Config) -> Self {
            Self::new_internal()
        }
    }
    impl Params {
        pub fn new(_: &Context) -> Self {
            Self::new_internal()
        }
        pub fn set_u32(&mut self, k: &str, v: u32) {
            assert_eq!((k, v), ("rlimit", 1_000_000));
            update(|x| x.event(9));
        }
    }
    impl Solver {
        pub fn new(_: &Context) -> Self {
            Self::new_internal()
        }
        pub fn set_params(&self, _: &Params) {
            update(|x| x.event(10));
        }
        pub fn from_string(&self, s: &str) {
            update(|x| {
                x.event(11);
                x.query = s.as_bytes().to_vec();
            });
        }
        pub fn get_assertions(&self) -> Vec<()> {
            update(|x| {
                x.event(12);
                if x.mode == 0 { vec![] } else { vec![()] }
            })
        }
        pub fn check(&self) -> SatResult {
            update(|x| {
                x.event(13);
                match x.mode {
                    1 => SatResult::Unknown,
                    2 => SatResult::Unsat,
                    3 => SatResult::Sat,
                    _ => panic!("empty check"),
                }
            })
        }
    }
}

mod extracted {
    use super::*;
    include!("solver.rs");
}

fn main() {
    for j in 0..16 {
        let data: &[u8] = match j {
            5 => &[255],
            6 => b"a\0b",
            7 => b"",
            8 => b"(declare-const v0 Bool)\n(assert (or false v0 ))",
            9 => b"(declare-const v0 Bool)\n(assert (or false v0 ))(assert (or false (not v0)))",
            10 => b"\n(assert (or false))",
            11 => {
                b"(declare-const v0 Bool)(declare-const v1 Bool)\n(assert (or false v0  (not v1)))"
            }
            12 => "Ω".as_bytes(),
            15 => b"\n",
            _ => b"x",
        };
        let (p, n) = match j {
            0 => (-1, 0),
            1 => (-1, -1),
            2 => (-1, 1048577),
            3 => (-1, 1),
            4 => (3, 1),
            13 => (i32::MAX, 0),
            14 => (1, 1048576),
            _ => (1, data.len() as i32),
        };
        let mut bytes = vec![93];
        bytes.extend(data);
        bytes.push(15);
        for g in [0, 1, 256] {
            let c = EphemeralData {
                bytes: bytes.clone(),
                exports: j >= 3,
                grants: IoGrants {
                    z3: vec![Z3Grant::Solve; g],
                    ..Default::default()
                },
            };
            assert!(c.grants.validate().is_ok());
            for mode in 0..4 {
                update(|x| {
                    *x = Record {
                        mode,
                        ..Record::default()
                    }
                });
                let code = extracted::callback(Caller(&c), p, n);
                update(|x| {
                    let mut row = vec![j, g as i64, mode as i64, code, x.events.len() as i64];
                    row.extend(x.events.iter().copied().map(i64::from));
                    row.extend(x.query.iter().copied().map(i64::from));
                    println!("{row:?}");
                });
            }
        }
    }
}
