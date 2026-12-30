//! Only synthetic inputs. No sockets, ambient data, real credentials or Wasm engine.
use sigil_runtime::grants::{HttpMethod, IoGrants, NetGrant, SecretGrant};
use std::cell::RefCell;

struct EphemeralData {
    grants: IoGrants,
    bytes: Vec<u8>,
    exports: bool,
}
struct Caller<'a, T>(&'a T);
impl<'a, T> Caller<'a, T> {
    fn data(&self) -> &T {
        self.0
    }
}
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
    pub fn shim_exit(_: &str, _: i64, _: u32) {
        panic!("unexpected trace");
    }
}
fn get_guest_memory_and_bump(
    caller: &mut Caller<'_, EphemeralData>,
) -> Result<(wasmtime::Memory, wasmtime::Global), ()> {
    caller
        .0
        .exports
        .then_some((wasmtime::Memory, wasmtime::Global))
        .ok_or(())
}

#[derive(Default)]
struct Record {
    mode: u8,
    next: u32,
    copied: bool,
    fields: Vec<i64>,
}
thread_local! {static RECORD:RefCell<Record>=RefCell::default();}
fn write_to_guest(
    _: &wasmtime::Memory,
    _: &wasmtime::Global,
    _: &mut Caller<'_, EphemeralData>,
    data: &[u8],
) -> Result<u32, ()> {
    RECORD.with_borrow_mut(|s| {
        assert!(!s.copied && !s.fields.is_empty() && s.mode != 1);
        assert_eq!(data, [255, 0, 1]);
        s.copied = true;
        let start = s.next;
        s.next += data.len() as u32;
        if s.mode == 2 { Err(()) } else { Ok(start) }
    })
}
fn http_fetch_body_bounded(
    method: HttpMethod,
    url: String,
    body: Option<Vec<u8>>,
    grants: &IoGrants,
    fields: Vec<(String, String)>,
) -> Result<Vec<u8>, u32> {
    assert_eq!(url, "http://api.invalid:808/");
    assert!(grants.net_allowed("api.invalid", method));
    match method {
        HttpMethod::Get => assert_eq!(body, None),
        HttpMethod::Post => assert_eq!(body, Some(vec![255, 0])),
    }
    RECORD.with_borrow_mut(|s| {
        assert!(s.fields.is_empty());
        s.fields.push(i64::from(method == HttpMethod::Post));
        s.fields.push(fields.len() as i64);
        for (k, v) in fields {
            for text in [k, v] {
                s.fields.push(text.len() as i64);
                s.fields.extend(text.bytes().map(i64::from));
            }
        }
        if s.mode == 1 {
            Err(502)
        } else {
            Ok(vec![255, 0, 1])
        }
    })
}
include!("shim.rs");

fn one(k: u8, f: u8, mode: u8) {
    let url: &[u8] = match f {
        6 => &[255],
        7 => b"file:///fixture",
        8 => b"http://[",
        _ => b"http://api.invalid:808",
    };
    let header = match f {
        20 => vec![255],
        21 => b"bad".to_vec(),
        22 => b"x:{{secret:tag".to_vec(),
        23 => b"x:{{secret:none}}".to_vec(),
        26 => b"\r\n  \n".to_vec(),
        27 => b"a:1\nb:2\nbad\nc:3".to_vec(),
        28 => " \u{3000}key :  \u{a0}a:b\r\nkey:two\n :\n"
            .as_bytes()
            .to_vec(),
        29 => b"x:{{secret:tag}}{{secret:tag}}".to_vec(),
        32 => vec![32; 8192],
        33 => vec![],
        34 => b"{{secret:tag}}:v".to_vec(),
        _ => b"x:{{secret:tag}}".to_vec(),
    };
    let value = match f {
        25 => vec![255],
        30 => b"{{secret:no}}".to_vec(),
        31 => b"data\nmore:z".to_vec(),
        35 => b"ok\nbad".to_vec(),
        _ => b"test".to_vec(),
    };
    let mut grants = IoGrants::default();
    if f != 9 {
        let methods = match f {
            10 => vec![HttpMethod::Get],
            11 => vec![HttpMethod::Post],
            _ => vec![HttpMethod::Get, HttpMethod::Post],
        };
        grants.net.push(NetGrant {
            host_pattern: "api.invalid".into(),
            methods,
        });
    }
    if f != 24 {
        for value in [value, b"other".to_vec()] {
            grants.secret.push(SecretGrant {
                name: "tag".into(),
                value,
            });
        }
    }
    let bytes = [url, &[255, 0], &header].concat();
    let n = url.len() as i32;
    let mut x = [0, n, n, 2, n + 2, header.len() as i32];
    match f {
        2 => x[0] = -1,
        3 => x[1] = -1,
        4 => x[1] = 65537,
        5 => x[0] = i32::MAX,
        9 => {
            x[3] = -1;
            x[5] = -1;
        }
        12 => x[2] = -1,
        13 => x[3] = -1,
        14 => {
            x[3] = 5242881;
            x[5] = -1;
        }
        15 => x[2] = i32::MAX,
        16 => x[4] = -1,
        17 => x[5] = -1,
        18 => {
            x[4] = -1;
            x[5] = 8193;
        }
        19 => x[4] = i32::MAX,
        _ => (),
    }
    let next = bytes.len() as u32;
    let data = EphemeralData {
        bytes,
        grants,
        exports: f != 1,
    };
    RECORD.with_borrow_mut(|s| {
        *s = Record {
            next,
            mode,
            ..Default::default()
        }
    });
    let code = callback(Caller(&data), k, x);
    RECORD.with_borrow(|s| {
        let mut row = vec![
            k as i64,
            f as i64,
            mode as i64,
            code,
            s.next as i64,
            i64::from(s.copied),
        ];
        row.extend_from_slice(&s.fields);
        println!("{row:?}");
    });
}
fn main() {
    for k in 0..4 {
        for f in 0..36 {
            for m in 0..3 {
                one(k, f, m);
            }
        }
    }
}
