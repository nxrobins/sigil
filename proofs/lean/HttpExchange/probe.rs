//! Execute the extracted functions against a recorder. No sockets or live credentials.
use sigil_runtime::grants::{HttpMethod, IoGrants, NetGrant};
use std::cell::RefCell;
use std::sync::mpsc;
mod ureq {
    pub use ::http;
    pub type Body = ();
}

enum HttpProgress {
    Hop,
}
include!("fetch.rs");

const A: &str = "http://api.invalid:808/";
const B: &str = "https://next.invalid/";
const C: &str = "http://api.invalid:808/relative?q=1";
const D: &str = "https://next.invalid:8443/";

#[derive(Default)]
struct Test {
    status: u16,
    limit: usize,
    flag: u32,
    calls: Vec<i32>,
}
thread_local! {static RECORD:RefCell<Test>=RefCell::default();}

struct Recorder;
fn http_agent() -> Recorder {
    Recorder
}
impl Recorder {
    fn get(&self, url: &str) -> Builder {
        Builder::new(HttpMethod::Get, url)
    }
    fn post(&self, url: &str) -> Builder {
        Builder::new(HttpMethod::Post, url)
    }
}
struct Builder {
    method: HttpMethod,
    url: String,
    fields: Vec<(String, String)>,
}
impl Builder {
    fn new(method: HttpMethod, url: &str) -> Self {
        Self {
            method,
            url: url.into(),
            fields: vec![],
        }
    }
    fn header(mut self, k: &String, v: &String) -> Self {
        self.fields.push((k.clone(), v.clone()));
        self
    }
    fn call(self) -> Result<http::Response<()>, ()> {
        assert_eq!(self.method, HttpMethod::Get);
        self.perform(None)
    }
    fn send(self, body: &[u8]) -> Result<http::Response<()>, ()> {
        assert_eq!(self.method, HttpMethod::Post);
        self.perform(Some(body))
    }
    fn perform(self, body: Option<&[u8]>) -> Result<http::Response<()>, ()> {
        RECORD.with_borrow_mut(|test| {
            let i = test.calls.len();
            let to = match &*self.url {
                A => 1,
                B => 2,
                C => 3,
                D => 4,
                _ => panic!("unknown URL"),
            };
            let payload = match body {
                None => 0,
                Some([255, 0]) => 1,
                _ => panic!("body changed"),
            };
            let fields = if self.fields.is_empty() {
                0
            } else {
                assert_eq!(
                    self.fields,
                    [("x".into(), "dummy".into()), ("y".into(), "fixture".into())]
                );
                1
            };
            test.calls.push(100 * to + 10 * payload + fields);
            if i >= test.limit && test.flag == 10 {
                return Err(());
            }
            let status = if i < test.limit {
                test.status
            } else if test.flag == 14 {
                418
            } else {
                200
            };
            let mut r = http::Response::builder().status(status);
            if i < test.limit && test.flag != 4 {
                let location: &[u8] = match test.flag {
                    5 => b"http://[",
                    6 => b"file:///fixture",
                    7 => b"/relative?q=1",
                    12 => &[255],
                    13 => b"HTTPS://NEXT.INVALID:443",
                    15 => A.as_bytes(),
                    16 => D.as_bytes(),
                    17 if i % 2 == 1 => A.as_bytes(),
                    _ => B.as_bytes(),
                };
                r = r.header(http::header::LOCATION, location);
            }
            Ok(r.body(()).unwrap())
        })
    }
}

fn exercise(kind: i32, status: u16, limit: usize, flag: u32) {
    use HttpMethod::{Get, Post};
    let method = if kind == 0 || kind == 3 { Get } else { Post };
    let grant = |name: &str, methods| NetGrant {
        host_pattern: name.into(),
        methods,
    };
    let mut g = IoGrants::default();
    if flag != 11 {
        g.net.push(grant("api.invalid", vec![Get, Post]));
    }
    match flag {
        1 => g.net.push(grant("next.invalid", vec![Get])),
        2 => g.net.push(grant("next.invalid", vec![Post])),
        3 => (),
        8 => g.net.push(grant("*.next.invalid", vec![Get, Post])),
        9 => {
            g.net.push(grant("next.invalid", vec![]));
            g.net.push(grant("else.invalid", vec![Get, Post]));
        }
        18 => g.net.push(grant("*", vec![Get, Post])),
        19 => g.net.push(grant("*.invalid", vec![Get, Post])),
        _ => g.net.push(grant("next.invalid", vec![Get, Post])),
    }
    let fields = if kind >= 2 {
        vec![("x".into(), "dummy".into()), ("y".into(), "fixture".into())]
    } else {
        vec![]
    };
    let payload = if kind == 0 || kind == 3 {
        None
    } else {
        Some(&[255u8, 0][..])
    };
    RECORD.set(Test {
        status,
        limit,
        flag,
        calls: vec![],
    });
    let (tx, rx) = mpsc::channel();
    let result = parse_http_url("http://api.invalid:808", &g, method)
        .and_then(|u| http_fetch(method, u, payload, &g, &fields, &tx));
    drop(tx);
    let code = match result {
        Ok(r) => {
            assert_eq!(r.status(), 200);
            200
        }
        Err(e) => -(e as i32),
    };
    let mut row = vec![
        kind,
        status.into(),
        limit as i32,
        flag as i32,
        code,
        rx.iter().count() as i32,
    ];
    RECORD.with_borrow(|r| row.extend(&r.calls));
    println!(
        "[{}]",
        row.iter().map(i32::to_string).collect::<Vec<_>>().join(",")
    );
}

fn main() {
    for kind in 0..3 {
        for status in 300..400 {
            for flag in 0..4 {
                exercise(kind, status, 1, flag);
            }
        }
        for status in [300, 301, 302, 303, 307, 308, 399] {
            for n in [0, 1, 2, 5, 6] {
                for flag in 4..20 {
                    exercise(kind, status, n, flag);
                }
            }
        }
    }
    // Only a direct call can supply GET headers in this harness.
    exercise(3, 307, 0, 0);
    exercise(3, 307, 1, 0);
}
