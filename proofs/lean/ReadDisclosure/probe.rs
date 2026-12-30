//! Exercise the real tool API and capture the typed FFI events for each call.
//! Only synthetic paths and regular files inside a private directory are used.
use sigil_runtime::{FsGrant, IoGrants, ToolError, execute_ephemeral};
use std::{
    fmt, fs,
    sync::{Arc, Mutex},
};
use tracing::{
    Event, Level, Metadata, Subscriber,
    field::{Field, Visit},
    span::{Attributes, Id, Record},
    subscriber::Interest,
};

#[derive(Default)]
struct Fields {
    message: Option<String>,
    shim: Option<String>,
    code: Option<i64>,
    bytes: Option<u64>,
}

impl Visit for Fields {
    fn record_str(&mut self, field: &Field, value: &str) {
        let slot = match field.name() {
            "message" => &mut self.message,
            "shim" => &mut self.shim,
            _ => panic!("unexpected string field"),
        };
        assert!(slot.replace(value.to_owned()).is_none());
    }

    fn record_i64(&mut self, field: &Field, value: i64) {
        assert_eq!(field.name(), "result_code");
        assert!(self.code.replace(value).is_none());
    }

    fn record_u64(&mut self, field: &Field, value: u64) {
        assert_eq!(field.name(), "output_bytes");
        assert!(self.bytes.replace(value).is_none());
    }

    fn record_debug(&mut self, field: &Field, value: &dyn fmt::Debug) {
        assert_eq!(field.name(), "message");
        self.record_str(field, &format!("{value:?}"));
    }
}

#[derive(Clone)]
struct Capture {
    enabled: bool,
    events: Arc<Mutex<Vec<String>>>,
}

impl Subscriber for Capture {
    fn register_callsite(&self, _: &'static Metadata<'static>) -> Interest {
        Interest::sometimes()
    }
    fn enabled(&self, meta: &Metadata<'_>) -> bool {
        self.enabled && meta.target() == "sigil_runtime::ffi"
    }
    fn new_span(&self, _: &Attributes<'_>) -> Id {
        panic!("unexpected FFI span")
    }
    fn record(&self, _: &Id, _: &Record<'_>) {
        panic!("unexpected FFI record")
    }
    fn record_follows_from(&self, _: &Id, _: &Id) {
        panic!("unexpected FFI link")
    }
    fn enter(&self, _: &Id) {}
    fn exit(&self, _: &Id) {}
    fn event(&self, event: &Event<'_>) {
        let meta = event.metadata();
        assert!(self.enabled(meta));
        assert_eq!(meta.level(), &Level::TRACE);
        assert_eq!(meta.fields().len(), 4);
        let mut f = Fields::default();
        event.record(&mut f);
        self.events.lock().unwrap().push(format!(
            "[{:?},{:?},{:?},{:?},{},{}]",
            meta.target(),
            meta.level().as_str(),
            f.message.unwrap(),
            f.shim.unwrap(),
            f.code.unwrap(),
            f.bytes.unwrap()
        ));
    }
}

fn trial(mode: u8) {
    let guest = &include_bytes!("images.bin")[297..773];
    let cap = Capture {
        enabled: mode != 1,
        events: Arc::default(),
    };
    tracing::subscriber::with_default(cap.clone(), || {
        let run = |input: &[u8], b: u64, grants: &IoGrants| {
            let reply = match execute_ephemeral(guest, input, b, grants) {
                Ok(got) => format!("[0,{:?},{}]", got.output, got.fuel_consumed).replace(", ", ","),
                Err(e @ ToolError::FuelExhausted { consumed }) => {
                    format!("[1,{consumed},{:?}]", e.to_string())
                }
                Err(e @ ToolError::Trapped { .. }) => {
                    let displayed = e.to_string();
                    let ToolError::Trapped { message } = e else {
                        unreachable!()
                    };
                    format!("[2,{message:?},{displayed:?}]")
                }
                Err(ToolError::NoEntryPoint) => panic!("no entry"),
                Err(ToolError::EntryArity { .. }) => panic!("unexpected guest entry arity"),
                Err(ToolError::EntryCapsUngranted { .. }) => {
                    panic!("unexpected guest capability request")
                }
            };
            let rows = std::mem::take(&mut *cap.events.lock().unwrap());
            println!("[{mode},{reply},[{}]]", rows.join(","));
        };
        let root = fs::canonicalize("a").unwrap();
        let exact = fs::canonicalize("a/b").unwrap();
        let other = fs::canonicalize("aa").unwrap();
        let mut groups = vec![];
        for paths in [
            vec![root.clone()],
            vec![other.clone()],
            vec![exact],
            vec![other, root],
        ] {
            groups.push(IoGrants {
                fs: paths.into_iter().map(|root| FsGrant { root }).collect(),
                ..Default::default()
            });
        }
        for grants in &groups {
            for name in [
                b"a/b".as_slice(),
                b"a/./b",
                b"a//b",
                b"a/missing",
                b"a/b\0",
                b"\xff",
            ] {
                for xs in [
                    b"".as_slice(),
                    b"\n",
                    b"\r",
                    b"x\ny",
                    b"x\nz",
                    b"x\nyz",
                    b"x\ry",
                    b"a,b\nx\n",
                    b"\xff\0,\n",
                    b"a,b",
                ] {
                    fs::write("a/b", xs).unwrap();
                    let n = xs.len() as u64;
                    for budget in [0, n, n + 1, u64::MAX] {
                        run(name, budget, grants);
                    }
                }
            }
        }
        run(&vec![b'a'; 65537], 7, &groups[0]);
        fs::write("a/b", vec![0; 5242881]).unwrap();
        run(b"a/b", 7, &groups[0]);
    })
}
fn main() {
    fs::create_dir("a").unwrap();
    fs::create_dir("aa").unwrap();
    fs::write("a/b", []).unwrap();
    if cfg!(traced) {
        trial(1);
        trial(2);
    } else {
        trial(0);
    }
}
