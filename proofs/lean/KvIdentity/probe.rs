//! Synthetic offline observations for three fixed KV guests in a new
//! private work directory. No caller-supplied names, images or grants.
use sigil_runtime::{IoGrants, KvGrant, KvWriteGrant, ToolError, execute_ephemeral};
use std::{env, fs, os::unix::fs::MetadataExt, path::Path};

use std::{
    fmt,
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
    grant: Option<String>,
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
        if field.name() == "grant" {
            assert!(self.grant.replace(format!("{value:?}")).is_none());
        } else {
            assert_eq!(field.name(), "message");
            self.record_str(field, &format!("{value:?}"));
        }
    }
}

#[derive(Clone)]
struct Capture {
    name: &'static str,
    events: Arc<Mutex<Vec<String>>>,
}

impl Subscriber for Capture {
    fn register_callsite(&self, _: &'static Metadata<'static>) -> Interest {
        Interest::sometimes()
    }
    fn enabled(&self, meta: &Metadata<'_>) -> bool {
        if meta.target() != "sigil_runtime::ffi" {
            return false;
        }
        true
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
        assert!([3, 4].contains(&meta.fields().len()));
        let mut f = Fields::default();
        event.record(&mut f);
        assert_eq!(f.shim.as_deref(), Some(self.name));
        if let Some(grant) = f.grant {
            assert_eq!(meta.fields().len(), 3);
            assert_eq!(grant, "Allowed");
            assert_eq!(f.message.as_deref(), Some("ffi_shim_entry"));
            assert!(f.bytes.is_none() && f.code.is_none());
            self.events.lock().unwrap().push("\"entry\"".into());
            return;
        }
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

use sha2::{Digest, Sha256};

fn file_id(path: &Path) -> (u64, u64) {
    let meta = fs::symlink_metadata(path).unwrap();
    assert!(meta.is_file() && meta.nlink() == 1);
    (meta.dev(), meta.ino())
}

fn roots(style: usize, read: bool) -> Vec<(&'static str, &'static str)> {
    match style {
        0 => vec![],
        1 if !read => vec![],
        2 if read => vec![],
        1 | 2 => vec![("db", "a")],
        3 => vec![("db", "a"), ("db", "b")],
        4 | 5 => vec![("db", if (style == 4) == read { "b" } else { "a" })],
        6 => vec![("db", "b"), ("db", "a")],
        7 => vec![("xy", "a"), ("db", "a"), ("é", "b")],
        _ => unreachable!(),
    }
}

const KEYS: [[u8; 2]; 4] = [[0, 0], [47, 255], [17, 200], [0, 0]];

fn observe(n: usize, g: usize, state: usize, m: usize) {
    let home = env::current_dir().unwrap();
    let folder = format!("run-{n}-{g}-{state}-{m}");
    fs::create_dir(&folder).unwrap();
    env::set_current_dir(&folder).unwrap();
    let dir = |name: &str| fs::canonicalize(name).unwrap();
    for root in ["a", "b"] {
        fs::create_dir(root).unwrap();
        fs::write(Path::new(root).join("sentinel"), [42]).unwrap();
    }
    let namespace = ["db", "db", "é", "xy"][n];
    let key = KEYS[n];
    let value: &[u8] = [&[][..], &[255, 0, 13], &[0], &[4, 5]][n];
    let file = format!("{:x}.kv", Sha256::digest(key));
    let a = dir("a").join(&file);
    let b = dir("b").join(&file);
    let paths = [
        a.clone(),
        a.with_extension("kv.tmp"),
        b.clone(),
        b.with_extension("kv.tmp"),
    ];
    let mut original = Vec::new();
    for (j, p) in paths.iter().enumerate() {
        if (state & (1 << (j % 2)) != 0) == (j < 2) {
            fs::write(p, [j as u8, 255, 17]).unwrap();
            original.push((file_id(p), 10 + j));
        }
    }
    assert_eq!(original.len(), 2);
    let grants = IoGrants {
        kv: roots(g, true)
            .into_iter()
            .map(|(s, p)| KvGrant {
                namespace: s.into(),
                root: dir(p),
            })
            .collect(),
        kv_write: roots(g, false)
            .into_iter()
            .map(|(s, p)| KvWriteGrant {
                namespace: s.into(),
                root: dir(p),
            })
            .collect(),
        ..Default::default()
    };
    let raw = include_bytes!("kv.bin");
    let (name, guest) = [
        ("kv_put", &raw[297..604]),
        ("kv_get", &raw[901..1181]),
        ("kv_delete", &raw[1478..1761]),
    ][m];
    let input = [namespace.as_bytes(), &key, if m == 0 { value } else { &[] }].concat();
    let cap = Capture {
        name,
        events: Arc::default(),
    };
    let result = tracing::subscriber::with_default(cap.clone(), || {
        execute_ephemeral(guest, &input, 128, &grants)
    });
    let (code, output) = match result {
        Ok(r) => {
            assert_eq!(r.fuel_consumed, 0);
            let code = if m == 1 {
                (1028_i64 << 32) + i64::try_from(r.output.len()).unwrap()
            } else {
                0
            };
            (code, r.output)
        }
        Err(ToolError::Trapped { message }) => {
            let code = match message.as_str() {
                "required host profile differs from installed profile" => 1,
                "tool returned error (403)" => -403,
                "tool returned error (404)" => -404,
                other => panic!("unexpected failure {other:?}"),
            };
            (code, vec![])
        }
        _ => panic!("unexpected execution result"),
    };
    let mut files = Vec::new();
    for p in &paths {
        if p.try_exists().unwrap() {
            let id = file_id(p);
            let number = original.iter().find(|(k, _)| *k == id).map_or(20, |x| x.1);
            files.push(format!("[{number},{:?}]", fs::read(p).unwrap()));
        } else {
            files.push("null".to_string());
        }
    }
    assert_eq!(fs::read_dir(".").unwrap().count(), 2);
    for (j, root) in ["a", "b"].iter().enumerate() {
        assert_eq!(fs::read(Path::new(root).join("sentinel")).unwrap(), [42]);
        assert_eq!(
            fs::read_dir(root).unwrap().count(),
            1 + files[2 * j..2 * j + 2]
                .iter()
                .filter(|x| *x != "null")
                .count()
        );
    }
    let events = cap.events.lock().unwrap().join(",");
    println!(
        "{}",
        format!(
            "[{n},{g},{state},{m},{code},{output:?},[{}],[{events}]]",
            files.join(",")
        )
        .replace(' ', "")
    );
    env::set_current_dir(home).unwrap();
}

fn footprint() {
    use sigil_abi::host_contract::{
        HostAccessMode::{Read, ReadWrite, Write},
        HostContractProfile,
        HostDomainKind::{GuestMemory, Output, State},
        HostDomainScope,
        HostValueType::{I32, I64},
        SecurityLabel::Internal,
    };
    let bytes = &include_bytes!("kv.bin")[1761..];
    let desc = HostContractProfile::decode(bytes).unwrap();
    assert_eq!(desc.identity(), "research-kv");
    assert_eq!(desc.canonical_bytes(), bytes);
    let current = sigil_runtime::ephemeral_host_profile();
    assert!(
        current
            .check_required_fingerprint(&desc.fingerprint())
            .is_err()
    );
    let mut out = vec![1u8, 3];
    let domains = [
        ("guest", GuestMemory),
        ("instrumentation", Output),
        ("published", State),
        ("read-grants", State),
        ("temporary", State),
        ("write-grants", State),
    ];
    assert_eq!(desc.domains().len(), 6);
    for (name, n) in [("kv_delete", 4), ("kv_get", 4), ("kv_put", 6)] {
        let op = desc.resolve("ffi", name, &[I32; 6][..n], &[I64]).unwrap();
        assert!(
            current
                .resolve("ffi", name, &[I32; 6][..n], &[I64])
                .unwrap()
                .domains
                .is_empty()
        );
        let mut uses = Vec::new();
        for (i, (label, kind)) in domains.iter().enumerate() {
            let domain = &desc.domains()[i];
            assert_eq!(domain.name, *label);
            assert_eq!(domain.kind, *kind);
            assert_eq!(domain.label, Internal);
            assert_eq!(domain.scope, HostDomainScope::Shared);
            if let Some(a) = op.domains.iter().find(|a| a.domain == *label) {
                let base = u8::try_from(2 * i).unwrap();
                if matches!(a.mode, Read | ReadWrite) {
                    uses.push(base);
                }
                if matches!(a.mode, Write | ReadWrite) {
                    uses.push(base + 1);
                }
            }
        }
        out.push(u8::try_from(uses.len()).unwrap());
        out.extend(uses);
    }
    fs::write("uses.bin", out).unwrap();
}

fn main() {
    if cfg!(compatible) {
        footprint();
    }
    let mut bytes = vec![];
    for (n, key) in KEYS.iter().enumerate() {
        bytes.extend_from_slice(&Sha256::digest(key));
        for g in 0..8 {
            for state in 0..4 {
                for m in 0..3 {
                    observe(n, g, state, m);
                }
            }
        }
    }
    fs::write("digests.bin", bytes).unwrap();
}
