//! Synthetic offline observations for one pinned Unix guest in a new
//! private work directory. No caller-supplied names, images or grants.
use sigil_runtime::{FsGrant, FsWriteGrant, IoGrants, ToolError, execute_ephemeral};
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
    filter: u8,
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
        match meta.fields().len() {
            3 => self.filter & 1 != 0,
            4 => self.filter & 2 != 0,
            _ => panic!("unsupported fields"),
        }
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
        if let Some(grant) = f.grant {
            assert_eq!(meta.fields().len(), 3);
            assert_eq!(grant, "Allowed");
            assert_eq!(f.shim.as_deref(), Some("fs_write"));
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

fn identity(path: &str) -> (u64, u64) {
    let meta = fs::symlink_metadata(path).unwrap();
    assert!(meta.is_dir() || (meta.is_file() && meta.nlink() == 1));
    (meta.dev(), meta.ino())
}

fn observe(filter: u8, n: usize, grant: usize, old: bool, body: &[u8]) {
    let home = env::current_dir().unwrap();
    let name = format!("case-{filter}-{n}-{grant}-{old}-{}", body.len());
    fs::create_dir(&name).unwrap();
    env::set_current_dir(&name).unwrap();
    for dir in ["out", "out2", "out/a", "out/fold"] {
        fs::create_dir(dir).unwrap();
    }
    let (wire, target) = [
        ("out/data", "out/data"),
        ("out//dat", "out/dat"),
        ("out/dat/", "out/dat"),
        ("out/da/.", "out/da"),
        ("out/éé", "out/éé"),
        ("out/fold", "out/data"),
        ("nil/data", "out/data"),
        ("out/a/..", "out/data"),
        ("filename", "out/data"),
        ("bad-utf8", "out/data"),
    ][n];
    assert_eq!(wire.len(), 8);
    let parent = fs::canonicalize("out").unwrap();
    let exact = parent.join("data");
    let sibling = fs::canonicalize("out2").unwrap();
    let reads = if grant == 1 || grant == 5 {
        vec![FsGrant {
            root: parent.clone(),
        }]
    } else {
        vec![]
    };
    let roots = match grant {
        0 | 1 => vec![],
        2 => vec![sibling],
        3 => vec![parent],
        4 => vec![exact],
        5 => vec![sibling, exact, parent],
        _ => unreachable!(),
    };
    let grants = IoGrants {
        fs: reads,
        fs_write: roots
            .into_iter()
            .map(|root| FsWriteGrant { root })
            .collect(),
        ..Default::default()
    };
    fs::write("out2/dat", b"sentinel").unwrap();
    let dirs = ["out", "out2", "out/fold", "out/a", "out2/dat"];
    let ids = dirs.map(identity);
    if old {
        fs::write(target, [17, 34, 200, 42]).unwrap();
    }
    let before = old.then(|| identity(target));
    let guest = &include_bytes!("images.bin")[297..579];
    let cap = Capture {
        filter,
        events: Arc::default(),
    };
    let input = if n == 9 {
        b"out/dat\xff".as_slice()
    } else {
        wire.as_bytes()
    };
    let result = tracing::subscriber::with_default(cap.clone(), || {
        execute_ephemeral(guest, &[input, body].concat(), 128, &grants)
    });
    let code = match result {
        Ok(r) => {
            assert!(r.output.is_empty());
            assert_eq!(r.fuel_consumed, 0);
            0
        }
        Err(ToolError::Trapped { message }) => match message.as_str() {
            "required host profile differs from installed profile" => 1,
            "tool returned error (400)" => -400,
            "tool returned error (403)" => -403,
            "tool returned error (404)" => -404,
            "tool returned error (500)" => -500,
            _ => panic!("unexpected trap {message:?}"),
        },
        _ => panic!("unexpected result"),
    };
    assert_eq!(dirs.map(identity), ids);
    assert_eq!(fs::read("out2/dat").unwrap(), b"sentinel");
    assert!(
        !Path::new("nil").try_exists().unwrap() && !Path::new("filename").try_exists().unwrap()
    );
    let present = Path::new(target).try_exists().unwrap();
    assert_eq!(present, old || code == 0);
    assert_eq!(
        fs::read_dir("out").unwrap().count(),
        2 + usize::from(present)
    );
    assert_eq!(fs::read_dir("out2").unwrap().count(), 1);
    assert_eq!(fs::read_dir(".").unwrap().count(), 2);
    let saved = if present {
        let after = identity(target);
        if let Some(start) = before {
            assert_eq!(after, start);
        }
        assert!(!ids.contains(&after));
        format!("{:?}", fs::read(target).unwrap())
    } else {
        "null".to_owned()
    };
    let events = cap.events.lock().unwrap().join(",");
    println!(
        "{}",
        format!("[{filter},{n},{grant},{old},{body:?},{code},{saved},[{events}]]").replace(' ', "")
    );
    env::set_current_dir(home).unwrap();
}

fn main() {
    if cfg!(compatible) {
        footprint();
    }
    for filter in if cfg!(filtered) { 0..4 } else { 3..4 } {
        for n in 0..10 {
            for grant in 0..6 {
                for old in [false, true] {
                    for body in [&[][..], &[0], &[255, 0, 13, 10, 65]] {
                        observe(filter, n, grant, old, body);
                    }
                }
            }
        }
    }
}

// Reconstruct the shared-use table from the separately decoded writer
// declaration. No installed operation may acquire these research domains.
fn footprint() {
    use sigil_abi::host_contract::{
        HostAccessMode::{Read, ReadWrite, Write},
        HostContractProfile,
        HostDomainKind::{GuestMemory, Output, State},
        HostDomainScope,
        HostValueType::{I32, I64},
        SecurityLabel::Internal,
    };
    let raw = &include_bytes!("images.bin")[579..];
    let profile = HostContractProfile::decode(raw).unwrap();
    let installed = sigil_runtime::ephemeral_host_profile();
    assert_eq!(profile.identity(), "research-unix-file-write");
    assert_eq!(profile.revision(), 1);
    assert_eq!(profile.canonical_bytes(), raw);
    assert!(
        installed
            .check_required_fingerprint(&profile.fingerprint())
            .is_err()
    );
    let op = profile
        .resolve("ffi", "fs_write", &[I32; 4], &[I64])
        .unwrap();
    let original = installed
        .resolve("ffi", "fs_write", &[I32; 4], &[I64])
        .unwrap();
    assert!(original.domains.is_empty());
    assert_eq!(op.domains.len(), 6);
    assert_eq!(profile.domains().len(), 6);
    let uses = |name, kind, mode| {
        let i = profile
            .domains()
            .iter()
            .position(|d| {
                d.name == name
                    && d.kind == kind
                    && d.label == Internal
                    && d.scope == HostDomainScope::Shared
            })
            .unwrap();
        let access = &op.domains[i];
        assert_eq!(access.domain, name);
        assert!(access.mode == mode || access.mode == ReadWrite);
        u8::try_from(2 * i).unwrap() + u8::from(mode == Write)
    };
    let file = uses("file-bytes", State, Write);
    let guest = uses("guest", GuestMemory, Read);
    let handle = uses("handle", State, Read);
    let update = uses("handle", State, Write);
    let log = uses("instrumentation", Output, Write);
    let lookup = uses("namespace", State, Read);
    let edit = uses("namespace", State, Write);
    let grant = uses("write-grants", State, Read);
    let rows: [&[u8]; 30] = [
        &[log],
        &[lookup],
        &[lookup],
        &[grant],
        &[lookup, edit, file, update],
        &[edit, file, update],
        &[],
        &[handle, update, file],
        &[handle, update, file],
        &[handle, update],
        &[handle, update],
        &[handle, update],
        &[handle, update],
        &[],
        &[log],
        &[guest],
        &[guest],
        &[guest],
        &[guest],
        &[grant],
        &[],
        &[],
        &[],
        &[],
        &[],
        &[],
        &[],
        &[],
        &[],
        &[edit],
    ];
    let mut bytes = vec![1, 30];
    for row in rows {
        bytes.push(u8::try_from(row.len()).unwrap());
        bytes.extend_from_slice(row);
    }
    let mut out = fs::File::create_new("uses.bin").unwrap();
    std::io::Write::write_all(&mut out, &bytes).unwrap();
}
