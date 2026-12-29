//! Offline, fixed inputs. Every live grant is shadowed by a fixed
//! grant. Never sample the system clock or entropy in this probe.
use sigil_runtime::{
    IoGrants,
    RandomGrant::{Secure, Seeded},
    TimeGrant::{Frozen, Wall},
    ToolError, execute_ephemeral_with_memory_budget,
};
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
            assert!(matches!(grant.as_str(), "Allowed" | "Rejected"));
            assert_eq!(f.message.as_deref(), Some("ffi_shim_entry"));
            assert!(f.bytes.is_none() && f.code.is_none());
            self.events
                .lock()
                .unwrap()
                .push(format!("{}", grant == "Allowed"));
            return;
        }
        assert_eq!(meta.fields().len(), 4);
        assert_eq!(f.message.as_deref(), Some("ffi_shim_exit"));
        self.events
            .lock()
            .unwrap()
            .push(format!("[{},{}]", f.code.unwrap(), f.bytes.unwrap()));
    }
}

fn run(m: usize, g: usize, n: usize, budget: usize) {
    let raw = include_bytes!("sources.bin");
    let guest = [&raw[297..1016], &raw[1313..1554], &raw[1851..2106]][m];
    let grants = match g {
        0 => IoGrants::default(),
        1 => IoGrants {
            time: vec![Frozen(-403)],
            random: vec![Seeded(1)],
            ..Default::default()
        },
        2 => IoGrants {
            time: vec![Wall, Frozen(0), Frozen(8)],
            random: vec![Secure, Seeded(33), Seeded(2)],
            ..Default::default()
        },
        3 => IoGrants {
            time: vec![Frozen(i64::MIN), Wall],
            random: vec![Seeded(u64::MAX), Secure],
            ..Default::default()
        },
        4 => IoGrants {
            time: vec![Frozen(i64::MAX); 256],
            random: vec![Seeded(7); 256],
            ..Default::default()
        },
        5 => IoGrants {
            time: vec![Frozen(9)],
            random: vec![Seeded(12), Seeded(0)],
            ..Default::default()
        },
        6 => IoGrants {
            time: vec![Frozen(6); 257],
            random: vec![Seeded(5)],
            ..Default::default()
        },
        _ => unreachable!(),
    };
    let cap = Capture {
        name: if m == 0 { "time_now" } else { "random_bytes" },
        events: Arc::default(),
    };
    let result = tracing::subscriber::with_default(cap.clone(), || {
        execute_ephemeral_with_memory_budget(guest, &vec![0; n], 512, budget, &grants)
    });
    let (status, data) = match result {
        Ok(r) => {
            assert_eq!(r.fuel_consumed, 0);
            (0, r.output)
        }
        Err(ToolError::Trapped { message }) => {
            let code = match message.as_str() {
                "required host profile differs from installed profile" => 1,
                "tool returned error (403)" => -403,
                "tool returned error (400)" => -400,
                "tool returned error (500)" => -500,
                s if g >= 5 && grants.validate().unwrap_err().to_string() == s => 2,
                s if m == 0
                    && n == 64512
                    && s.contains("guest allocation exceeds forge memory limit") =>
                {
                    3
                }
                _ => panic!("unexpected {m} {g} {n} {budget} {message}"),
            };
            (code, vec![])
        }
        _ => panic!("unexpected result"),
    };
    let events = cap.events.lock().unwrap().join(",");
    println!("[{m},{g},{n},{budget},{status},{data:?},[{events}]]");
}
fn main() {
    for m in 0..3 {
        for g in 0..7 {
            for n in [0, 1, 2, 7, 8, 9, 15, 16, 17, 31, 127] {
                run(m, g, n, 65536);
            }
        }
    }
    for g in 0..5 {
        run(0, g, 64512, 65536);
    }
    for m in 1..3 {
        for (n, b) in [
            (32255, 65536),
            (32256, 65536),
            (32257, 65536),
            (32257, 65539),
            (32257, 131071),
            (32257, 131072),
            (64512, 65536),
            (64512, 131072),
            (65535, 131072),
            (65536, 196608),
            (65537, 196608),
        ] {
            run(m, 1, n, b);
        }
    }
}
