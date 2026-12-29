//! Compile with the unchanged watchdog function and constants in watch.rs.
//! Synthetic services only. No sockets, ambient grants or credentials.
use std::sync::atomic::{AtomicBool, AtomicUsize, Ordering::SeqCst};
use std::sync::mpsc::Sender;
use std::time::{Duration, Instant};

struct HttpMethod(usize, usize);
struct IoGrants;

static COPIES: AtomicUsize = AtomicUsize::new(0);
static CALLS: AtomicUsize = AtomicUsize::new(0);
static READS: AtomicUsize = AtomicUsize::new(0);
static UNBLOCK: AtomicBool = AtomicBool::new(false);
static LATE: AtomicBool = AtomicBool::new(false);
static PANIC: AtomicBool = AtomicBool::new(false);

impl Clone for IoGrants {
    fn clone(&self) -> Self {
        COPIES.fetch_add(1, SeqCst);
        Self
    }
}

include!("watch.rs");

fn http_fetch(
    HttpMethod(n, mode): HttpMethod,
    _url: String,
    _body: Option<&[u8]>,
    _grants: &IoGrants,
    _headers: &[(String, String)],
    tx: &Sender<HttpProgress>,
) -> Result<usize, u32> {
    CALLS.fetch_add(1, SeqCst);
    let hops = if mode == 1 || mode == 2 { n - 1 } else { n };
    for _ in 0..hops {
        let _ = tx.send(HttpProgress::Hop);
    }
    match mode {
        0 if n == 6 => Err(310),
        0 => Err(418),
        1 | 2 => Ok(mode),
        3 => Err(502),
        4 => panic!("synthetic disconnect"),
        5 => Err(403),
        6 => {
            while !UNBLOCK.load(SeqCst) {
                std::thread::sleep(Duration::from_millis(1));
            }
            LATE.store(tx.send(HttpProgress::Hop).is_err(), SeqCst);
            Ok(1)
        }
        _ => unreachable!(),
    }
}

fn read_http_body(mode: usize) -> Result<Vec<u8>, u32> {
    READS.fetch_add(1, SeqCst);
    if mode == 2 {
        Err(502)
    } else {
        Ok(vec![0, 255, 1])
    }
}

fn check(previous: usize, n: usize, mode: usize) {
    for v in [&COPIES, &CALLS, &READS] {
        v.store(0, SeqCst);
    }
    PANIC.store(false, SeqCst);
    OUTSTANDING_HTTP_WORKERS.store(previous, SeqCst);
    let started = Instant::now();
    let r = http_fetch_body_bounded(HttpMethod(n, mode), String::new(), None, &IoGrants, vec![]);
    if mode == 6 {
        assert!(started.elapsed() >= HTTP_WATCHDOG_TIMEOUT);
        assert_eq!(OUTSTANDING_HTTP_WORKERS.load(SeqCst), previous + 1);
        UNBLOCK.store(true, SeqCst);
    }
    let until = Instant::now() + Duration::from_secs(10);
    while OUTSTANDING_HTTP_WORKERS.load(SeqCst) != previous {
        assert!(Instant::now() < until);
        std::thread::sleep(Duration::from_millis(1));
    }
    let value = match r {
        Err(e) => -i64::from(e),
        Ok(bytes) => {
            assert_eq!(bytes, [0, 255, 1]);
            3
        }
    };
    println!(
        "[{previous},{n},{mode},{value},{},{},{},{},{}]",
        COPIES.load(SeqCst),
        CALLS.load(SeqCst),
        READS.load(SeqCst),
        PANIC.load(SeqCst) as u8,
        LATE.load(SeqCst) as u8
    );
}

fn main() {
    assert_eq!(HTTP_WATCHDOG_TIMEOUT, Duration::from_millis(2500));
    std::panic::set_hook(Box::new(|info| {
        if info.payload().downcast_ref::<&str>() == Some(&"synthetic disconnect") {
            PANIC.store(true, SeqCst);
        } else {
            std::process::abort();
        }
    }));
    for previous in [0, 63, 64, 65] {
        for n in 0..=6 {
            for mode in 0..5 {
                if (n == 0 && matches!(mode, 1 | 2)) || (n == 6 && matches!(mode, 3 | 4)) {
                    continue;
                }
                check(previous, n, mode);
            }
        }
        check(previous, 7, 5);
    }
    check(0, 0, 6);
}
