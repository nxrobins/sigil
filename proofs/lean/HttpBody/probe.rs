//! Compile the extracted reader unchanged. All inputs are synthetic.
//! No network, grants, ambient configuration or copied credentials.
use std::io::{Error, ErrorKind, Read, Result as IoResult};
use std::sync::{Arc, Mutex};

include!("reader.rs");

const LIMIT: usize = MAX_HTTP_BODY_BYTES + 1;

#[derive(Default)]
struct Log {
    count: usize,
    retries: usize,
    zeros: usize,
    errors: usize,
    probes: usize,
}

struct Stream {
    log: Arc<Mutex<Log>>,
    size: usize,
    stride: usize,
    fail: bool,
    pause: Option<usize>,
}

fn byte(i: usize) -> u8 {
    (i as u8).wrapping_mul(157) ^ ((i >> 8) as u8) ^ ((i >> 20) as u8)
}

impl Read for Stream {
    fn read(&mut self, out: &mut [u8]) -> IoResult<usize> {
        let mut log = self.log.lock().unwrap();
        if out.is_empty() {
            log.probes += 1;
            return Ok(0);
        }
        let pos = log.count;
        assert!(out.len() <= LIMIT - pos);
        if self.pause == Some(pos) {
            self.pause = None;
            log.retries += 1;
            return Err(ErrorKind::Interrupted.into());
        }
        if pos == self.size {
            if self.fail {
                log.errors += 1;
                return Err(Error::from(ErrorKind::UnexpectedEof));
            }
            log.zeros += 1;
            return Ok(0);
        }
        let end = self.pause.unwrap_or(self.size);
        let len = (end - pos).min(out.len()).min(self.stride);
        assert!(len > 0);
        for (i, cell) in out[..len].iter_mut().enumerate() {
            *cell = byte(pos + i);
        }
        log.count += len;
        Ok(len)
    }
}

fn exercise(size: usize, stride: usize, fail: bool, mode: usize) {
    let log = Arc::new(Mutex::new(Log::default()));
    let pause = match mode {
        1 => Some(0),
        2 => Some(size / 2),
        3 => Some(size),
        _ => None,
    };
    let source = Stream {
        log: Arc::clone(&log),
        size,
        stride,
        fail,
        pause,
    };
    let body = ureq::Body::builder().reader(source);
    let result = read_http_body(ureq::http::Response::new(body));
    let code = match result {
        Ok(bytes) => {
            assert_eq!(bytes.len(), size);
            assert!(bytes.iter().enumerate().all(|(i, b)| *b == byte(i)));
            bytes.len() as i64
        }
        Err(e) => -i64::from(e),
    };
    let m = log.lock().unwrap();
    println!(
        "[{size},{stride},{},{mode},{},{},{},{},{code}]",
        u8::from(fail),
        m.count,
        m.retries,
        m.zeros,
        m.errors
    );
}

fn main() {
    for size in [
        0,
        1,
        2,
        3,
        17,
        32,
        33,
        255,
        8192,
        LIMIT - 2,
        LIMIT - 1,
        LIMIT,
        LIMIT + 1,
        LIMIT + 8192,
    ] {
        for stride in [1, 7, 8191, LIMIT * 2] {
            if size > 8192 && stride < 8191 {
                continue;
            }
            for fail in [false, true] {
                for mode in 0..4 {
                    exercise(size, stride, fail, mode);
                }
            }
        }
    }
}
