//! Exercise the actual CSV guest against private FIFOs and regular files.
//! Only the producer and the filesystem fixtures are under test control.
use sigil_runtime::{FsGrant, IoGrants, ToolError, execute_ephemeral};
use std::fs::{self, File, OpenOptions};
use std::io::Write;
use std::os::unix::fs::{FileTypeExt, MetadataExt, OpenOptionsExt};
use std::path::PathBuf;
use std::thread;
use std::time::Duration;

fn grants(paths: &[PathBuf]) -> IoGrants {
    IoGrants {
        fs: paths.iter().cloned().map(|root| FsGrant { root }).collect(),
        ..Default::default()
    }
}

fn call(path: &str, fuel: u64, g: &IoGrants) -> Vec<i64> {
    let guest = &include_bytes!("images.bin")[297..773];
    match execute_ephemeral(guest, path.as_bytes(), fuel, g) {
        Ok(value) => {
            let mut row = vec![0, value.fuel_consumed as i64];
            row.extend(value.output.iter().map(|x| i64::from(*x)));
            row
        }
        Err(ToolError::FuelExhausted { consumed }) => vec![801, consumed as i64],
        Err(ToolError::Trapped { message }) => match message.as_str() {
            "tool returned error (403)" => vec![-403, 0],
            "tool returned error (404)" => vec![-404, 0],
            "tool returned error (413)" => vec![-413, 0],
            "required host profile differs from installed profile" => vec![-1, 0],
            _ => panic!("unexpected guest trap"),
        },
        _ => panic!("unexpected guest error"),
    }
}

fn identity(meta: &fs::Metadata) -> (u64, u64) {
    (meta.dev(), meta.ino())
}

fn regular(path: &str, xs: &[u8]) {
    let mut f = OpenOptions::new()
        .create_new(true)
        .write(true)
        .mode(0o600)
        .open(path)
        .unwrap();
    f.write_all(xs).unwrap();
}

// Poll only the private fixture. No reader is opened by the producer.
fn try_writer() -> Option<File> {
    match File::options()
        .write(true)
        .custom_flags(libc::O_NONBLOCK)
        .open("a/b")
    {
        Ok(file) => Some(file),
        Err(e) if e.raw_os_error() == Some(libc::ENXIO) => None,
        Err(e) => panic!("writer open: {e}"),
    }
}

fn producer() -> File {
    loop {
        if let Some(file) = try_writer() {
            return file;
        }
        thread::sleep(Duration::from_micros(100));
    }
}

// This isolated child inherits only stdio. Its sole reader is the guest.
// Observe metadata of this process's own low descriptors, never open,
// borrow, read, mutate or close a descriptor on behalf of the guest.
// The producer stays connected until the reader has completed open.
// Unexpected descriptor placement fails closed at the watchdog deadline.
fn wait_for_reader(key: (u64, u64)) -> libc::c_int {
    loop {
        for fd in 3..64 {
            let mut info = std::mem::MaybeUninit::<libc::stat>::uninit();
            // SAFETY: fstat accepts any fd and a suitably aligned output
            // buffer. Only use stat fields after successful initialization.
            let status = unsafe { libc::fstat(fd, info.as_mut_ptr()) };
            if status != 0 {
                continue;
            }
            // SAFETY: fstat succeeded above.
            let meta = unsafe { info.assume_init() };
            if meta.st_mode & libc::S_IFMT == libc::S_IFIFO
                && (meta.st_dev as u64, meta.st_ino as u64) == key
            {
                // SAFETY: F_GETFL takes no additional argument. A reader
                // cannot finish normally while the empty FIFO is held open.
                let flags = unsafe { libc::fcntl(fd, libc::F_GETFL) };
                assert!(flags >= 0);
                if flags & libc::O_ACCMODE == libc::O_RDONLY {
                    return fd;
                }
            }
        }
        thread::sleep(Duration::from_micros(100));
    }
}

// Only observe the pending byte count of the matching read end while
// the producer still holds this private FIFO open. No content access.
fn wait_until_drained(fd: libc::c_int) {
    loop {
        let mut count: libc::c_int = -1;
        // SAFETY: FIONREAD accepts a writable int. The matched reader
        // remains open through normal delivery until the writer closes.
        assert_eq!(unsafe { libc::ioctl(fd, libc::FIONREAD, &mut count) }, 0);
        assert!(count >= 0);
        if count == 0 {
            break;
        }
        thread::sleep(Duration::from_micros(100));
    }
}

fn send(f: &mut File, mut part: &[u8]) {
    while !part.is_empty() {
        match f.write(part) {
            Ok(0) => panic!("no progress"),
            Ok(n) => part = &part[n..],
            Err(e) if e.kind() == std::io::ErrorKind::WouldBlock => {
                thread::sleep(Duration::from_micros(100))
            }
            Err(e) if e.kind() == std::io::ErrorKind::Interrupted => continue,
            Err(e) => panic!("writer failed: {e}"),
        }
    }
}

// The outer replay also limits the complete child process. A stuck
// handshake, write or guest must fail the entire trial without retrying.
fn watchdog() -> std::sync::mpsc::Sender<usize> {
    use std::sync::mpsc::{RecvTimeoutError, channel};
    let (tx, rx) = channel();
    thread::spawn(move || {
        let mut case = 0;
        loop {
            match rx.recv_timeout(Duration::from_secs(15)) {
                Ok(n) => case = n,
                Err(RecvTimeoutError::Disconnected) => break,
                Err(RecvTimeoutError::Timeout) => {
                    eprintln!("fixture deadline at case {case}");
                    std::process::exit(70);
                }
            }
        }
    });
    tx
}

fn pipe(path: &str, b: u64, g: &IoGrants, xs: &[u8], mode: usize, chunk: usize) -> Vec<i64> {
    let meta = fs::symlink_metadata("a/b").unwrap();
    assert!(meta.file_type().is_fifo() && meta.nlink() == 1 && (meta.mode() & 0o077) == 0);
    let key = identity(&meta);
    let canonical = fs::canonicalize(path).unwrap();
    assert!(g.fs_read_allowed(&canonical));
    assert!(try_writer().is_none());
    let answer = thread::scope(|scope| {
        let guest = scope.spawn(|| call(path, b, g));
        let mut producer = producer();
        let reader = wait_for_reader(key);
        assert_eq!(identity(&producer.metadata().unwrap()), key);
        let send = |f: &mut File, bytes: &[u8]| {
            for part in bytes.chunks(chunk) {
                send(f, part);
                assert_eq!(identity(&f.metadata().unwrap()), key);
            }
        };
        let cut = if mode == 2 { xs.len() / 2 } else { 0 };
        send(&mut producer, &xs[..cut]);
        if mode != 0 {
            fs::rename("a/b", "a/active").unwrap();
            regular("a/b", b"replacement\n");
            assert_eq!(identity(&fs::metadata("a/active").unwrap()), key);
            assert_ne!(identity(&fs::metadata("a/b").unwrap()), key);
        }
        send(&mut producer, &xs[cut..]);
        wait_until_drained(reader);
        // Allow the reader to request EOF. The delay cannot prove progress.
        thread::sleep(Duration::from_micros(500));
        assert!(!guest.is_finished(), "premature return before writer close");
        drop(producer);
        guest.join().unwrap()
    });
    if mode != 0 {
        assert_eq!(fs::read("a/b").unwrap(), b"replacement\n");
        assert_eq!(
            call(path, 13, g),
            [
                vec![0, 13],
                b"replacement".iter().map(|x| i64::from(*x)).collect()
            ]
            .concat()
        );
        fs::remove_file("a/b").unwrap();
        fs::rename("a/active", "a/b").unwrap();
    }
    assert_eq!(identity(&fs::metadata("a/b").unwrap()), key);
    assert!(try_writer().is_none());
    answer
}

fn new_pipe() {
    // SAFETY: the NUL-terminated path lives for the whole call. The
    // fixture directory is private and the leaf must be absent.
    assert_eq!(unsafe { libc::mkfifo(c"a/b".as_ptr(), 0o600) }, 0);
}

fn main() {
    let enabled = match std::env::args().nth(1).as_deref() {
        Some("match") => true,
        Some("mismatch") => false,
        _ => panic!("missing profile"),
    };
    fs::create_dir("a").unwrap();
    fs::create_dir("aa").unwrap();
    let root = fs::canonicalize("a").unwrap();
    let other = fs::canonicalize("aa").unwrap();
    let file = root.join("b");
    let groups = [
        grants(std::slice::from_ref(&root)),
        grants(&[file]),
        grants(&[other.clone(), root]),
    ];
    let progress = watchdog();
    let cases = include_str!("plans.tsv");
    let mut expected = Vec::new();
    for fifo in [false, true] {
        if fifo {
            new_pipe();
            let denied = call("a/b", 10, &grants(&[other.clone()]));
            let missing = call("a/missing", 10, &groups[0]);
            assert_eq!(denied, vec![if enabled { -403 } else { -1 }, 0]);
            assert_eq!(missing, vec![if enabled { -404 } else { -1 }, 0]);
            println!("{denied:?}");
            println!("{missing:?}");
            fs::remove_file("a/b").unwrap();
        }
        let mut trial = |index: usize,
                         path: &str,
                         xs: &[u8],
                         b: u64,
                         g: &IoGrants,
                         mode: usize,
                         chunk: usize| {
            progress.send(index).unwrap();
            if !fifo {
                regular("a/b", xs);
                let answer = call(path, b, g);
                if !enabled {
                    assert_eq!(answer, [-1, 0]);
                }
                expected.push(answer);
                fs::remove_file("a/b").unwrap();
            } else {
                new_pipe();
                let answer = if enabled {
                    pipe(path, b, g, xs, mode, chunk)
                } else {
                    call(path, b, g)
                };
                fs::remove_file("a/b").unwrap();
                assert_eq!(expected[index], answer);
                println!("{answer:?}");
            }
        };
        for (index, l) in cases.lines().enumerate() {
            let mut fields = l.split('\t');
            let name = fields.next().unwrap().parse::<usize>().unwrap();
            let group = fields.next().unwrap().parse::<usize>().unwrap();
            let mode = fields.next().unwrap().parse().unwrap();
            let chunk = fields.next().unwrap().parse().unwrap();
            let b = fields.next().unwrap().parse().unwrap();
            let xs: Vec<u8> = fields.map(|s| s.parse().unwrap()).collect();
            trial(
                index,
                ["a/b", "a//b", "a/./b"][name],
                &xs,
                b,
                &groups[group],
                mode,
                chunk,
            );
        }
        let mut index = cases.lines().count();
        for n in [65535, 65536, 65537, 5242879, 5242880, 5242881] {
            let mut xs = vec![165; n];
            xs[..5].copy_from_slice(&[97, 44, 98, 255, 13]);
            for b in [n, n + 1] {
                trial(index, "a/b", &xs, b as u64, &groups[0], 2, 4093);
                index += 1;
            }
        }
        if fifo {
            assert_eq!(expected.len(), index);
        }
    }
    fs::remove_dir("aa").unwrap();
    fs::remove_dir("a").unwrap();
}
