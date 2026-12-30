//! Trusted, native, single-use worker transport. The private staging
//! directory, loader, native libraries and OS remain operator-controlled.
use super::{Failure, MAX_FRAME, MAX_REPLY, Result};
use rustix::process::{self, Pid, Resource, Rlimit, Signal, WaitIdOptions};
use sha2::{Digest, Sha256};
use std::{
    fs::{File, Permissions},
    io::{self, Read, Write},
    os::unix::{
        fs::{OpenOptionsExt, PermissionsExt},
        process::CommandExt,
    },
    path::Path,
    process::{Child, Command, Stdio},
    sync::{
        Arc,
        atomic::{AtomicUsize, Ordering},
    },
    time::{Duration, Instant},
};
use tempfile::TempDir;

const WALL: Duration = Duration::from_secs(10);
const MAX_BINARY: u64 = 512 << 20;
const MAX_WORKERS: usize = 4;
static ACTIVE: AtomicUsize = AtomicUsize::new(0);

/// Linux always requires the OS limit. On macOS, only an operator that
/// separately bounds memory may opt into the external-memory profile.
#[derive(Clone, Copy)]
pub enum MemoryBound {
    AddressSpace,
    External,
}

/// Immutable, operator-selected native program. No paths come from requests.
#[derive(Clone)]
pub struct Worker(Arc<TempDir>, [u8; 32]);

fn native(header: &[u8; 20]) -> bool {
    if cfg!(all(target_os = "macos", target_arch = "aarch64")) {
        header.starts_with(b"\xcf\xfa\xed\xfe\x0c\x00\x00\x01")
            && header[12..16] == 2u32.to_le_bytes()
    } else {
        cfg!(all(
            target_os = "linux",
            target_arch = "x86_64",
            target_env = "gnu"
        )) && header.starts_with(b"\x7fELF\x02\x01\x01")
            && matches!(&header[16..20], [2 | 3, 0, 62, 0])
    }
}

impl Worker {
    pub(super) fn digest(&self) -> [u8; 32] {
        self.1
    }

    /// Call during trusted operator setup. Stage a private executable copy
    /// from a regular file and check the bytes against a trusted release pin.
    /// The staging root must be private, stable and allow executable files.
    pub fn pin(
        binary: &Path,
        expected_sha256: [u8; 32],
        staging: &Path,
        memory: MemoryBound,
    ) -> Result<Self> {
        if !binary.is_absolute()
            || !staging.is_absolute()
            || (cfg!(target_os = "macos") && matches!(memory, MemoryBound::AddressSpace))
        {
            return Err(Failure::HostProfile);
        }
        let stage = || -> io::Result<_> {
            let mut source = File::options()
                .read(true)
                .custom_flags(libc::O_NOFOLLOW | libc::O_NONBLOCK)
                .open(binary)?;
            let meta = source.metadata()?;
            if !meta.is_file() || meta.len() > MAX_BINARY {
                return Err(io::ErrorKind::InvalidData.into());
            }
            let mut header = [0; 20];
            source.read_exact(&mut header)?;
            if !native(&header) {
                return Err(io::ErrorKind::InvalidData.into());
            }
            let dir = tempfile::Builder::new()
                .permissions(Permissions::from_mode(0o700))
                .tempdir_in(staging)?;
            let mut output = File::options()
                .write(true)
                .create_new(true)
                .mode(0o600)
                .open(dir.path().join("worker"))?;
            let mut hash = Sha256::new();
            let mut total = 0;
            let mut buf = [0; 32768];
            let mut reader = header.as_slice().chain(source);
            loop {
                let n = reader.read(&mut buf)?;
                if n == 0 {
                    break;
                }
                total += n as u64;
                if total > meta.len() {
                    return Err(io::ErrorKind::InvalidData.into());
                }
                hash.update(&buf[..n]);
                output.write_all(&buf[..n])?;
            }
            if total != meta.len() || <[u8; 32]>::from(hash.finalize()) != expected_sha256 {
                return Err(io::ErrorKind::InvalidData.into());
            }
            output.sync_all()?;
            output.set_permissions(Permissions::from_mode(0o500))?;
            Ok(Self(Arc::new(dir), expected_sha256))
        };
        stage().map_err(|_| Failure::Worker)
    }

    pub(super) fn exchange(&self, start: Instant, frame: &[u8]) -> Result<Vec<u8>> {
        if frame.len() > MAX_FRAME {
            return Err(Failure::Worker);
        }
        time_left(start)?;
        let path = self.0.path().join("worker");
        // The staging root is trusted and immutable during launch. Detect
        // replacement or damage between installation and later requests.
        self.recheck(start, &path)?;
        let mut cmd = Command::new(path);
        cmd.env_clear()
            .current_dir(self.0.path())
            .env("RAYON_NUM_THREADS", "1");
        transport(cmd, start, frame)
    }

    fn recheck(&self, start: Instant, path: &Path) -> Result<()> {
        let mut file = File::options()
            .read(true)
            .custom_flags(libc::O_NOFOLLOW | libc::O_NONBLOCK)
            .open(path)
            .map_err(|_| Failure::Worker)?;
        let meta = file.metadata().map_err(|_| Failure::Worker)?;
        if !meta.is_file() || meta.len() > MAX_BINARY || meta.permissions().mode() & 0o7777 != 0o500
        {
            return Err(Failure::Worker);
        }
        let mut hash = Sha256::new();
        let mut n = 0;
        let mut buf = [0; 32768];
        loop {
            time_left(start)?;
            let count = file.read(&mut buf).map_err(|_| Failure::Worker)?;
            if count == 0 {
                break;
            }
            n += count as u64;
            if n > meta.len() {
                return Err(Failure::Worker);
            }
            hash.update(&buf[..count]);
        }
        if n != meta.len() || <[u8; 32]>::from(hash.finalize()) != self.1 {
            return Err(Failure::Worker);
        }
        Ok(())
    }
}

pub(super) struct Permit(());
impl Permit {
    pub(super) fn acquire() -> Result<Self> {
        ACTIVE
            .fetch_update(Ordering::SeqCst, Ordering::SeqCst, |n| {
                (n < MAX_WORKERS).then_some(n + 1)
            })
            .map(|_| Self(()))
            .map_err(|_| Failure::Busy)
    }
}
impl Drop for Permit {
    fn drop(&mut self) {
        ACTIVE.fetch_sub(1, Ordering::SeqCst);
    }
}

pub(super) fn restrict() -> io::Result<()> {
    // Lowering RLIMIT_NOFILE does not close inherited handles. Before
    // reading the request allow only stdin/out/err and read_dir itself.
    let directory = if cfg!(target_os = "linux") {
        "/proc/self/fd"
    } else {
        "/dev/fd"
    };
    let mut fds = std::fs::read_dir(directory)?
        .take(5)
        .map(|e| e.map(|f| f.file_name()))
        .collect::<io::Result<Vec<_>>>()?;
    fds.sort();
    if fds != ["0", "1", "2", "3"] {
        return Err(io::ErrorKind::PermissionDenied.into());
    }
    for (key, cap) in [
        (Resource::Core, 0),
        (Resource::Fsize, 0),
        (Resource::Cpu, 8),
        (Resource::Nofile, 64),
        // Wasmtime reserves virtual guard space. This is an address-space
        // ceiling, independent of its per-store limit and guest page count.
        #[cfg(target_os = "linux")]
        (Resource::As, 16 << 30),
    ] {
        let old = process::getrlimit(key);
        let limit = Some(
            old.current
                .unwrap_or(cap)
                .min(old.maximum.unwrap_or(cap))
                .min(cap),
        );
        let new = Rlimit {
            current: limit,
            maximum: limit,
        };
        process::setrlimit(key, new)?;
        if process::getrlimit(key) != new {
            return Err(io::ErrorKind::Unsupported.into());
        }
    }
    Ok(())
}

pub(super) fn time_left(start: Instant) -> Result<()> {
    if start.elapsed() >= WALL {
        Err(Failure::Deadline)
    } else {
        Ok(())
    }
}

fn retry(start: Instant, mut action: impl FnMut() -> io::Result<usize>) -> Result<usize> {
    loop {
        time_left(start)?;
        match action() {
            Ok(n) => return Ok(n),
            Err(e) if e.kind() == io::ErrorKind::Interrupted => continue,
            Err(e) if e.kind() == io::ErrorKind::WouldBlock => {
                std::thread::sleep(Duration::from_millis(1))
            }
            Err(_) => return Err(Failure::Worker),
        }
    }
}

struct Running(Option<Child>);

impl Running {
    fn exited(&self) -> io::Result<bool> {
        let child = self.0.as_ref().ok_or(io::ErrorKind::InvalidInput)?;
        let flags = WaitIdOptions::EXITED | WaitIdOptions::NOHANG | WaitIdOptions::NOWAIT;
        loop {
            match process::waitid(process::WaitId::Pid(Pid::from_child(child)), flags) {
                Err(rustix::io::Errno::INTR) => continue,
                result => return Ok(result?.is_some()),
            }
        }
    }

    // Keep the group leader unreaped until after signalling. Never signal
    // an unrelated process if ownership of the child has been lost.
    fn finish(&mut self) -> io::Result<()> {
        let exited = self.exited()?;
        let mut child = self.0.take().ok_or(io::ErrorKind::InvalidInput)?;
        let killed = process::kill_process_group(Pid::from_child(&child), Signal::KILL);
        if !exited {
            let _ = child.kill();
        }
        let status = child.wait()?;
        match killed {
            Ok(()) | Err(rustix::io::Errno::SRCH) => {}
            // Darwin reports EPERM for a group containing only its zombie.
            #[cfg(target_os = "macos")]
            Err(rustix::io::Errno::PERM) if exited => {}
            Err(e) => return Err(e.into()),
        }
        if !exited || !status.success() {
            return Err(io::ErrorKind::InvalidData.into());
        }
        Ok(())
    }
}

impl Drop for Running {
    fn drop(&mut self) {
        if self.0.is_some() {
            let _ = self.finish();
        }
    }
}

// On Darwin a pipe can exist briefly before both close-on-exec
// flags are set. Coordinate *all* pilot starts in this process, including
// distinct Worker instances. An inherited descriptor must still fail restrict().
#[cfg(any(target_os = "macos", test))]
fn reserve_launch(
    lock: &std::sync::Mutex<()>,
    start: Instant,
) -> Result<std::sync::MutexGuard<'_, ()>> {
    use std::sync::TryLockError;
    loop {
        time_left(start)?;
        match lock.try_lock() {
            Ok(guard) => {
                time_left(start)?;
                return Ok(guard);
            }
            Err(TryLockError::WouldBlock) => std::thread::sleep(Duration::from_millis(1)),
            Err(TryLockError::Poisoned(_)) => return Err(Failure::Worker),
        }
    }
}

fn write_request(mut writer: impl Write, start: Instant, mut frame: &[u8]) -> Result<()> {
    while !frame.is_empty() {
        let n = retry(start, || writer.write(frame))?;
        if n == 0 {
            return Err(Failure::Worker);
        }
        frame = &frame[n..];
    }
    Ok(())
}

fn transport(mut command: Command, start: Instant, frame: &[u8]) -> Result<Vec<u8>> {
    command.process_group(0).stderr(Stdio::null());
    #[cfg(target_os = "macos")]
    let (mut reader, mut child) = {
        static LAUNCH: std::sync::Mutex<()> = std::sync::Mutex::new(());
        let launch = reserve_launch(&LAUNCH, start)?;
        // On Darwin a socket half-close can leave stdin waiting for EOF
        // after the last byte. Use separate pipes and close the only request
        // writer before reading the reply. Only the parent ends are nonblocking.
        let mut spawn = || -> io::Result<_> {
            let (input, writer) = io::pipe()?;
            let (reader, output) = io::pipe()?;
            rustix::io::ioctl_fionbio(&writer, true)?;
            rustix::io::ioctl_fionbio(&reader, true)?;
            let child = command.stdin(input).stdout(output).spawn()?;
            Ok((reader, writer, Running(Some(child))))
        };
        let launched = spawn();
        // Drop the parent's copies of both child ends under the launch lock.
        drop(command);
        drop(launch);
        let (reader, writer, child) = launched.map_err(|_| Failure::Worker)?;
        write_request(writer, start, frame)?;
        (reader, child)
    };
    #[cfg(not(target_os = "macos"))]
    let (mut reader, mut child) = {
        use std::{
            net::Shutdown,
            os::{fd::OwnedFd, unix::net::UnixStream},
        };

        time_left(start)?;
        let mut spawn = || -> io::Result<_> {
            let (socket, peer) = UnixStream::pair()?;
            socket.set_nonblocking(true)?;
            let child = command
                .stdin(OwnedFd::from(peer.try_clone()?))
                .stdout(OwnedFd::from(peer))
                .spawn()?;
            Ok((socket, Running(Some(child))))
        };
        let launched = spawn();
        drop(command);
        let (mut socket, child) = launched.map_err(|_| Failure::Worker)?;
        write_request(&mut socket, start, frame)?;
        socket
            .shutdown(Shutdown::Write)
            .map_err(|_| Failure::Worker)?;
        (socket, child)
    };
    let mut bytes = vec![0; MAX_REPLY + 1];
    let mut at = 0;
    loop {
        let n = retry(start, || reader.read(&mut bytes[at..]))?;
        if n == 0 {
            break;
        }
        at += n;
        if at > MAX_REPLY {
            return Err(Failure::Worker);
        }
    }
    bytes.truncate(at);
    while !child.exited().map_err(|_| Failure::Worker)? {
        time_left(start)?;
        std::thread::sleep(Duration::from_millis(1));
    }
    child.finish().map_err(|_| Failure::Worker)?;
    time_left(start)?;
    Ok(bytes)
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn worker_concurrency_is_bounded_and_recoverable() {
        let permits: Vec<_> = (0..MAX_WORKERS)
            .map(|_| Permit::acquire().expect("each free worker slot can be reserved"))
            .collect();
        assert!(matches!(Permit::acquire(), Err(Failure::Busy)));
        drop(permits);
        let _permit = Permit::acquire().expect("dropping permits restores capacity");
    }

    #[test]
    fn waiting_for_launch_uses_the_original_deadline() {
        let lock = std::sync::Mutex::new(());
        let first = reserve_launch(&lock, Instant::now()).expect("a free launch slot is available");
        std::thread::scope(|scope| {
            scope.spawn(|| {
                let late = Instant::now() - (WALL - Duration::from_millis(20));
                assert!(matches!(
                    reserve_launch(&lock, late),
                    Err(Failure::Deadline)
                ));
            });
        });
        drop(first);
        assert!(matches!(
            reserve_launch(&lock, Instant::now() - WALL),
            Err(Failure::Deadline)
        ));
        assert!(reserve_launch(&lock, Instant::now()).is_ok());
    }

    #[test]
    fn deadline_bounds_request_response_and_wait() {
        let late = || Instant::now() - (WALL - Duration::from_millis(200));
        for bytes in [vec![], vec![1; MAX_FRAME]] {
            let mut slow = Command::new("/bin/sleep");
            slow.arg("5");
            let start = Instant::now();
            assert_eq!(transport(slow, late(), &bytes), Err(Failure::Deadline));
            assert!(start.elapsed() < Duration::from_secs(4));
        }
        #[cfg(target_os = "macos")]
        {
            // Require pipes on both descriptors and consume a request larger
            // than the pipe buffer. wc replies only after it observes EOF.
            let mut count = Command::new("/bin/sh");
            count.args([
                "-c",
                "test -p /dev/fd/0 && test -p /dev/fd/1 && exec /usr/bin/wc -c",
            ]);
            let reply = transport(count, Instant::now(), &vec![1; MAX_FRAME])
                .expect("a full request ends before the reply");
            assert_eq!(
                std::str::from_utf8(&reply).expect("byte count").trim(),
                MAX_FRAME.to_string()
            );
        }
        let cat = || Command::new("/bin/cat");
        assert_eq!(
            transport(cat(), Instant::now(), &[7; MAX_REPLY])
                .expect("the reply limit is inclusive"),
            [7; MAX_REPLY]
        );
        assert_eq!(
            transport(cat(), Instant::now(), &[7; MAX_REPLY + 1]),
            Err(Failure::Worker)
        );
        assert_eq!(
            transport(Command::new("/usr/bin/false"), Instant::now(), &[]),
            Err(Failure::Worker)
        );
    }
}
