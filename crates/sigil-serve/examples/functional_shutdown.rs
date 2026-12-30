//! Local test of connections held over explicit and implicit withdrawal.
#![forbid(unsafe_code)]
#[cfg(any(target_os = "macos", target_os = "linux"))]
fn main() {
    use sigil_serve::http::start_required;
    use std::{
        io::{Read, Write},
        net::TcpStream,
        path::Path,
        time::Duration,
    };
    let args = std::env::args().skip(1).collect::<Vec<_>>();
    assert_eq!(args.len(), 3);
    let open = |i: usize| {
        start_required(Path::new(&args[i]), "127.0.0.1:0".parse().unwrap(), 100).unwrap()
    };
    let mut listener = open(0);
    let mut pending = Vec::new();
    for i in 0..2 {
        let connect = || {
            let mut s = TcpStream::connect(listener.tcp_addr()).unwrap();
            s.set_read_timeout(Some(Duration::from_secs(15))).unwrap();
            s.write_all(b"POST /pilot HTTP/1.1\r\nHost: localhost\r\nContent-Length: 3\r\n\r\na")
                .unwrap();
            s
        };
        let idle = connect();
        // A later accepted connection completes before the idle one.
        let mut live = connect();
        live.write_all(b"\nb").unwrap();
        let mut reply = Vec::new();
        live.read_to_end(&mut reply).unwrap();
        assert!(reply.starts_with(b"HTTP/1.1 200 ") && reply.ends_with(b"\r\n\r\na\n"));
        if i == 0 {
            listener.shutdown()
        } else {
            drop(listener)
        }
        listener = open(i + 1);
        pending.push(idle);
    }
    for mut s in pending {
        s.write_all(b"\nb").unwrap();
        let mut reply = Vec::new();
        s.read_to_end(&mut reply).unwrap();
        assert!(reply.starts_with(b"HTTP/1.1 500 ") && reply.ends_with(b"\r\n\r\nrejected\n"));
    }
    listener.shutdown();
    println!("retired both pending HTTP requests");
}

#[cfg(not(any(target_os = "macos", target_os = "linux")))]
fn main() {
    std::process::exit(1)
}
