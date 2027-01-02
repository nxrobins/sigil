//! Serial loopback service. One bounded raw POST per connection.

use super::{
    AssumptionsUnmet, INPUT, IoGrants, Path, Rejected, Required, Result, Route, ToolResult,
    Unsupported, io, number,
};
use std::{
    collections::BTreeSet,
    io::{Read, Write},
    net::{SocketAddr, TcpListener, TcpStream},
    time::{Duration, Instant},
};

const HEADER: usize = 8192;
const TIMEOUT: Duration = Duration::from_secs(5);

fn length(raw: &[u8]) -> Result<usize> {
    if !raw.is_ascii() || raw.len() + 4 > HEADER {
        return Err(Rejected);
    }
    let mut lines = std::str::from_utf8(raw)
        .map_err(|_| Rejected)?
        .split("\r\n");
    if lines.next() != Some("POST /contract HTTP/1.1") {
        return Err(Rejected);
    }
    let mut names = BTreeSet::new();
    let mut count = None;
    for line in lines {
        let (name, value) = line.split_once(':').ok_or(Rejected)?;
        let key = name.to_ascii_lowercase();
        if !names.insert(key.clone()) || value.bytes().any(|b| b.is_ascii_control()) {
            return Err(Rejected);
        }
        let value = value.trim();
        match key.as_str() {
            "content-length" => {
                let n = number(value)?;
                if n > INPUT as u64 {
                    return Err(Rejected);
                }
                count = Some(n as usize);
            }
            "host" if !value.is_empty() => (),
            "connection" if value.eq_ignore_ascii_case("close") => (),
            "content-type" if value.eq_ignore_ascii_case("application/octet-stream") => (),
            "user-agent" | "accept" => (),
            _ => return Err(Rejected),
        }
    }
    if !names.contains("host") {
        return Err(Rejected);
    }
    count.ok_or(Rejected)
}

fn remaining(start: Instant) -> Result<Duration> {
    TIMEOUT
        .checked_sub(start.elapsed())
        .filter(|v| !v.is_zero())
        .ok_or(Rejected)
}

// The read deadline spans both headers and body. A slow peer cannot reset
// it by sending another byte. Reject any pipelined data already received.
fn request(mut read: impl FnMut(&mut [u8], Duration) -> io::Result<usize>) -> Result<Vec<u8>> {
    let start = Instant::now();
    let mut data = [0u8; HEADER + INPUT + 1];
    let mut size = 0;
    let mut body = None;
    loop {
        let n = read(&mut data[size..], remaining(start)?).map_err(|_| Rejected)?;
        if n == 0 {
            return Err(Rejected);
        }
        let scan = size.saturating_sub(3);
        size += n;
        if body.is_none() {
            if let Some(offset) = data[scan..size]
                .windows(4)
                .position(|part| part == b"\r\n\r\n")
            {
                let end = scan + offset;
                body = Some((end + 4, length(&data[..end])?));
            } else if size >= HEADER {
                return Err(Rejected);
            }
        }
        if let Some((at, count)) = body {
            if size > at + count {
                return Err(Rejected);
            }
            if size == at + count {
                remaining(start)?;
                return Ok(data[at..size].to_vec());
            }
        }
    }
}

fn reply(stream: &mut TcpStream, result: Result<ToolResult>) -> Result<()> {
    let start = Instant::now();
    let bytes = match result {
        Ok(tool) => {
            let mut response = format!(
                "HTTP/1.1 200 OK\r\nContent-Type: application/octet-stream\r\nContent-Length: {}\r\nX-Sigil-Fuel-Consumed: {}\r\nConnection: close\r\n\r\n",
                tool.output.len(), tool.fuel_consumed).into_bytes();
            response.extend(tool.output);
            response
        }
        Err(_) => {
            b"HTTP/1.1 400 Bad Request\r\nContent-Length: 9\r\nConnection: close\r\n\r\nrejected\n"
                .to_vec()
        }
    };
    let mut rest = bytes.as_slice();
    while !rest.is_empty() {
        stream
            .set_write_timeout(Some(remaining(start)?))
            .map_err(|_| Rejected)?;
        let n = stream.write(rest).map_err(|_| Rejected)?;
        if n == 0 {
            return Err(Rejected);
        }
        rest = &rest[n..];
    }
    Ok(())
}

pub(super) fn serve(config: &Path, address: SocketAddr, fuel: u64) -> Result<()> {
    if !address.ip().is_loopback() || fuel == 0 {
        return Err(Unsupported);
    }
    let owner = Required::open(config, Route::Serve(fuel))?;
    let listener = TcpListener::bind(address).map_err(|_| AssumptionsUnmet)?;
    let bound = listener.local_addr().map_err(|_| AssumptionsUnmet)?;
    {
        let mut out = io::stdout().lock();
        writeln!(out, "LISTEN {bound}")
            .and_then(|_| out.flush())
            .map_err(|_| AssumptionsUnmet)?;
    }
    loop {
        let (mut stream, remote) = listener.accept().map_err(|_| AssumptionsUnmet)?;
        if !remote.ip().is_loopback() {
            continue;
        }
        let result = request(|bytes, timeout| {
            stream.set_read_timeout(Some(timeout))?;
            stream.read(bytes)
        })
        .and_then(|bytes| owner.calls().execute(None, &bytes, fuel, &IoGrants::none()));
        // Close on write errors, with no replay of the invocation.
        let _ = reply(&mut stream, result);
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn bounded_streaming_body() {
        let mut full =
            b"POST /contract HTTP/1.1\r\nHost: localhost\r\nContent-Length: 3\r\n\r\n".to_vec();
        full.extend([0, 255, 1]);
        for width in 1..=full.len() {
            let mut data = full.as_slice();
            let result = request(|output, timeout| {
                assert!(timeout > Duration::ZERO && timeout <= TIMEOUT);
                data.read(&mut output[..width])
            });
            assert_eq!(result.unwrap(), [0, 255, 1]);
        }
        let mut short = &full[..full.len() - 1];
        assert!(request(|dest, _| short.read(dest)).is_err());
        full.extend_from_within(..);
        let mut pipeline = full.as_slice();
        assert!(request(|dest, _| pipeline.read(dest)).is_err());
        assert!(request(|_, _| Err(io::ErrorKind::TimedOut.into())).is_err());
        assert!(remaining(Instant::now() - TIMEOUT).is_err());
    }

    #[test]
    fn exact_raw_post_only() {
        let good = "POST /contract HTTP/1.1\r\nHost: localhost\r\nContent-Length: 4096";
        assert_eq!(length(good.as_bytes()).unwrap(), INPUT);
        for invalid in [
            good.replace("4096", "4097"),
            good.replace("4096", "+1"),
            good.replace("POST", "GET"),
            good.replace("/contract", "/pilot"),
            good.replace("/contract", "/contract?fuel=10"),
            good.replace("Host: localhost\r\n", ""),
            good.replace("Content-Length", "Content-Length "),
            format!("{good}\r\ncontent-length: 4096"),
            format!("{good}\r\nConnection: keep-alive"),
            format!("{good}\r\nTransfer-Encoding: chunked"),
            format!("{good}\r\nX-Grant: alice"),
            format!("{good}\r\nAccept: {}", "x".repeat(HEADER)),
        ] {
            assert!(length(invalid.as_bytes()).is_err());
        }
    }
}
