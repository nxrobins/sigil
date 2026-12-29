//! Compare the provider model to SIGIL grants, Rust reads and the public CSV guest.
//! All filesystem activity is confined to fresh synthetic fixtures.
use sigil_runtime::{FsGrant, IoGrants, ToolError, execute_ephemeral};
use std::fs;
use std::io::{self, Read};
use std::os::unix::ffi::OsStrExt;
use std::os::unix::fs::MetadataExt;
use std::path::PathBuf;

fn roots(input: &[PathBuf]) -> IoGrants {
    IoGrants {
        fs: input.iter().cloned().map(|root| FsGrant { root }).collect(),
        ..Default::default()
    }
}

fn grants() {
    // Lexical only. The component data includes non-UTF-8 bytes.
    let parts: &[&[u8]] = &[b"a", b"aa", b"b", &[255], b".a"];
    let top = PathBuf::from("/");
    let mut paths = vec![top.clone()];
    for x in parts {
        paths.push(top.join(std::ffi::OsStr::from_bytes(x)));
    }
    for x in parts {
        for y in parts {
            paths.push(
                top.join(std::ffi::OsStr::from_bytes(x))
                    .join(std::ffi::OsStr::from_bytes(y)),
            );
        }
    }
    for p in &paths {
        for x in &paths {
            for y in &paths {
                let admitted = roots(&[x.clone(), y.clone()]).fs_read_allowed(p);
                let first = if !admitted {
                    0
                } else if roots(std::slice::from_ref(x)).fs_read_allowed(p) {
                    1
                } else {
                    2
                };
                assert_eq!(admitted, p.starts_with(x) || p.starts_with(y));
                println!("[0,{first}]");
            }
        }
    }
}

struct Script {
    digits: Vec<u8>,
    calls: usize,
    ok: bool,
}

impl Read for Script {
    fn read(&mut self, b: &mut [u8]) -> io::Result<usize> {
        let i = self.calls;
        self.calls += 1;
        if i == self.digits.len() {
            assert!(!b.is_empty());
            if self.ok {
                return Ok(0);
            }
            return Err(io::ErrorKind::Other.into());
        }
        // The logical capacity is eight bytes. No scripted response
        // depends on the library's specific internal buffer size.
        assert!(b.len() >= 8);
        let data: &[u8] = match self.digits[i] {
            0 => b"A",
            1 => &[10, 0],
            2 => &[13, 255, 44],
            3 => return Err(io::ErrorKind::Interrupted.into()),
            _ => unreachable!(),
        };
        b[..data.len()].copy_from_slice(data);
        Ok(data.len())
    }
}

fn scripted() {
    for n in 0..=5 {
        for bits in 0..4_u32.pow(n) {
            for ok in [false, true] {
                let digits = (0..n)
                    .rev()
                    .map(|i| ((bits >> (2 * i)) & 3) as u8)
                    .collect();
                let mut fixture = Script {
                    digits,
                    calls: 0,
                    ok,
                };
                let mut bytes = Vec::with_capacity(64);
                let result = fixture.read_to_end(&mut bytes);
                match result {
                    Ok(got) => {
                        assert!(ok);
                        assert_eq!(got, bytes.len());
                    }
                    Err(e) => {
                        assert!(!ok);
                        assert_eq!(e.kind(), io::ErrorKind::Other);
                    }
                }
                assert_eq!(fixture.calls, n as usize + 1);
                print!("[1,{},{}", u8::from(ok), fixture.calls);
                for x in bytes {
                    print!(",{x}");
                }
                println!("]");
            }
        }
    }
}

fn trial() {
    let images = include_bytes!("images.bin");
    assert_eq!(images.len(), 1546);
    let guest = &images[297..773];
    fs::create_dir("a").unwrap();
    fs::create_dir("aa").unwrap();
    fs::write("a/b", b"").unwrap();
    let base = fs::canonicalize("a").unwrap();
    let file = fs::canonicalize("a/b").unwrap();
    let other = fs::canonicalize("aa").unwrap();
    for group in [
        vec![base.clone()],
        vec![other.clone()],
        vec![file.clone()],
        vec![other, base],
    ] {
        let grants = roots(&group);
        for name in ["a/b", "a/./b", "a//b", "a/missing"] {
            for xs in [
                &[][..],
                &[10],
                &[13],
                b"a,b\nx\n",
                &[0, 44, 13, 255],
                &[255, 0],
                &[1, 2, 3],
            ] {
                fs::write("a/b", xs).unwrap();
                if let Ok(resolved) = fs::canonicalize(name) {
                    assert_eq!(resolved, file);
                    if grants.fs_read_allowed(&resolved) {
                        let before = fs::metadata(&resolved).unwrap();
                        let mut handle = fs::File::open(&resolved).unwrap();
                        let at_open = handle.metadata().unwrap();
                        assert_eq!((before.dev(), before.ino()), (at_open.dev(), at_open.ino()));
                        let mut copy = Vec::new();
                        handle.read_to_end(&mut copy).unwrap();
                        assert_eq!(copy, xs);
                        assert_eq!(fs::read(&resolved).unwrap(), xs);
                    }
                } else {
                    assert_eq!(name, "a/missing");
                }
                let n = xs.len() as u64;
                for budget in [0, n, n + 1, 10] {
                    match execute_ephemeral(guest, name.as_bytes(), budget, &grants) {
                        Ok(result) => {
                            print!("[2,0,{}", result.fuel_consumed);
                            for x in result.output {
                                print!(",{x}");
                            }
                            println!("]");
                        }
                        Err(ToolError::FuelExhausted { consumed }) => {
                            println!("[2,801,{consumed}]")
                        }
                        Err(ToolError::Trapped { message }) => {
                            let status = match message.as_str() {
                                "tool returned error (403)" => -403,
                                "tool returned error (404)" => -404,
                                _ => panic!("unexpected error {message}"),
                            };
                            // The public API omits fuel on a trapped reply.
                            println!("[2,{status},0]");
                        }
                        _ => panic!("missing entry"),
                    }
                }
            }
        }
    }
}

fn main() {
    grants();
    scripted();
    trial();
}
