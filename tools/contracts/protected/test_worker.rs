//! Deliberately faulty peer for disposable end-to-end supervisor controls.
//! No compiler, guest, secrets, or release build dependency.
#![forbid(unsafe_code)]
use sha2::{Digest, Sha256};
use std::io::{Read, Write};
fn main() {
    let mut raw = Vec::new();
    std::io::stdin()
        .take(256 * 1024 + 1)
        .read_to_end(&mut raw)
        .unwrap();
    let frame: serde_json::Value = serde_json::from_slice(&raw[8..]).unwrap();
    let mut result = b"SIGIL-Q\x01".to_vec();
    result.extend(Sha256::digest(&raw));
    if !frame["call"].is_null() {
        // D1 with one nonzero byte should return that byte and charge 1.
        let byte = frame["call"][0][0].as_u64().unwrap() as u8;
        match byte {
            1 => return,
            2 => result[8] ^= 1,
            3 | 4 => (),
            _ => panic!(),
        }
        result.extend((if byte == 3 { 2u64 } else { 1u64 }).to_be_bytes());
        result.extend(1u32.to_be_bytes());
        result.push(if byte == 4 { 5 } else { byte });
    }
    std::io::stdout().write_all(&result).unwrap();
}
