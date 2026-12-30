//! Probe only the pinned get guest, one synthetic regular file and
//! per-call budgets at or below the ordinary 16 MiB memory limit.
use sha2::{Digest, Sha256};
use sigil_runtime::{IoGrants, KvGrant, ToolError, execute_ephemeral_with_memory_budget};
use std::{fs, path::Path};

fn main() {
    let guest = &include_bytes!("kv.bin")[901..1181];
    let name = format!("{:x}.kv", Sha256::digest([0u8, 0]));
    let root = fs::canonicalize(".").unwrap();
    let grants = IoGrants {
        kv: vec![KvGrant {
            namespace: "db".into(),
            root: root.clone(),
        }],
        ..Default::default()
    };
    assert!(fs::read_dir(&root).unwrap().next().is_none());
    let file = Path::new(&name);
    for size in [
        0, 1, 64508, 64509, 65536, 130044, 130045, 196608, 5242880, 5242881,
    ] {
        let data = (0..size).map(|j| (j % 251) as u8).collect::<Vec<_>>();
        fs::write(file, &data).unwrap();
        for limit in [65536, 65537, 131071, 131072, 196608, 5243908, 5308416] {
            let res = execute_ephemeral_with_memory_budget(guest, b"db\0\0", 128, limit, &grants);
            let code = match res {
                Ok(out) => {
                    assert_eq!(out.fuel_consumed, 0);
                    assert_eq!(out.output, data);
                    0
                }
                Err(ToolError::Trapped { message }) => match message.as_str() {
                    "required host profile differs from installed profile" => 1,
                    "tool returned error (500)" => -500,
                    "tool returned error (413)" => -413,
                    _ => panic!("unexpected get failure {message:?}"),
                },
                _ => panic!("unexpected guest outcome"),
            };
            println!("[{size},{limit},{code}]");
        }
        assert_eq!(fs::read(file).unwrap(), data);
        assert_eq!(fs::read_dir(&root).unwrap().count(), 1);
    }
}
