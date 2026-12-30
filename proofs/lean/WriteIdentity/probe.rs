//! Synthetic offline observations for one pinned Unix guest in a new
//! private work directory. No caller-supplied names, images or grants.
use sigil_runtime::{FsGrant, FsWriteGrant, IoGrants, ToolError, execute_ephemeral};
use std::{env, fs, os::unix::fs::MetadataExt, path::Path};

fn identity(path: &str) -> (u64, u64) {
    let meta = fs::symlink_metadata(path).unwrap();
    assert!(meta.is_dir() || (meta.is_file() && meta.nlink() == 1));
    (meta.dev(), meta.ino())
}

fn observe(n: usize, grant: usize, old: bool, body: &[u8]) {
    let home = env::current_dir().unwrap();
    let name = format!("case-{n}-{grant}-{old}-{}", body.len());
    fs::create_dir(&name).unwrap();
    env::set_current_dir(&name).unwrap();
    for dir in ["out", "out2", "out/a", "out/fold"] {
        fs::create_dir(dir).unwrap();
    }
    let (wire, target) = [
        ("out/data", "out/data"),
        ("out//dat", "out/dat"),
        ("out/dat/", "out/dat"),
        ("out/da/.", "out/da"),
        ("out/éé", "out/éé"),
        ("out/fold", "out/data"),
        ("nil/data", "out/data"),
        ("out/a/..", "out/data"),
        ("filename", "out/data"),
    ][n];
    assert_eq!(wire.len(), 8);
    let parent = fs::canonicalize("out").unwrap();
    let exact = parent.join("data");
    let sibling = fs::canonicalize("out2").unwrap();
    let reads = if grant == 1 || grant == 5 {
        vec![FsGrant {
            root: parent.clone(),
        }]
    } else {
        vec![]
    };
    let roots = match grant {
        0 | 1 => vec![],
        2 => vec![sibling],
        3 => vec![parent],
        4 => vec![exact],
        5 => vec![sibling, exact, parent],
        _ => unreachable!(),
    };
    let grants = IoGrants {
        fs: reads,
        fs_write: roots
            .into_iter()
            .map(|root| FsWriteGrant { root })
            .collect(),
        ..Default::default()
    };
    fs::write("out2/dat", b"sentinel").unwrap();
    let dirs = ["out", "out2", "out/fold", "out/a", "out2/dat"];
    let ids = dirs.map(identity);
    if old {
        fs::write(target, [17, 34, 200, 42]).unwrap();
    }
    let before = old.then(|| identity(target));
    let guest = &include_bytes!("images.bin")[297..579];
    let code = match execute_ephemeral(guest, &[wire.as_bytes(), body].concat(), 128, &grants) {
        Ok(r) => {
            assert!(r.output.is_empty());
            assert_eq!(r.fuel_consumed, 0);
            0
        }
        Err(ToolError::Trapped { message }) => match message.as_str() {
            "tool returned error (400)" => -400,
            "tool returned error (403)" => -403,
            "tool returned error (404)" => -404,
            "tool returned error (500)" => -500,
            _ => panic!("unexpected trap {message:?}"),
        },
        _ => panic!("unexpected result"),
    };
    assert_eq!(dirs.map(identity), ids);
    assert_eq!(fs::read("out2/dat").unwrap(), b"sentinel");
    assert!(
        !Path::new("nil").try_exists().unwrap() && !Path::new("filename").try_exists().unwrap()
    );
    let present = Path::new(target).try_exists().unwrap();
    assert_eq!(present, old || code == 0);
    assert_eq!(
        fs::read_dir("out").unwrap().count(),
        2 + usize::from(present)
    );
    assert_eq!(fs::read_dir("out2").unwrap().count(), 1);
    assert_eq!(fs::read_dir(".").unwrap().count(), 2);
    let saved = if present {
        let after = identity(target);
        if let Some(start) = before {
            assert_eq!(after, start);
        }
        assert!(!ids.contains(&after));
        format!("{:?}", fs::read(target).unwrap())
    } else {
        "null".to_owned()
    };
    println!(
        "{}",
        format!("[{n},{grant},{old},{body:?},{code},{saved}]").replace(' ', "")
    );
    env::set_current_dir(home).unwrap();
}

fn main() {
    for n in 0..9 {
        for grant in 0..6 {
            for old in [false, true] {
                for body in [&[][..], &[0], &[255, 0, 13, 10, 65]] {
                    observe(n, grant, old, body);
                }
            }
        }
    }
}
