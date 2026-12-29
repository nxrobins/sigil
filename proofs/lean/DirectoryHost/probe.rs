//! Invoke the extracted fs_list callback. Only the filesystem observations,
//! memory adapter and diagnostic sink are synthetic. No real directory I/O.
use sigil_runtime::{FsGrant, IoGrants};
use std::cell::RefCell;
use std::ffi::OsString;
use std::os::unix::ffi::OsStringExt;
use std::path::PathBuf;

struct EphemeralData {
    grants: IoGrants,
    bytes: Vec<u8>,
    exports: bool,
}
struct Caller<'a, T>(&'a T);
impl<'a, T> Caller<'a, T> {
    fn data(&self) -> &T {
        self.0
    }
}
mod wasmtime {
    pub struct Memory;
    pub struct Global;
    pub trait AsContext {
        fn memory(&self) -> &[u8];
    }
    impl AsContext for super::Caller<'_, super::EphemeralData> {
        fn memory(&self) -> &[u8] {
            &self.0.bytes
        }
    }
    impl Memory {
        pub fn data<'a>(&self, ctx: &'a impl AsContext) -> &'a [u8] {
            ctx.memory()
        }
    }
}
mod trace {
    pub fn shim_exit(name: &str, v: i64, n: u32) {
        assert_eq!((name, v, n), ("fs_list", -403, 0));
        super::update(|x| x.denied += 1);
    }
}
fn get_guest_memory_and_bump(
    caller: &mut Caller<'_, EphemeralData>,
) -> Result<(wasmtime::Memory, wasmtime::Global), ()> {
    caller
        .0
        .exports
        .then_some((wasmtime::Memory, wasmtime::Global))
        .ok_or(())
}

#[derive(Default)]
struct Record {
    case: usize,
    mode: usize,
    resolved: usize,
    attempted: usize,
    items: usize,
    eof: usize,
    failed: usize,
    drops: usize,
    denied: usize,
    copies: usize,
    data: Vec<u8>,
}
thread_local! { static LOG: RefCell<Record> = RefCell::default(); }
fn update<T>(f: impl FnOnce(&mut Record) -> T) -> T {
    LOG.with_borrow_mut(f)
}
fn names(case: usize) -> Vec<Vec<u8>> {
    match case {
        9 => vec![],
        10 => vec![vec![122], vec![255], vec![10]],
        11 => vec![],
        12 => vec![vec![122], vec![97], vec![115, 117, 98]],
        13 => vec![vec![90], vec![97], vec![65], vec![46, 97]],
        14 => vec![vec![255], vec![254], vec![239, 191, 189]],
        15 => vec![
            vec![241, 144, 128, 128],
            vec![128],
            vec![240, 144, 128, 128],
        ],
        16 => vec![vec![97, 10, 98]],
        17 => vec![vec![97], vec![98]],
        18 => vec![vec![10], vec![122, 10], vec![10, 97]],
        19 => vec![vec![195, 169], vec![101, 204, 129]],
        20 => vec![
            vec![192, 128],
            vec![193],
            vec![194, 127],
            vec![194, 128],
            vec![223, 191],
        ],
        21 => vec![
            vec![224, 159, 128],
            vec![224, 160, 128],
            vec![237, 160, 128],
            vec![237, 159, 191],
        ],
        22 => vec![
            vec![240, 143, 191, 191],
            vec![240, 144, 128, 128],
            vec![244, 143, 191, 191],
            vec![244, 144, 128, 128],
            vec![245, 140, 128, 128],
        ],
        23 => vec![
            vec![241, 128, 65],
            vec![242, 128, 128, 65],
            vec![237, 128],
            vec![230],
            vec![241, 128, 128],
        ],
        24 => vec![
            vec![46, 104],
            vec![32],
            vec![9],
            vec![13, 10],
            vec![92],
            vec![127],
        ],
        25 => vec![
            vec![34],
            vec![239, 187, 191],
            vec![226, 128, 168],
            vec![97, 13],
        ],
        26 => vec![vec![100], vec![100], vec![100]],
        27 => vec![vec![97, 97], vec![97], vec![97, 97, 97], vec![98]],
        28 => vec![
            vec![224, 160, 10],
            vec![244, 143, 191],
            vec![127, 128],
            vec![195, 169, 255],
        ],
        29 => vec![
            vec![254],
            vec![224, 160, 10],
            vec![241, 128, 128, 65],
            vec![10, 10],
            vec![194, 128],
            vec![46, 104],
            vec![239, 191, 189],
        ],
        30..=32 => {
            // Unique, short Unix names. The delimiters bring the total to
            // 5 MiB minus one, exactly 5 MiB and 5 MiB plus one.
            let mut names: Vec<Vec<u8>> = (0..20480)
                .map(|i| format!("{i:0255}").into_bytes())
                .collect();
            if case != 30 {
                if case == 31 {
                    names[0].pop();
                }
                names.push(vec![97]);
            }
            names
        }
        _ => unreachable!(),
    }
}
mod fixture {
    pub mod fs {
        use super::super::*;
        pub fn canonicalize(s: String) -> Result<PathBuf, ()> {
            assert_eq!(s, "q");
            let case = update(|x| {
                x.resolved += 1;
                x.case
            });
            (case != 6).then(|| PathBuf::from("/base/d")).ok_or(())
        }
        pub fn read(_: PathBuf) -> Result<Vec<u8>, ()> {
            panic!("unexpected file read")
        }
        pub struct Entry(OsString);
        impl Entry {
            pub fn file_name(&self) -> OsString {
                self.0.clone()
            }
        }
        pub struct Dir(std::vec::IntoIter<Vec<u8>>);
        impl Drop for Dir {
            fn drop(&mut self) {
                update(|x| x.drops += 1);
            }
        }
        impl Iterator for Dir {
            type Item = Result<Entry, ()>;
            fn next(&mut self) -> Option<Self::Item> {
                if let Some(b) = self.0.next() {
                    update(|x| x.items += 1);
                    return Some(Ok(Entry(OsString::from_vec(b))));
                }
                update(|x| {
                    assert_eq!(x.failed + x.eof, 0);
                    if matches!(x.case, 9 | 10) {
                        x.failed += 1;
                        Some(Err(()))
                    } else {
                        x.eof += 1;
                        None
                    }
                })
            }
        }
        pub fn read_dir(p: PathBuf) -> Result<Dir, ()> {
            assert_eq!(p, PathBuf::from("/base/d"));
            let case = update(|x| {
                x.attempted += 1;
                x.case
            });
            if case == 8 {
                return Err(());
            }
            Ok(Dir(names(case).into_iter()))
        }
    }
}
fn write_to_guest(
    _: &wasmtime::Memory,
    _: &wasmtime::Global,
    _: &mut Caller<'_, EphemeralData>,
    data: &[u8],
) -> Result<u32, ()> {
    update(|x| {
        x.copies += 1;
        x.data.extend_from_slice(data);
        (x.mode == 0 || (x.mode == 3 && data.is_empty()))
            .then_some(1)
            .ok_or(())
    })
}
mod extracted {
    use super::fixture as std;
    use super::*;
    include!("directory.rs");
}
fn main() {
    for case in 0..=32 {
        for mode in 0..4 {
            update(|x| {
                *x = Record {
                    case,
                    mode,
                    ..Default::default()
                }
            });
            let mut grants = IoGrants::default();
            for root in [
                "/bas",
                if case == 7 { "/base/deeper" } else { "/base" },
                if case == 7 { "/other" } else { "/base/d" },
            ] {
                grants.fs.push(FsGrant { root: root.into() });
            }
            let caller = EphemeralData {
                grants,
                bytes: vec![if case == 5 { 255 } else { 113 }],
                exports: case != 0,
            };
            let (p, n) = match case {
                1 => (-1, 65537),
                2 => (0, -1),
                3 => (0, 65537),
                4 => (1, 1),
                _ => (0, 1),
            };
            let v = extracted::callback(Caller(&caller), p, n);
            update(|x| {
                let mut row = vec![case as i64, mode as i64, v];
                row.extend(
                    [
                        x.resolved,
                        x.attempted,
                        x.items,
                        x.eof,
                        x.failed,
                        x.drops,
                        x.denied,
                        x.copies,
                        x.data.len(),
                    ]
                    .map(|n| n as i64),
                );
                if case < 30 {
                    row.extend(x.data.iter().copied().map(i64::from));
                } else if case != 32 {
                    let mut expected = names(case);
                    expected.sort();
                    assert_eq!(x.data, expected.join(&10u8));
                }
                println!("{row:?}");
            });
        }
    }
}
