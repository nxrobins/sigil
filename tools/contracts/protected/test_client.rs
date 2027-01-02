//! External consumer of the public library. No privileged access to its internals.
#![forbid(unsafe_code)]
use sigil_protected::{Required, Route};
use sigil_runtime::{IoGrants, Z3Grant};
fn main() {
    let path = std::env::args_os().nth(1).unwrap();
    let path = std::path::Path::new(&path);
    let source = include_str!("../guest/qualification/D1.source");
    let owner = Required::open(path, Route::Library).unwrap();
    let handle = owner.calls().clone();
    let call = |text, grants| handle.execute(text, b"\0AB", 2, grants);
    let none = IoGrants::none();
    let mut grant = IoGrants::none();
    grant.z3.push(Z3Grant::Solve);
    assert!(Required::open(path, Route::Library).is_err());
    assert!(call(None, &none).is_err());
    assert!(call(Some(""), &none).is_err());
    assert!(call(Some(source), &grant).is_err());
    let r = call(Some(source), &none).unwrap();
    assert_eq!((r.output.as_slice(), r.fuel_consumed), (&b"AB"[..], 2));
    drop(owner);
    assert!(call(Some(source), &none).is_err());
    assert!(Required::open(path, Route::Library).is_err());
}
