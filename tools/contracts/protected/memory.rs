//! Narrow, macOS-only boundary linked into the private worker binary.
//! No untrusted arguments or native pointers cross the Rust interface.
unsafe extern "C" {
    fn sigil_worker_memory() -> std::ffi::c_int;
}

/// Called once, at startup of a single-use, single-threaded worker.
/// Success requires the expected kernel footprint limit after re-exec.
pub fn enforce() -> bool {
    // SAFETY: memory.c takes no arguments, owns its stack buffers and
    // returns an integer. A successful initial exec never returns.
    unsafe { sigil_worker_memory() == 1 }
}
