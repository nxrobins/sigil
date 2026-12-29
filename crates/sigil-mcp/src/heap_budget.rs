//! The worker's heap budget: the process's global allocator counts the bytes it has handed out
//! and not taken back, and a worker refuses an allocation that would take the count past its
//! budget.
//!
//! Load-bearing constraint: this is the ONLY module in `sigil-mcp` allowed `unsafe` (the crate
//! root denies it everywhere else), because a `GlobalAlloc` cannot be written without it. Each
//! unsafe call forwards the caller's own pointer and layout to [`System`] unchanged, or borrows
//! the process's stderr descriptor for one write ([`write_marker`]); the counting around them is
//! safe code. A platform limit was not used instead: `setrlimit` needs `unsafe` or a
//! new dependency, `RLIMIT_AS` would refuse the multi-gigabyte address-space reservation wasmtime
//! makes for every tool it runs, macOS does not enforce it, and Windows has no such call. The
//! budget works the same on all three.
//!
//! What it counts: every allocation made through Rust's global allocator, in the bytes the
//! caller asked for. What it does not count: memory mapped directly (wasmtime's linear memories
//! and compiled code, which the ephemeral host bounds by its own store limits), thread stacks
//! (the request thread's is fixed in size), the allocator's own overhead, and what a C library
//! allocates for itself (Z3's heap in a solver build). The server process is never armed; only a
//! worker is, at start-up.
//!
//! Failure direction: an allocation past the budget is REFUSED (a null pointer), never granted,
//! and the first refusal writes [`LIMIT_MARKER`] to the worker's stderr. Rust's allocation-error
//! handler then aborts the worker, and the server reads the marker to name the limit (R823)
//! instead of reporting an unexplained abort (R824). A refusal the code recovers from
//! (`try_reserve`) leaves the marker without ending the worker; the server reads the marker only
//! when the worker ended abnormally.

use std::alloc::{GlobalAlloc, Layout, System};
use std::io::Write;
use std::sync::atomic::{AtomicBool, AtomicUsize, Ordering};

/// The marker's text, written once so the constant and the line agree.
macro_rules! marker {
    () => {
        "sigil-mcp worker: heap limit reached"
    };
}

/// The line a worker writes to stderr when it first refuses an allocation at its budget.
pub const LIMIT_MARKER: &str = marker!();

/// [`LIMIT_MARKER`] as a whole line of its own, whatever stderr held before it.
const LIMIT_LINE: &[u8] = concat!("\n", marker!(), "\n").as_bytes();

/// The budget in bytes. Unarmed (the server, and a worker before [`arm`]) it is `usize::MAX`,
/// which no count reaches.
static BUDGET: AtomicUsize = AtomicUsize::new(usize::MAX);

/// Bytes handed out and not yet taken back, counted from the process's first allocation.
static IN_USE: AtomicUsize = AtomicUsize::new(0);

/// Whether [`LIMIT_LINE`] has been written.
static REPORTED: AtomicBool = AtomicBool::new(false);

/// Hold this process to `bytes` of heap from now on. Allocations made before the call count
/// against it too.
pub fn arm(bytes: usize) {
    BUDGET.store(bytes, Ordering::SeqCst);
}

/// Count `bytes` as handed out, if the budget allows it.
fn take(bytes: usize) -> bool {
    let budget = BUDGET.load(Ordering::Relaxed);
    let granted = IN_USE
        .fetch_update(Ordering::Relaxed, Ordering::Relaxed, |in_use| {
            in_use.checked_add(bytes).filter(|total| *total <= budget)
        })
        .is_ok();
    if !granted && !REPORTED.swap(true, Ordering::Relaxed) {
        write_marker();
    }
    granted
}

/// Write [`LIMIT_LINE`] to stderr, from inside the allocator, without allocating.
///
/// Not through `std::io::stderr()`: taking its lock can allocate, and inside a refused
/// allocation that allocation is refused too. Measured (2026-11-12, debug build, a 64 KB source
/// of `;` at a 24 MiB budget): the first refusal was of 132 bytes, the stderr path then asked for
/// 64, and the worker aborted before the line was written, so the server reported an
/// unexplained abort (R824) for what was the heap limit. Writing to the descriptor directly
/// allocates nothing. A write that fails, or a platform with neither branch, leaves the abort
/// unexplained: still a refusal, under the other code.
fn write_marker() {
    #[cfg(unix)]
    {
        use std::os::fd::FromRawFd;
        // SAFETY: descriptor 2 is this process's stderr, which the server opens as a pipe for
        // every worker and nothing closes; `ManuallyDrop` keeps this borrowed `File` from
        // closing it.
        let mut stderr = std::mem::ManuallyDrop::new(unsafe { std::fs::File::from_raw_fd(2) });
        let _ = stderr.write_all(LIMIT_LINE);
    }
    #[cfg(windows)]
    {
        use std::os::windows::io::{AsRawHandle, FromRawHandle};
        let handle = std::io::stderr().as_raw_handle();
        if !handle.is_null() {
            // SAFETY: a non-null standard error handle is open for the life of the process
            // (the server gives every worker a pipe there); `ManuallyDrop` keeps this borrowed
            // `File` from closing it.
            let mut stderr =
                std::mem::ManuallyDrop::new(unsafe { std::fs::File::from_raw_handle(handle) });
            let _ = stderr.write_all(LIMIT_LINE);
        }
    }
}

/// Count `bytes` as taken back.
fn give_back(bytes: usize) {
    IN_USE.fetch_sub(bytes, Ordering::Relaxed);
}

/// The process's global allocator: [`System`], counted.
pub struct Counted;

// SAFETY: every method forwards to `System` with the exact arguments it was given, so `System`'s
// guarantees are the caller's; a refusal returns null, which `GlobalAlloc` permits.
unsafe impl GlobalAlloc for Counted {
    unsafe fn alloc(&self, layout: Layout) -> *mut u8 {
        if !take(layout.size()) {
            return std::ptr::null_mut();
        }
        // SAFETY: `layout` is the caller's, passed on unchanged under the same contract.
        let block = unsafe { System.alloc(layout) };
        if block.is_null() {
            give_back(layout.size());
        }
        block
    }

    unsafe fn alloc_zeroed(&self, layout: Layout) -> *mut u8 {
        if !take(layout.size()) {
            return std::ptr::null_mut();
        }
        // SAFETY: as in `alloc`.
        let block = unsafe { System.alloc_zeroed(layout) };
        if block.is_null() {
            give_back(layout.size());
        }
        block
    }

    unsafe fn dealloc(&self, block: *mut u8, layout: Layout) {
        // SAFETY: `block` came from this allocator, so from `System`, with this `layout`: the
        // caller's contract, passed on.
        unsafe { System.dealloc(block, layout) };
        give_back(layout.size());
    }

    unsafe fn realloc(&self, block: *mut u8, layout: Layout, new_size: usize) -> *mut u8 {
        let old_size = layout.size();
        if new_size > old_size && !take(new_size - old_size) {
            // The old block stays valid and the caller's, as `GlobalAlloc` requires of a failed
            // `realloc`.
            return std::ptr::null_mut();
        }
        // SAFETY: `block`, `layout` and `new_size` are the caller's, passed on unchanged.
        let moved = unsafe { System.realloc(block, layout, new_size) };
        if moved.is_null() {
            if new_size > old_size {
                give_back(new_size - old_size);
            }
        } else if new_size < old_size {
            give_back(old_size - new_size);
        }
        moved
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn the_marker_is_a_line_of_its_own() {
        let line = std::str::from_utf8(LIMIT_LINE).expect("the line is UTF-8");
        assert_eq!(line, format!("\n{LIMIT_MARKER}\n"));
    }
}
