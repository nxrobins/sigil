//! One request from the trusted pilot supervisor. No command-line protocol.
#![forbid(unsafe_code)]

#[cfg(any(target_os = "linux", target_os = "macos"))]
fn main() -> std::process::ExitCode {
    use rustix::process::{self, Signal};
    use sigil_runtime::ephemeral::pilot::companion::worker_request;
    // If the supervisor disappears mid-call its private worker group may
    // outlive it. Also bound waits with no CPU consumption in that case.
    let armed = std::thread::Builder::new().spawn(|| {
        std::thread::sleep(std::time::Duration::from_secs(12));
        let _ = process::kill_process(process::getpid(), Signal::KILL);
    });
    if armed.is_ok() && std::env::args_os().count() == 1 && worker_request() {
        std::process::ExitCode::SUCCESS
    } else {
        std::process::ExitCode::FAILURE
    }
}

#[cfg(not(any(target_os = "linux", target_os = "macos")))]
fn main() -> std::process::ExitCode {
    std::process::ExitCode::FAILURE
}
