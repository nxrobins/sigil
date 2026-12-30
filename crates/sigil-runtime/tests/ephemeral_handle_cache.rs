//! Regression cases for per-instance export-handle caching. Public API only:
//! live heap changes, startup, traps, limits and distinct/concurrent Stores.
use sigil_runtime::{IoGrants, execute_ephemeral};

fn check(wat: &str, words: &[u64], fuel: u64) {
    let result = execute_ephemeral(wat.as_bytes(), b"", 100, &IoGrants::none()).unwrap();
    let expected: Vec<u8> = words.iter().flat_map(|n| n.to_le_bytes()).collect();
    assert_eq!(result.output, expected);
    assert_eq!(result.fuel_consumed, fuel);
}
fn rejects(wat: &str, message: &str) {
    let error = execute_ephemeral(wat.as_bytes(), b"", 100, &IoGrants::none()).unwrap_err();
    assert!(error.to_string().contains(message), "{error}");
}

const ALLOCATION_GROWTH: &str = r#"(module (import "sigil" "alloc" (func $alloc (param i32) (result i32))) (import "sigil" "fuel_decrement" (func $fuel (param i32))) (memory (export "memory") 1) (global $heap (export "BUMP_PTR") (mut i32) (i32.const 1024))  (func (export "tool_main") (param i64 i64) (result i64) i32.const 1 call $fuel i32.const 16 i32.const 1 call $alloc i64.extend_i32_u i64.store i32.const 24 i32.const 70000 call $alloc i64.extend_i32_u i64.store i32.const 32 i32.const 3 call $alloc i64.extend_i32_u i64.store i32.const 40 global.get $heap i64.extend_i32_u i64.store i32.const 48 memory.size i64.extend_i32_u i64.store  i64.const 68719476776))"#;
#[test]
fn allocation_growth() {
    check(ALLOCATION_GROWTH, &[1024, 1025, 71025, 71028, 2], 1);
}

const GUEST_REWINDS_BUMP: &str = r#"(module (import "sigil" "alloc" (func $alloc (param i32) (result i32))) (import "sigil" "fuel_decrement" (func $fuel (param i32))) (memory (export "memory") 1) (global $heap (export "BUMP_PTR") (mut i32) (i32.const 1024))  (func (export "tool_main") (param i64 i64) (result i64) i32.const 1 call $fuel i32.const 16 i32.const 16 call $alloc i64.extend_i32_u i64.store i32.const 1024 global.set $heap i32.const 24 i32.const 8 call $alloc i64.extend_i32_u i64.store i32.const 32 global.get $heap i64.extend_i32_u i64.store  i64.const 68719476760))"#;
#[test]
fn guest_rewinds_bump() {
    check(GUEST_REWINDS_BUMP, &[1024, 1024, 1032], 1);
}

const GUEST_GROWS_MEMORY: &str = r#"(module (import "sigil" "alloc" (func $alloc (param i32) (result i32))) (import "sigil" "fuel_decrement" (func $fuel (param i32))) (memory (export "memory") 1) (global $heap (export "BUMP_PTR") (mut i32) (i32.const 1024))  (func (export "tool_main") (param i64 i64) (result i64) i32.const 1 call $fuel i32.const 1 call $alloc drop i32.const 16 i32.const 1 memory.grow i64.extend_i32_u i64.store i32.const 131064 global.set $heap i32.const 24 i32.const 32 call $alloc i64.extend_i32_u i64.store i32.const 32 global.get $heap i64.extend_i32_u i64.store i32.const 40 memory.size i64.extend_i32_u i64.store  i64.const 68719476768))"#;
#[test]
fn guest_grows_memory() {
    check(GUEST_GROWS_MEMORY, &[1, 131064, 131096, 3], 1);
}

const ALLOCATION_DURING_START: &str = r#"(module (import "sigil" "alloc" (func $alloc (param i32) (result i32))) (import "sigil" "fuel_decrement" (func $fuel (param i32))) (memory (export "memory") 1) (global $heap (export "BUMP_PTR") (mut i32) (i32.const 1024)) (func $start i32.const 2 call $fuel i32.const 16 call $alloc drop) (start $start) (func (export "tool_main") (param i64 i64) (result i64) i32.const 1 call $fuel i32.const 16 i32.const 8 call $alloc i64.extend_i32_u i64.store i32.const 24 global.get $heap i64.extend_i32_u i64.store  i64.const 68719476752))"#;
#[test]
fn allocation_during_start() {
    check(ALLOCATION_DURING_START, &[1040, 1048], 3);
}

const INSTANCE_BASE_2048: &str = r#"(module (import "sigil" "alloc" (func $alloc (param i32) (result i32))) (import "sigil" "fuel_decrement" (func $fuel (param i32))) (memory (export "memory") 1) (global $heap (export "BUMP_PTR") (mut i32) (i32.const 2048))  (func (export "tool_main") (param i64 i64) (result i64) i32.const 1 call $fuel i32.const 16 i32.const 8 call $alloc i64.extend_i32_u i64.store i32.const 24 global.get $heap i64.extend_i32_u i64.store  i64.const 68719476752))"#;
#[test]
fn instance_base_2048() {
    check(INSTANCE_BASE_2048, &[2048, 2056], 1);
}

const INSTANCE_BASE_4096: &str = r#"(module (import "sigil" "alloc" (func $alloc (param i32) (result i32))) (import "sigil" "fuel_decrement" (func $fuel (param i32))) (memory (export "memory") 1) (global $heap (export "BUMP_PTR") (mut i32) (i32.const 4096))  (func (export "tool_main") (param i64 i64) (result i64) i32.const 1 call $fuel i32.const 16 i32.const 8 call $alloc i64.extend_i32_u i64.store i32.const 24 global.get $heap i64.extend_i32_u i64.store  i64.const 68719476752))"#;
#[test]
fn instance_base_4096() {
    check(INSTANCE_BASE_4096, &[4096, 4104], 1);
}

const TRAP_AFTER_CACHE_FILL: &str = r#"(module (import "sigil" "alloc" (func $alloc (param i32) (result i32))) (import "sigil" "fuel_decrement" (func $fuel (param i32))) (memory (export "memory") 1) (global $heap (export "BUMP_PTR") (mut i32) (i32.const 1024))  (func (export "tool_main") (param i64 i64) (result i64) i32.const 1 call $fuel i32.const 8 call $alloc drop unreachable i64.const 68719476736))"#;
#[test]
fn trap_after_cache_fill() {
    rejects(TRAP_AFTER_CACHE_FILL, "unreachable");
}

const NEGATIVE_ALLOCATION: &str = r#"(module (import "sigil" "alloc" (func $alloc (param i32) (result i32))) (import "sigil" "fuel_decrement" (func $fuel (param i32))) (memory (export "memory") 1) (global $heap (export "BUMP_PTR") (mut i32) (i32.const 1024))  (func (export "tool_main") (param i64 i64) (result i64) i32.const 1 call $fuel i32.const 8 call $alloc drop i32.const -1 call $alloc drop i64.const 68719476736))"#;
#[test]
fn negative_allocation() {
    rejects(NEGATIVE_ALLOCATION, "non-negative");
}

const ALLOCATION_OVERFLOW: &str = r#"(module (import "sigil" "alloc" (func $alloc (param i32) (result i32))) (import "sigil" "fuel_decrement" (func $fuel (param i32))) (memory (export "memory") 1) (global $heap (export "BUMP_PTR") (mut i32) (i32.const 1024))  (func (export "tool_main") (param i64 i64) (result i64) i32.const 1 call $fuel i32.const 8 call $alloc drop i32.const -8 global.set $heap i32.const 16 call $alloc drop i64.const 68719476736))"#;
#[test]
fn allocation_overflow() {
    rejects(ALLOCATION_OVERFLOW, "overflow");
}

const EXACT_MEMORY_LIMIT: &str = r#"(module (import "sigil" "alloc" (func $alloc (param i32) (result i32))) (import "sigil" "fuel_decrement" (func $fuel (param i32))) (memory (export "memory") 1) (global $heap (export "BUMP_PTR") (mut i32) (i32.const 1024))  (func (export "tool_main") (param i64 i64) (result i64) i32.const 1 call $fuel i32.const 0 call $alloc drop i32.const 16 i32.const 16776192 call $alloc i64.extend_i32_u i64.store i32.const 24 global.get $heap i64.extend_i32_u i64.store i32.const 32 memory.size i64.extend_i32_u i64.store  i64.const 68719476760))"#;
#[test]
fn exact_memory_limit() {
    check(EXACT_MEMORY_LIMIT, &[1024, 16777216, 256], 1);
}

const MEMORY_LIMIT_EXCEEDED: &str = r#"(module (import "sigil" "alloc" (func $alloc (param i32) (result i32))) (import "sigil" "fuel_decrement" (func $fuel (param i32))) (memory (export "memory") 1) (global $heap (export "BUMP_PTR") (mut i32) (i32.const 1024))  (func (export "tool_main") (param i64 i64) (result i64) i32.const 1 call $fuel i32.const 0 call $alloc drop i32.const 16776192 call $alloc drop i32.const 1 call $alloc drop i64.const 68719476736))"#;
#[test]
fn memory_limit_exceeded() {
    rejects(MEMORY_LIMIT_EXCEEDED, "memory limit");
}

const MISSING_BUMP_DURING_START: &str = r#"(module (import "sigil" "alloc" (func $alloc (param i32) (result i32))) (import "sigil" "fuel_decrement" (func $fuel (param i32))) (memory (export "memory") 1) (global $heap (mut i32) (i32.const 1024)) (func $start i32.const 16 call $alloc drop) (start $start) (func (export "tool_main") (param i64 i64) (result i64) i32.const 1 call $fuel  i64.const 68719476736))"#;
#[test]
fn missing_bump_during_start() {
    rejects(MISSING_BUMP_DURING_START, "error while executing");
}

#[test]
fn traps_and_module_changes_do_not_leak_handles_to_next_store() {
    for _ in 0..4 {
        check(INSTANCE_BASE_2048, &[2048, 2056], 1);
        rejects(TRAP_AFTER_CACHE_FILL, "unreachable");
        check(INSTANCE_BASE_4096, &[4096, 4104], 1);
        rejects(MISSING_BUMP_DURING_START, "error while executing");
        check(INSTANCE_BASE_2048, &[2048, 2056], 1);
    }
}

#[test]
fn concurrent_instances_keep_their_own_heap_handles() {
    let barrier = std::sync::Barrier::new(8);
    std::thread::scope(|scope| {
        for i in 0..8 {
            let barrier = &barrier;
            scope.spawn(move || {
                barrier.wait();
                for _ in 0..8 {
                    if i % 2 == 0 {
                        check(INSTANCE_BASE_2048, &[2048, 2056], 1);
                    } else {
                        check(INSTANCE_BASE_4096, &[4096, 4104], 1);
                    }
                }
            });
        }
    });
}

#[test]
fn ffi_and_allocator_share_live_handles_after_growth() {
    // Exercise either import as the first cache user. The FFI result crosses a
    // page boundary after guest growth and a guest-written bump pointer.
    for first in ["", "i32.const 1 call $alloc drop"] {
        let wat = format!(
            r#"(module
            (import "sigil" "alloc" (func $alloc (param i32) (result i32)))
            (import "ffi" "crypto_sha256" (func $sha (param i32 i32) (result i64)))
            (memory (export "memory") 1)
            (global $heap (export "BUMP_PTR") (mut i32) (i32.const 1024))
            (data (i32.const 32) "abc")
            (func (export "tool_main") (param i64 i64) (result i64)
                (local $result i64)
                {first}
                i32.const 1 memory.grow drop
                i32.const 131064 global.set $heap
                i32.const 32 i32.const 3 call $sha local.set $result
                i32.const 8 call $alloc i32.const 131096 i32.ne
                if unreachable end
                global.get $heap i32.const 131104 i32.ne
                if unreachable end
                memory.size i32.const 3 i32.ne if unreachable end
                local.get $result))"#
        );
        let result = execute_ephemeral(wat.as_bytes(), b"", 100, &IoGrants::none()).unwrap();
        // FIPS SHA-256 vector for "abc", independent of the runtime's digest implementation.
        assert_eq!(
            result.output,
            [
                0xba, 0x78, 0x16, 0xbf, 0x8f, 0x01, 0xcf, 0xea, 0x41, 0x41, 0x40, 0xde, 0x5d, 0xae,
                0x22, 0x23, 0xb0, 0x03, 0x61, 0xa3, 0x96, 0x17, 0x7a, 0x9c, 0xb4, 0x10, 0xff, 0x61,
                0xf2, 0x00, 0x15, 0xad
            ]
        );
        assert_eq!(result.fuel_consumed, 0);
    }
}
