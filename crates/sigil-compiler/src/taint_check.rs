//! Taint checker pass — static information flow tracking.
//!
//! Prevents `@Secret` data from reaching `@Public` sinks without
//! explicit declassification via a consumed `Declassify` capability.
//!
//! Three-level lattice: `Public < Internal < Secret`.
//! - Value flow: `lub(@Secret, @Public) → @Secret` at every operation
//! - Implicit flow: pc-taint stack for control-dependence
//! - Sink checking: grant returns, function returns reject tainted data

use std::cell::{Cell, RefCell};
use std::collections::{BTreeMap, BTreeSet, HashMap, HashSet, VecDeque};

use crate::span::Span;

use crate::{
    ast::TaintLabel,
    diagnostics::{Diagnostic, codes},
    type_check::{
        TypedBlock, TypedExpr, TypedExprKind, TypedFunction, TypedIntrinsicKind, TypedProgram,
        TypedStmt,
    },
};

// ---------------------------------------------------------------------------
// HEAP FLOOR (BUG-2). The shipped rule for heap CONTENTS: every switch below
// is on except S3, and each stays `pub const` so its cost can be measured off.
// Disclosed in `docs/CLAIMS.md` (claim 53; §C HF-1; §D "Rust-only"),
// `docs/SOUNDNESS_MATRIX.md` SND-IFC-001, and `docs/RESIDUAL_RISKS.md`
// (SR-022 Lean silence, SR-023 the I013 message, SR-024 the host premise;
// SR-025 to SR-027 the three open channels, tracked as #764).
//
// ROOT CAUSE. Taint labels ride on VALUES and on a pointer local's alloc-site
// REGION (M6). HEAP CONTENTS are never labeled: a `load8`/`vec_load` result
// takes its POINTER's label, so any byte reachable through an address the
// checker cannot tie to a labeled region is read at the pointer's label —
// usually @Public. Two concrete launders, both verified end-to-end:
//   * FFI: the host writes a result (SHA-256 digest, granted file body, HTTP
//     body) at the guest's own BUMP_PTR. `let p = alloc(1); crypto_sha256(..);
//     load8(p + 1)` reads the digest through `p` (@Public, region untainted)
//     — only a read through the RETURNED pointer is labeled @Internal.
//   * No FFI: `store8(a, secret); let b = alloc(1); load8(b - 1)` reads the
//     secret back through a FRESH region's pointer. The region model taints
//     region `a`, but the address arithmetic escapes it (`b - 1 == a`).
// Both reduce to the same fact: raw memory intrinsics are unchecked, so a
// per-region label is only sound if every access provably stays inside its
// region — which the checker cannot establish without bounds proofs.
//
// THE RULE. `TaintEnv::floors` holds two MONOTONE per-function labels:
//   `raw_load`   — joined into every RAW memory load result (`load8`,
//                  `vec_load`: an address the checker cannot tie to a value).
//   `typed_read` — joined into every TYPED memory read (`a[i]`, `r.f`, a slice,
//                  a `?` unpack, an intrinsic over an aggregate, and any use of
//                  a heap-resident local: bytes the checker DOES tie to a
//                  labeled value, but which an unchecked raw store can have
//                  overwritten since).
// They are raised by the events that put non-@Public bytes into memory at an
// address the checker cannot label precisely:
//   S1 `HEAP_FLOOR_AFTER_FFI`   — an `ExternCall`, a call to a function whose
//                                 effect row carries `FFI`, or an indirect call
//                                 in a program that has any `FFI` function
//                                 (closure types carry no effect row: fail
//                                 closed) raises `raw_load` to @Internal.
//                                 `typed_read` is untouched by S1 because the
//                                 host writes only FRESH bump-pointer cells,
//                                 which no live typed value overlaps. That is a
//                                 property of THIS repo's hosts, not an axiom:
//                                 the ephemeral host has exactly two guest-memory
//                                 writes (`crates/sigil-runtime/src/ephemeral.rs`
//                                 — `write_to_guest`, called from each of the 10
//                                 byte-returning shims, and the tool-input
//                                 write), and
//                                 both take their destination from
//                                 `alloc_from_bump`, which hands out cells at or
//                                 above `BUMP_PTR` and advances it; the actor
//                                 host writes guest memory nowhere. The
//                                 premise is CENSUSED, not trusted:
//                                 `every_host_write_into_guest_memory_lands_in_a_fresh_bump_cell`
//                                 (`crates/sigil-runtime/tests/host_guest_memory_writes.rs`)
//                                 pins every guest-memory write site under
//                                 `crates/*/src` by enclosing function and
//                                 requires each destination to come from
//                                 `alloc_from_bump`, with a planted anti-stub.
//                                 FAILURE DIRECTION: a future shim that writes
//                                 at a CALLER-SUPPLIED address breaks this
//                                 premise and S1 would then be too weak (a
//                                 typed read could see host bytes) — that
//                                 census fails by name first, and
//                                 `ffi_does_not_floor_typed_reads` pins
//                                 today's accept so the arm is revisited
//                                 deliberately (docs/RESIDUAL_RISKS.md SR-024).
//   S2 `HEAP_FLOOR_AFTER_STORE` — a non-@Public value written into linear
//                                 memory raises `raw_load` to that value's
//                                 label ⊔ the effective pc (a store under a
//                                 secret branch leaks the branch through
//                                 memory as well). The writes are: a
//                                 `store8`/`vec_store`, a projected-place
//                                 assignment (`a[i] = s`, `r.f = s`), a
//                                 heap-typed parameter/capture at function
//                                 entry (its bytes were written by the caller),
//                                 and — at ONE choke point on every expression,
//                                 by its static type — any value of a
//                                 heap-resident type (everything `air::lower_type`
//                                 lowers to a pointer: records, arrays, enums,
//                                 `Result`/`Option`, tuples, `str`, `u256`,
//                                 closures, caps, refs) that is not a plain
//                                 re-read of an existing local. Keying on the
//                                 TYPE rather than on constructor arms is what
//                                 makes the rule total: `Ok(s)`, `u256_from_i64(s)`,
//                                 a closure capturing `s`, and a callee that
//                                 RETURNS a secret aggregate all live in memory
//                                 and were each missed by a per-arm list.
//   S4 `HEAP_FLOOR_RAW_STORE_TYPED_READS` — the DUAL channel. Raw stores are the
//                                 only writes at an unchecked address, so a
//                                 `store8`/`vec_store` of a non-@Public value
//                                 can land INSIDE a live typed aggregate
//                                 allocated at a predictable bump address
//                                 (`let b = alloc(1); let a = [0, 0];
//                                 store8(b + k, s); a[0]` reads `s` back as
//                                 @Public — verified end-to-end). Such a store
//                                 raises `typed_read` to the same label ⊔ pc.
//                                 Materializations and FFI do not raise it:
//                                 they only ever initialize FRESH cells.
//   S6 `HEAP_FLOOR_AFTER_STORE` (same switch) — the ADDRESS channel. A raw
//                                 store's floor takes the join over ALL its
//                                 operands, not just the value: `store8(a + (s
//                                 & 1), 9)` writes a @Public byte, but WHICH
//                                 cell changed is the secret, and a later raw
//                                 load reads it back (verified end-to-end:
//                                 `sigil forge` returns 0 bytes for secret 40
//                                 and 9 bytes for 41). Same for `vec_store`'s
//                                 `base`/`index`/`bound`. A @Public value at a
//                                 @Secret address is a @Secret write. The TYPED
//                                 form is covered too: `a[s & 1] = 1` then
//                                 `a[0]` recovered the bit end-to-end (1 byte
//                                 vs 0 bytes of forge output), so an
//                                 assignment's place contributes its index and
//                                 slice-bound labels to BOTH floors
//                                 (`place_address_taint`).
//   S7 `HEAP_FLOOR_TYPED_WRITE_TYPED_READS` — the ALIAS channel (round 3). A
//                                 projected-place write of a non-@Public value
//                                 labels the place's ROOT name, but aggregates
//                                 are reference-semantic, so an alias taken
//                                 BEFORE the write reads it back: `let b = a;
//                                 a[0] = s; b[0]` (and the record form `q = r;
//                                 r.n = s; q.n`) returned the secret as @Public
//                                 end-to-end on main and on round 2. Such a
//                                 write raises `typed_read` (and `raw_load`) to
//                                 the value's label ⊔ pc — alias-blind, so it
//                                 needs no alias analysis. This is also the
//                                 intraprocedural twin of S5's typed-write arm:
//                                 without it, the same write made through a
//                                 callee would be rejected and made inline
//                                 accepted.
//   S5 `HEAP_FLOOR_CALLEE_WRITES` — the interprocedural STORE direction. At a
//                                 call site the caller's floors are raised by
//                                 what the CALLEE can have left in memory:
//                                 a syntactic, transitive call-graph summary
//                                 (`CallSummary`) of whether the callee can
//                                 write memory at all, and the upper bound on
//                                 the label it could have written — its own
//                                 annotations, joined at the call site with the
//                                 ARGUMENT labels and the site's pc (which is
//                                 what makes it sound for a `@Flow` callee and
//                                 precise for one that only moves @Public
//                                 bytes). A writing callee raises BOTH floors:
//                                 raw stores can land anywhere, and a TYPED
//                                 write lands in whatever aggregate the caller
//                                 handed over as `@Mut` (round 3 — round 2
//                                 floored typed reads only for raw-storing
//                                 callees, and `a[0] = s` / `a[s & 1] = 1` /
//                                 `b.n = s` inside a `@Mut` callee were read
//                                 back as @Public, verified with `sigil forge`
//                                 on main and on round 2). Without S5, `fn
//                                 stash(p: i64) { let s: i64 @Secret = 42;
//                                 store8(p, s); }` called on the caller's own
//                                 pointer launders the secret to @Public on
//                                 read-back — the SAME program written in one
//                                 function is rejected. An
//                                 indirect call, a `perform`, and an actor
//                                 `send`/`ask`/`spawn` name no callee, so they
//                                 take the PROGRAM-WIDE bound (fail closed).
//                                 REGION SIDE (round 6): the floors label what
//                                 a READ returns, but the pointer the callee
//                                 wrote THROUGH can reach a sink UNREAD —
//                                 `tool_main` returns `out << 32 | n` and the
//                                 HOST reads the buffer. `fn poke(out: i64) {
//                                 let s: i64 @Secret = 1; store8(out, s & 1);
//                                 }` then `return out << 32 | n` was accepted
//                                 by `sigil check` and printed the bit with
//                                 `sigil forge` on main (the round-6 review's
//                                 seventh channel) because only the inline
//                                 `store8` arm wrote the M6 region taint. The
//                                 summary now also carries WHICH slots (its
//                                 captures, then its parameters) a raw write
//                                 can go through — `writes_through`: the
//                                 roots of every store operand, rooted locals
//                                 followed through `let`/rebind to a monotone
//                                 fixpoint, transitive over the call graph
//                                 through each edge's argument roots, `All`
//                                 for an unnamed callee — and the call site
//                                 taints the matching arguments' regions at
//                                 the label the floors take
//                                 (`taint_written_argument_regions`), exactly
//                                 as the inline arm does. Cost: that label is
//                                 the callee's annotation bound, so a callee
//                                 that MENTIONS a secret and writes a @Public
//                                 byte through the pointer taints it — pinned
//                                 as a counted cost. Round 7 made the
//                                 region facts CONTROL-FLOW sound (joined
//                                 at loop back-edges, `if`/`match` arms and
//                                 block shadows — `loop_fixpoint`); round 8
//                                 made `alloc(8) + k` BOUND DIRECTLY mint
//                                 its region. Until round 9 the model
//                                 regioned ONLY locals bound to `alloc`, or
//                                 to `+`/`-` arithmetic over `alloc` calls
//                                 and regioned locals, so a raw write
//                                 through any other pointer expression — a
//                                 parameter (`tool_main`'s own `input_ptr`,
//                                 the host's buffer), a callee's result,
//                                 other arithmetic, a pointer reloaded from
//                                 memory or read out of an aggregate or a
//                                 state field — was attributed to NO region
//                                 and the returned-pointer sink did not see
//                                 it (SR-027: `00` / `01` end-to-end on
//                                 main). Round 9 made the attribution TOTAL
//                                 over pointer expressions — the next item.
//   M6 PROVENANCE (round 9)      — the region side made total, closing SR-027.
//                                 (a) Every parameter and capture mints a
//                                 region at function entry, so a store
//                                 through `input_ptr`, or through `p + i`,
//                                 taints a region the parameter — and the
//                                 returned pointer built from it — folds. A
//                                 parameter that is not a pointer is never a
//                                 store address, and its region stays
//                                 @Public until an UNATTRIBUTED write (c).
//                                 (b) The regions an expression may point
//                                 into (`regions_of`) are the union over
//                                 EVERY operand of EVERY operator — `out |
//                                 0`, `out * 1`, a `ct_select` of two
//                                 pointers, an aggregate's elements and
//                                 fields (`[out]`, `Buf { p: out }`, and
//                                 what a projected-place write puts in), a
//                                 pattern's bindings over its scrutinee, and
//                                 the result of a callee that RETURNS a
//                                 pointer over its arguments plus a fresh
//                                 buffer (`returns_pointer`: its return
//                                 values' provenance, so an integer result
//                                 points nowhere) — total over
//                                 `TypedExprKind` with no `_` arm. (c) A
//                                 pointer the function CANNOT attribute — a
//                                 raw read (`load8`, `vec_load`, a forged
//                                 `str` view: the pointer was in memory), a
//                                 state field, the result of a callee whose
//                                 result may be such a pointer or of one this
//                                 pass cannot name, an extern call's cell —
//                                 points into
//                                 UNKNOWN (`UNKNOWN_REGION`), a pseudo-region
//                                 standing for "memory at an address this
//                                 function cannot tie to a buffer". A store
//                                 into it — also a store at a bare constant,
//                                 or through anything with no region at all
//                                 — raises UNKNOWN's taint, and `lookup`
//                                 folds that taint into EVERY regioned
//                                 pointer: address-blind, exactly as the
//                                 floors are, because an unattributed write
//                                 can have landed in any buffer the function
//                                 holds, including one `alloc` hands out
//                                 LATER at the bump pointer. (d) Across a call
//                                 the summary carries `writes_unregioned`,
//                                 resolved in the call-graph closure's stratum 1
//                                 against the callees' final `returns_pointer`
//                                 and `returns_unknown` (its pre-pass resolves
//                                 those first, T2 ND-1), and the call site
//                                 taints UNKNOWN; a slot the callee writes
//                                 through whose ARGUMENT has no region is
//                                 UNKNOWN too. `writes_through` now follows
//                                 the ADDRESS operand alone (`raw_write_address`):
//                                 a pointer passed as the stored VALUE is not
//                                 written through — what a reload of it can
//                                 reach is UNKNOWN's — and with every
//                                 parameter regioned the old join over all
//                                 operands would have tainted an INTEGER
//                                 argument for being stored. COST, pinned as
//                                 counted false positives: an unattributed
//                                 store taints every buffer the function
//                                 holds, so `store8(2048, s)` beside an
//                                 unrelated `out` taints `out`, and an
//                                 integer parameter read after it folds the
//                                 same label. What the region bounds still
//                                 do not cover: the packed LENGTH the host
//                                 reads, and an offset that leaves its buffer
//                                 (HF-1). OPEN, pre-existing (CA-1, the ND-1
//                                 review's S2; SR-027's row): a constant read
//                                 as attributed. A call the pass reads as
//                                 pointer-returning is minted a fresh region
//                                 whatever its result is, so
//                                 `store8(id(2048), s)` is attributed where
//                                 `store8(2048, s)` is UNKNOWN's, and a value
//                                 that is a pointer on one path and a constant
//                                 on another keeps only the pointer's regions
//                                 (a constant adds none to a union).
//   M6 ADDRESS LABEL (round 10)  — a pointer's BITS told apart from its
//                                 CONTENTS. `lookup` stays the CONFLATED
//                                 label — the binding joined with what the
//                                 regions hold — and every consumer reads it
//                                 (a sink, a callee, an operator may
//                                 dereference what it is handed: fail
//                                 closed). Two questions are about the bits
//                                 alone and read `address_label` instead:
//                                 WHICH cell a raw access touches (CT006 —
//                                 the access pattern is the address, never
//                                 what the cell holds) and what a `let` or
//                                 an assignment DECLARES a pointer's own
//                                 label to be (the contents stay in its
//                                 regions, bound beside it). Until round 10
//                                 both read the conflated label, so a
//                                 buffer's `@SecretCT` contents masqueraded
//                                 as its pointer's address: the SECOND
//                                 `store8` into it was `T025`, a public copy
//                                 of the pointer (`let q: i64 @Public = out +
//                                 1`) was `T001`, and `@SecretCT` could label
//                                 no buffer at all. Scope: a raw buffer is
//                                 labeled WITHIN a function. At a call
//                                 boundary the argument is still the
//                                 conflated label, so a `@SecretCT` buffer
//                                 needs a `@SecretCT` parameter, and such a
//                                 parameter's bits ARE `@SecretCT` (CT006 on
//                                 a dereference — the formal kernel reads a
//                                 parameter the same way); a buffer that
//                                 crosses functions is a typed ARRAY, whose
//                                 label is its contents on both sides (the
//                                 round-10 formal side: `formal.rs`, the
//                                 dynamic-access address class).
//   S3 `HEAP_FLOOR_PROGRAM_ENTRY` — the remaining INTERPROCEDURAL direction: the
//                                 LOAD side. S1/S2/S4/S6 are flow-sensitive
//                                 within one function and S5 carries a callee's
//                                 WRITES forward to its caller, but a callee
//                                 that LOADS through a pointer after its CALLER
//                                 did FFI / stored a secret is still not covered
//                                 (the M6 model documents the same boundary).
//                                 With S3
//                                 every function starts at the PROGRAM-WIDE
//                                 floor: `raw_load` @Internal if any `FFI`
//                                 function or extern call exists, and both
//                                 floors joined with every taint annotation
//                                 the program carries (params, returns,
//                                 captures, `let` labels, effect-op contracts)
//                                 — the syntactic upper bound on any label a
//                                 stored value can have.
//   S8 `HEAP_FLOOR_CALLEE_READS` — the interprocedural LOAD direction, RESULT
//                                 side (round 4). A callee that can raw-read
//                                 memory returns a value BUILT FROM bytes the
//                                 CALLER's floor labels: the stdlib
//                                 `str_from_bytes(b, 13)` forges a view over
//                                 the cells the caller's `[s, 0]` left behind,
//                                 copies them through `byte_at`, and its own
//                                 floors start clean (S3 off), so nothing rose
//                                 and `sigil forge` emitted 42 / 7 bytes from a
//                                 plain `module tool; use sigil::string;`
//                                 program composed with the real stdlib (the
//                                 round-3 review). The summary carries
//                                 `reads_raw` (transitive), and at the site the
//                                 caller's raw-load floor is an IMPLICIT
//                                 ARGUMENT: it joins the result and the site
//                                 taint the callee's writes are floored at (a
//                                 callee that stores what it read into a `@Mut`
//                                 argument hands it back through a typed read).
//                                 An UNNAMED callee — an indirect call, a
//                                 `grant` of a non-literal — reads everything,
//                                 so its result carries BOTH floors, which is
//                                 what closed the round-3 open pins for a
//                                 closure that RETURNS what it read. What S8
//                                 does NOT cover: a SINK INSIDE the callee
//                                 (`fn peek(p) { pub_sink(load8(p + 1)) }`,
//                                 result discarded) — that is S3's, still open.
//   THE INTRINSIC SET (round 4)  — which intrinsics read or write memory is ONE
//                                 total classification, `intrinsic_memory`
//                                 (no `_` arm; a new variant fails to compile),
//                                 consulted by the intraprocedural arm AND by
//                                 the S5/S8 scan, and pinned name-by-name by
//                                 `intrinsic_memory_census_is_total`. Round 3
//                                 argued "raw loads = load8/vec_load" from a
//                                 list and forgot `str_from_raw`: a forged `str`
//                                 view is a DEFERRED raw read (every later
//                                 `byte_at` through it reads the viewed bytes),
//                                 and it re-opened S1 (227 / 62 digest bytes)
//                                 and S2 (42 / 7 at byte 5) end-to-end on the
//                                 round-3 build. Slot writes are checked-address
//                                 writes (S7-class); everything else reads only
//                                 THROUGH a typed receiver (floored at the
//                                 choke point) or materializes fresh cells.
//   S5 MATERIALIZATION (round 4) — the scan's write fact now includes what the
//                                 intraprocedural S2 choke point always noted:
//                                 a heap-resident value BUILT in the callee.
//                                 `fn mk() { let s @Secret = 42; let a: [i64;
//                                 2] @Secret = [s, 0]; return 0; }` then
//                                 `load8(b + 5)` in the caller dumped `2a` /
//                                 `07` end-to-end on main and round 3. Keyed on
//                                 the same `is_heap_resident` predicate (total
//                                 over `Type`); raises the caller's RAW-load
//                                 floor only, exactly as S2 does inline.
//   S9 `HEAP_FLOOR_CLOSURE_FLOWS_BACK` — a closure body's exit floors flow back
//                                 to its construct site (the body runs no
//                                 EARLIER than there, so floors raised there
//                                 cover every read after any invocation — fail
//                                 closed even if it never runs), a closure
//                                 literal is a call EDGE in the scan (its
//                                 lifted body's summary joins the enclosing
//                                 function's), and a `grant` whose body is a
//                                 local rather than a literal takes the
//                                 program-wide bound. Round 3 checked a
//                                 `grant` body in a `closure_env` whose floors
//                                 died with it and scanned a
//                                 `ClosureConstruct` as inert, so `grant(&f,
//                                 fn(c) { a[0] = s; })` then `a[0]` was
//                                 accepted (static: actors do not `forge`).
//   S10 `HEAP_FLOOR_ACTOR_DISPATCH` — the ACTOR DISPATCH LOOP. `while`/`for`
//                                 carry the floors across iterations; the
//                                 persistent `mut` state re-entered per message
//                                 carried nothing, so one handler's `buf[s & 1]
//                                 = 1` (or `store8(4096, s)`) was read at a
//                                 clean floor by the next dispatch of any
//                                 handler. Every `init`/handler of an actor now
//                                 starts at the least fixpoint of "run each of
//                                 them once more from these floors and join
//                                 what they leave behind"
//                                 (`actor_dispatch_floors`, semantic, not a
//                                 syntactic bound — a handler with a @Secret
//                                 parameter it never writes floors nothing),
//                                 and EVERY state-field read is a typed memory
//                                 read (a scalar `count` is a cell behind the
//                                 state pointer, not a wasm local — a raw store
//                                 in another handler can clobber it). Per
//                                 ACTOR, not per cell: the false positive is
//                                 pinned as a counted cost.
//   S11 `HEAP_FLOOR_STATIC_READS` — SHARED STATIC DATA (round 5). String
//                                 literal bytes are NOT fresh cells:
//                                 `wasm.rs::collect_static_data` places every
//                                 distinct literal ONCE from `STATIC_DATA_BASE`
//                                 (1024) onward, deduped by value, and each USE
//                                 allocates only an 8-byte header pointing at
//                                 the shared bytes — ordinary writable linear
//                                 memory. A raw store at a literal's address
//                                 (`(l.as_output() >> 32) + 3`, or the bare
//                                 constant `1024 + 3`) is therefore read back by
//                                 EVERY function that materializes that
//                                 literal, so S8's premise that a named
//                                 callee's typed reads reach "only its own
//                                 fresh cells or its parameters" was FALSE:
//                                 `fn peek() { let l: str = "AAAAAAAA"; return
//                                 l.byte_at(3); }` returned the caller's secret
//                                 as @Public end-to-end (2a / 07, a plain
//                                 `module tool;`, no FFI — the round-4 review).
//                                 Probing it found the same class in ONE
//                                 function: `"AAAAAAAA" == "AAABAAAA"` after the
//                                 store leaked the bit (neither operand was a
//                                 typed read), and an f-string's chunks are
//                                 literals too (2a through a callee). Two rules,
//                                 fail closed and coarse by choice: (a) a `str`
//                                 literal and an f-string are TYPED READS of
//                                 shared memory (`reads_typed_memory`), floored
//                                 at `typed_read` exactly like `a[i]`; (b) the
//                                 premise is dropped — a named callee is
//                                 `reads_typed` when its body performs ANY
//                                 typed read (every memory-touching intrinsic,
//                                 hence every raw read — since round 10 not
//                                 `alloc`, the CT intrinsics, a width
//                                 conversion or a trap; every heap-resident
//                                 local; every projection; and now every
//                                 literal), and its
//                                 result joins the CALLER's typed-read floor.
//                                 The precise alternative — a floor raised only
//                                 by stores that MAY alias static data — is not
//                                 available: the checker cannot bound a raw
//                                 store's address. A `str` match PATTERN reads
//                                 static bytes the same way; the parser does
//                                 not admit one today (P018), and both the scan
//                                 and the `match` arm treat it as a typed read
//                                 so a parser change cannot re-open the class.
//                                 Cost: a callee that reads its OWN fresh
//                                 aggregate after the caller's secret raw store
//                                 is now rejected — pinned as a counted cost;
//                                 the corpus delta is measured and reported.
// Both floors are threaded through loop fixpoints (a later iteration's FFI or
// store precedes an earlier statement's load) and seeded into closure bodies
// from the enclosing scope at the construct site.
//
// FAILURE DIRECTION: every switch only ever RAISES a label, never lowers one,
// so a switch that is on can only turn an accept into a reject (fail closed).
// A switch that is off leaves the pre-floor behavior — the documented hole —
// in place; the switches exist so each rule's expressiveness cost can be
// measured separately, and they are `pub` so tests can pin which
// configuration they were written against. WHY EACH IS ON: S1/S2/S4/S6/S7 are
// the intraprocedural channels, each reproduced end-to-end; S5/S8 are the two
// interprocedural directions (store, load-result) without which the same
// program is rejected inline and accepted through a helper; S9/S10 are the
// two scopes (closure env, actor dispatch) whose floors otherwise die at a
// boundary; S11 is shared static data, which no other rule can reach. S3 is
// OFF because its measured corpus cost (see the landing decision record) buys
// only the sink-INSIDE-callee form below.
//
// WHAT IS STILL OPEN with the shipped switch configuration — stated here
// because a rule is only as honest as its scope statement, and each is pinned
// by an ACCEPTING test in `tests/taint_heap_floor.rs` so the gap cannot drift
// silently. The same list is `docs/CLAIMS.md` §C HF-1 and the Known
// exclusions of `docs/SOUNDNESS_MATRIX.md` SND-IFC-001; the three genuine
// accepts (the first two items and the constant sink) are residual risks whose
// register rows carry the tracking issue the landing files.
//   * The interprocedural LOAD direction (S3, off), SINK-INSIDE form only: a
//     callee — named helper or closure — that raw-loads (or reads a captured
//     aggregate) after its CALLER did FFI or stored a secret and SINKS the
//     value INSIDE its own body is checked at its own clean floor (a helper) or
//     at its construct site's floors (a closure), and the caller discards the
//     result. S8 floors what comes OUT of such a callee, so the form where the
//     value is returned — including into a plain `let` — is rejected. Pins:
//     `helper_sinking_a_raw_read_inside_itself_after_callers_ffi_is_the_interprocedural_boundary`,
//     `closure_sinking_an_aggregate_read_inside_itself_after_a_secret_write_is_open`.
//     (Handing an aggregate to a named callee is NOT open: passing a
//     heap-resident local is itself a floored typed read.)
//   * The ALLOCATION-SIZE channel: `alloc((s & 1) + 1)` with a @Secret (not
//     @SecretCT) size moves the bump pointer, and a later `alloc` difference
//     reads the bit back. No memory write carries the secret, so no floor
//     rises. Verified end-to-end (2 vs 3 bytes) on this round and on main.
//     Pin: `secret_allocation_size_observed_through_the_bump_pointer_is_open`.
//   * A sink pointer that is a bare CONSTANT no local ever holds (`store8(2048,
//     s & 1); return 2048 << 32 | 1`): the store taints UNKNOWN, but a literal
//     has no region to fold, so the packed constant hands the host the byte.
//     Every pointer a LOCAL holds is regioned since round 9 (M6 PROVENANCE
//     above); a host-sink floor would close this last shape (SR-039). Pin:
//     `secret_stored_at_a_constant_address_then_the_constant_returned_is_open`.
//   * A sink violation written INSIDE an assignment place's index
//     (`a[pub_sink(s)] = 1`) is not reported as a taint diagnostic: the place
//     is walked for its address LABEL only and those diagnostics are discarded
//     (see `place_address_taint`; a walk that checks a `?` exit reports them,
//     since no other gate sees that exit). The formal bridge rejects such a program as
//     an I-class integrity failure instead — a worse message, but not an
//     accept. Pin (and main at ae026aec agrees):
//     `secret_in_an_assignment_place_index_is_an_integrity_error_not_a_taint_one`.
//   * Whatever the host writes at a caller-supplied address, if a future shim
//     ever does (see S1's premise above).
// ---------------------------------------------------------------------------

/// S1 — raise the raw-load floor to @Internal after FFI (see the block comment).
pub const HEAP_FLOOR_AFTER_FFI: bool = true;
/// S2 — raise the raw-load floor by every non-@Public memory write (see above).
pub const HEAP_FLOOR_AFTER_STORE: bool = true;
/// S4 — raise the typed-read floor by every non-@Public RAW store (see above).
pub const HEAP_FLOOR_RAW_STORE_TYPED_READS: bool = true;
/// S3 — start every function at the program-wide floor (see above). OFF as
/// shipped: it closes only the sink-inside-callee form at a measured corpus
/// cost (the landing decision record), so that form is a recorded residual
/// risk instead.
pub const HEAP_FLOOR_PROGRAM_ENTRY: bool = false;
/// S5 — raise the CALLER's floors at a call site by what the callee can have
/// written (see above). This is the interprocedural STORE direction; its cost
/// is measured separately and reported.
pub const HEAP_FLOOR_CALLEE_WRITES: bool = true;
/// S7 — raise the typed-read floor by every non-@Public PROJECTED-place write
/// (`a[i] = s`, `r.f = s`), which an alias of the aggregate reads back (see
/// above). Round 3; its cost is measured separately and reported.
pub const HEAP_FLOOR_TYPED_WRITE_TYPED_READS: bool = true;
/// S8 — the interprocedural LOAD direction, RESULT side: a call to a callee
/// that can raw-read memory returns a value joined with the CALLER's raw-load
/// floor (and an unnamed callee with both floors); see above. Round 4.
pub const HEAP_FLOOR_CALLEE_READS: bool = true;
/// S9 — a closure body's floors flow back to its construct site, and a
/// `grant` whose body is not a closure literal takes the program-wide bound
/// (see above). Round 4.
pub const HEAP_FLOOR_CLOSURE_FLOWS_BACK: bool = true;
/// S10 — every `init`/handler of an actor starts at the fixpoint of what all
/// of them can have left in the persistent state heap (see above). Round 4.
pub const HEAP_FLOOR_ACTOR_DISPATCH: bool = true;
/// S11 — string literals and f-strings are typed reads of SHARED static data,
/// and a named callee that performs any typed read returns the caller's
/// typed-read floor (see above). Round 5. OFF restores the round-4 premise
/// (named callees never `reads_typed`; literals are not reads) — the
/// documented hole, kept only so the rule's cost can be measured.
pub const HEAP_FLOOR_STATIC_READS: bool = true;

/// The two heap floors (see the HEAP FLOOR block comment). `Copy` and totally
/// ordered per field so a loop fixpoint can compare and join them like a binding.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
struct HeapFloors {
    /// Joined into every raw memory load result (S1/S2/S3).
    raw_load: TaintLabel,
    /// Joined into every typed memory read (S4/S3).
    typed_read: TaintLabel,
}

impl HeapFloors {
    const CLEAN: Self = Self {
        raw_load: TaintLabel::Public,
        typed_read: TaintLabel::Public,
    };

    /// Field-wise least upper bound — never lowers either floor.
    fn lub(self, other: Self) -> Self {
        Self {
            raw_load: self.raw_load.lub(other.raw_load),
            typed_read: self.typed_read.lub(other.typed_read),
        }
    }
}

/// How one intrinsic touches linear memory, for the heap floors. This is the
/// ONE classification both the intraprocedural arm (`compute_expr_taint`) and
/// the interprocedural scan (`scan_expr`) consult, so a read the checker floors
/// inline is the same read a callee summary reports, and vice versa.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum IntrinsicMemory {
    /// Reads bytes at an address the checker never verified: the result is
    /// joined with the raw-load floor, and a callee using it `reads_raw`.
    RawRead,
    /// Writes bytes at an unchecked address: raises the store floors by the
    /// join of ALL operands (S2/S4/S6), and a callee using it `writes_memory`.
    RawWrite,
    /// Writes a heap cell at an address the checker DID verify (a slot): a
    /// typed write (S7 — which slot changed under a secret pc is an
    /// observation), and a callee using it `writes_memory`.
    CheckedWrite,
    /// Computes on wasm locals, reads only THROUGH a typed receiver (every
    /// intrinsic result already joins the typed-read floor at the choke
    /// point), or materializes a FRESH cell (noted by the S2 choke point on
    /// the result's type). Nothing further to floor here.
    Inert,
}

/// The memory class of every `TypedIntrinsicKind` — TOTAL, no `_` arm, so a
/// new intrinsic is a compile error here rather than a silently un-floored
/// read (the walker-forgot-an-arm class; `str_from_raw` was exactly that in
/// round 3). Pinned name-by-name by `intrinsic_memory_census_is_total` in
/// `tests/taint_heap_floor.rs`, which parses the enum and this match. Keep
/// every arm's justification on the line above it and keep `::`-qualified
/// names OUT of the comments: the census reads this function's text.
pub fn intrinsic_memory(kind: &TypedIntrinsicKind) -> IntrinsicMemory {
    match kind {
        // Load8: loads one byte at a computed address.
        TypedIntrinsicKind::Load8
        // VecLoad: loads an element at base + index; the bound is the caller's claim.
        | TypedIntrinsicKind::VecLoad { .. }
        // StrFromRaw: forges a str VIEW over (ptr, len) — a deferred raw read:
        // every later byte_at/substr through the view reads those bytes, so the
        // forge itself takes the floor.
        | TypedIntrinsicKind::StrFromRaw { .. } => IntrinsicMemory::RawRead,
        // Store8: stores one byte at a computed address.
        TypedIntrinsicKind::Store8
        // VecStore: stores an element at base + index under a caller-claimed bound.
        | TypedIntrinsicKind::VecStore { .. } => IntrinsicMemory::RawWrite,
        // SlotPut: fills a slot cell (traps if full) — a checked-address write.
        TypedIntrinsicKind::SlotPut
        // SlotTake: reads the cap out and CLEARS the slot cell — a checked-address write.
        | TypedIntrinsicKind::SlotTake => IntrinsicMemory::CheckedWrite,
        // Alloc: moves the bump pointer, writes no byte (the size channel is O3).
        TypedIntrinsicKind::Alloc
        // U256FromI64: materializes a fresh 32-byte cell (S2 choke point).
        | TypedIntrinsicKind::U256FromI64 { .. }
        // U256Make: materializes a fresh 32-byte cell from four limbs (S2 choke point).
        | TypedIntrinsicKind::U256Make
        // U256Limb: reads a limb THROUGH the typed u256 receiver.
        | TypedIntrinsicKind::U256Limb { .. }
        // TrapIf: conditional abort, touches no memory.
        | TypedIntrinsicKind::TrapIf
        // Trap: unconditional abort, touches no memory.
        | TypedIntrinsicKind::Trap
        // SlotNew: materializes a fresh empty slot cell (S2 choke point).
        | TypedIntrinsicKind::SlotNew { .. }
        // ArrayLen: reads the length header THROUGH the typed array receiver.
        | TypedIntrinsicKind::ArrayLen { .. }
        // SliceLen: reads the fat-pointer length THROUGH the typed slice receiver.
        | TypedIntrinsicKind::SliceLen
        // ArrayIsEmpty: length header read THROUGH the typed receiver, compared with zero.
        | TypedIntrinsicKind::ArrayIsEmpty { .. }
        // SliceIsEmpty: fat-pointer length read THROUGH the typed receiver, compared with zero.
        | TypedIntrinsicKind::SliceIsEmpty
        // ArrayContains: bounds-checked element scan THROUGH the typed array receiver.
        | TypedIntrinsicKind::ArrayContains { .. }
        // SliceContains: bounds-checked element scan THROUGH the typed slice receiver.
        | TypedIntrinsicKind::SliceContains { .. }
        // SliceFirst: length-guarded element read THROUGH the typed slice receiver.
        | TypedIntrinsicKind::SliceFirst { .. }
        // SliceLast: length-guarded element read THROUGH the typed slice receiver.
        | TypedIntrinsicKind::SliceLast { .. }
        // StrLen: reads the header length THROUGH the typed str receiver.
        | TypedIntrinsicKind::StrLen
        // StrAsOutput: packs the header (ptr, len) read THROUGH the typed str receiver.
        | TypedIntrinsicKind::StrAsOutput
        // StrIsEmpty: header length read THROUGH the typed str receiver, compared with zero.
        | TypedIntrinsicKind::StrIsEmpty
        // StrByteAt: bounds-checked byte read THROUGH the typed str receiver.
        | TypedIntrinsicKind::StrByteAt { .. }
        // IntConvert: a width conversion on a wasm local.
        | TypedIntrinsicKind::IntConvert { .. }
        // StrSubstr: bounds-checked header read THROUGH the receiver, then a fresh
        // header cell (S2 choke point) viewing the SAME bytes.
        | TypedIntrinsicKind::StrSubstr { .. }
        // CtEq: branch-free compare on wasm locals.
        | TypedIntrinsicKind::CtEq
        // CtSelect: branch-free select on wasm locals.
        | TypedIntrinsicKind::CtSelect
        // CtLt: branch-free compare on wasm locals.
        | TypedIntrinsicKind::CtLt => IntrinsicMemory::Inert,
    }
}

/// M6 PROVENANCE (round 9) — the operand a raw write goes THROUGH: the index
/// of its address among the intrinsic's arguments (`store8(ptr, v)` and
/// `vec_store(base, index, bound, v)` both put the pointer first). The
/// classification above is deliberately positional-blind — total over KINDS,
/// which is what the census reads — so this is the one place that knows where
/// the address sits. FAILURE DIRECTION: `None` for every other kind, including
/// a raw-write intrinsic added to `intrinsic_memory` without an arm here, and
/// both callers read an unpositioned write as UNATTRIBUTED — the inline arm
/// taints UNKNOWN, the scan reports `writes_unregioned` — so a write is never
/// attributed to nothing (fail closed).
fn raw_write_address(kind: &TypedIntrinsicKind) -> Option<usize> {
    match kind {
        TypedIntrinsicKind::Store8 | TypedIntrinsicKind::VecStore { .. } => Some(0),
        _ => None,
    }
}

/// Per-variable taint binding — scalar or per-field for records.
#[derive(Debug, Clone, PartialEq)]
enum TaintBinding {
    Scalar(TaintLabel),
    Record(HashMap<String, TaintLabel>),
}

impl TaintBinding {
    /// The binding's overall label; a record's is the fold over its fields, a step per field (B1).
    fn label(&self) -> TaintLabel {
        match self {
            TaintBinding::Scalar(t) => *t,
            TaintBinding::Record(fields) => {
                charge_steps(fields.len());
                fields
                    .values()
                    .copied()
                    .fold(TaintLabel::Public, TaintLabel::lub)
            }
        }
    }

    /// IR-03 review round 4 (B1) — the steps one copy, join or comparison of this binding costs:
    /// one, and for a record one more per field and per `NAME_BYTES_PER_STEP` bytes of its name.
    fn weight(&self) -> usize {
        match self {
            TaintBinding::Scalar(_) => 1,
            TaintBinding::Record(fields) => fields
                .keys()
                .map(|field| 1 + name_steps(field))
                .fold(1, usize::saturating_add),
        }
    }
}

/// The M6 regions a pointer local may point into. ONE region along
/// straight-line code; several only after a control-flow MERGE (a loop
/// back-edge, an `if`/`match` join) where the local was rebound to a different
/// region on one path — the join keeps EVERY candidate, so a store through the
/// local taints all of them and a read folds all of them (fail closed: never
/// fewer candidates than any path). A local absent from `RegionMap` holds no
/// pointer this function knows of — an integer, a capability, a `str`: since
/// round 9 a parameter, a callee's result and a pointer read out of memory are
/// regioned too, the last into [`UNKNOWN_REGION`] (M6 PROVENANCE above).
type RegionSet = BTreeSet<u32>;
type RegionMap = HashMap<String, RegionSet>;

/// M6 PROVENANCE (round 9) — the pseudo-region every pointer this function
/// cannot attribute points into: a raw read's result, a state field, the result
/// of a callee whose result may be such a pointer (`returns_unknown`) or of one
/// this pass cannot name, an extern call's cell. Its taint is what an UNATTRIBUTED write can have put in ANY buffer, so
/// `lookup` folds it into every regioned pointer (address-blind, like the heap
/// floors). Never minted — `fresh_region` counts up from zero and `u32::MAX`
/// is out of its reach by the size of any program — so it is stable across the
/// loop fixpoint's passes like every other id.
const UNKNOWN_REGION: u32 = u32::MAX;

/// The env a `break`/`continue` jumps out with: the bindings the loop join
/// folds into the exit / head, and the M6 region map, joined the same way — a
/// pointer rebound before the jump points into a different region on that
/// path, and dropping the map here would attribute the next iteration's store
/// to the pre-loop region only (the round-7 loop back-edge hole).
#[derive(Clone)]
struct ExitSnapshot {
    bindings: HashMap<String, TaintBinding>,
    region_of: RegionMap,
}

/// What a `let` inside a block shadowed, restored at the block's end: the
/// outer binding AND the outer region set. Restoring the binding alone left the
/// shadow's region on the outer name — `let out = alloc(64); store8(out, s);
/// if c { let out = alloc(8); }` then `return out` read the INNER region
/// (clean) and printed the bit on main. With the merges now joining by union
/// the LEAK direction is closed by the join alone (the outer region stays a
/// candidate through the other arm); the restore is what keeps a shadow's
/// own region OFF the outer name — the twin, a secret stored into the inner
/// buffer only, was a false reject on main.
struct Shadow {
    name: String,
    binding: Option<TaintBinding>,
    region: Option<RegionSet>,
}

impl Shadow {
    /// The steps one copy of what a shadow keeps costs (B1).
    fn weight(&self) -> usize {
        (1 + name_steps(&self.name))
            .saturating_add(self.binding.as_ref().map_or(0, TaintBinding::weight))
            .saturating_add(self.region.as_ref().map_or(0, BTreeSet::len))
    }
}

#[derive(Clone)]
struct TaintEnv {
    bindings: HashMap<String, TaintBinding>,
    pc_taint: TaintLabel,
    /// Taint of reaching the current continuation after a control-dependent early exit. Unlike
    /// `pc_taint`, which is scoped to a branch/arm/loop body, this survives for the remainder of
    /// the enclosing block. Example: after `if secret { break }`, statements on the fall-through
    /// path are control-dependent on `secret` even though the lexical `if` body has ended.
    continuation_taint: TaintLabel,
    /// How many `?` exits `check_try_early_return` has checked in this environment. Read only as a
    /// change detector by a walk that discards its diagnostics (an assignment target's index
    /// expressions, `place_address_taint`): a `?` there is a function exit whose return sink no
    /// other gate sees, so its diagnostics must not be discarded with the rest (FG-1 review).
    try_exits: u32,
    /// W8 — the join of the labels that controlled every FUNCTION exit (`return`, the early exit
    /// of `?`) reached since the innermost enclosing loop began, or since function entry. A
    /// `break` leaves a loop but not the function, so the code after the loop runs either way
    /// (its label reaches only the loop's next iteration: `break_taint`); a function exit inside
    /// a loop body means the code after the loop, and the loop's next iteration, run only when no
    /// earlier iteration left. The loop arms carry this label around
    /// the back-edge (`LoopHead::exits`) and raise the post-loop continuation by it: until W8 they
    /// put the pre-loop continuation back at the exit, so a @Public sink after the loop did not
    /// see the label controlling a `return`/`?` inside it. Path-insensitive and monotone within a
    /// loop body (an exit on any path counts), so it never holds @SecretCT: a @SecretCT branch or
    /// `?` is refused before its body or exit is analysed.
    exit_taint: TaintLabel,
    /// F2 (T2 review 1, W8's sibling) — the join of the labels that controlled every `break` of
    /// the innermost enclosing loop reached since its body began. A `break` leaves only that
    /// loop, so the code after the loop runs either way, but the loop's NEXT iteration runs only
    /// when no earlier one broke: the loop arms carry this label around the back-edge
    /// (`LoopHead::breaks`) and start every iteration under it, and put the enclosing loop's own
    /// back at the exit, unjoined. Until F2 nothing recorded it, and a @Public sink at the top of
    /// the body, or a counter the body raised, learned whether an earlier iteration broke with
    /// only the kernel refusing it (I013). Path-insensitive and monotone within a loop body; it
    /// never holds @SecretCT, for the reason `exit_taint` never does.
    break_taint: TaintLabel,
    /// Taint env captured at each `break` / `continue` reachable in the CURRENT loop (task #252,
    /// root cause 1). A `break` jumps to the loop EXIT and a `continue` to the loop HEAD, so those
    /// envs must be joined into the post-loop / loop-head state — otherwise a secret captured then
    /// `break`/`continue`d is lost when the checker keeps applying the statements the exit skipped.
    /// A loop installs fresh (empty) collectors so nested loops each own their own break/continue.
    break_envs: Vec<ExitSnapshot>,
    continue_envs: Vec<ExitSnapshot>,
    /// Set by `break` / `continue` / `return`: the rest of the enclosing block is UNREACHABLE, so
    /// `check_block`/`check_stmts` stop. Otherwise the checker would apply the (taint-lowering)
    /// strong updates of code the early exit skips, and a leak would vanish. Reset per branch / arm
    /// / loop-body by the construct that owns the control flow.
    diverged: bool,
    // M6 — region-based memory taint (intra-procedural alias analysis).
    // Each `alloc` is a fresh region; a pointer local carries its source's
    // region (`let q = out` / `let q = out + i` copy the region); every raw
    // write (`store8`, `vec_store` — `IntrinsicMemory::RawWrite`) taints the
    // region of EVERY operand with the join of all its operands and the pc
    // (the value, the address — a @Public byte at a @Secret address moves
    // WHICH cell the host sees — and the bound); and `lookup` folds the
    // region's CURRENT taint into every read. So a pointer aliased BEFORE
    // a secret store still sees the taint (the M5b gap), while rebinding a
    // pointer to a fresh alloc correctly drops the old region (no false
    // positive). Across a CALL the region taint is S5's region side
    // (`taint_written_argument_regions`); across a CLOSURE body the captured
    // pointer keeps its region and the body's region taint flows back to the
    // construct site. Across a CONTROL-FLOW MERGE (round 7) the region facts
    // are joined like the bindings and the floors: a local's candidate set is
    // the union over the paths (`join_regions`), the region taint is
    // loop-carried through `loop_fixpoint`, and a block's shadow restores the
    // outer region — until round 7 the loop fixpoint rebuilt its env without
    // regions and the real pass walked the body ONCE with every pointer in
    // its pre-loop region, so `while i < 2 { store8(q, s & 1); q = out; ..
    // }` then `return out` printed the bit on main (the round-6 review's q5),
    // as did the same rebind split across `if` arms, `match` arms and a
    // shadow. Round 8 made the BINDING total over the `+`/`-` chain: every
    // `alloc` in a bound value's chain mints, so `let q = alloc(8) + 0` is a
    // regioned local like `let q = alloc(8)` — until then only a value that
    // WAS the `alloc` call minted, and a store through such a `q` reached the
    // sink unlabeled. Round 9 (M6 PROVENANCE in the module comment) made the
    // attribution total: every parameter and capture is regioned at entry,
    // `regions_of` is the union over every operand of every expression kind,
    // and a pointer the function cannot attribute — a raw read, a state field,
    // an unnamed or raw-reading callee's result, an extern call — points into
    // `UNKNOWN_REGION`, whose taint every regioned pointer folds. Round 10 (M6
    // ADDRESS LABEL) told a pointer's BITS apart from its CONTENTS: the
    // binding is the bits, the regions are the contents, `lookup` is still
    // both, and only CT006 and a `let`/assignment's own declaration read the
    // bits alone (`address_label`).
    region_of: RegionMap,
    region_taint: HashMap<u32, TaintLabel>,
    next_region: u32,
    /// HEAP FLOOR (BUG-2, see the module-level block comment): the
    /// labels every raw load / typed read result is joined with from this
    /// point on. MONOTONE — only `raise_floors` writes them, and only upward —
    /// so a branch that raises a floor raises it for the whole rest of the
    /// function (a path-insensitive over-approximation, fail closed).
    floors: HeapFloors,
}

impl TaintEnv {
    fn new() -> Self {
        Self {
            bindings: HashMap::new(),
            pc_taint: TaintLabel::Public,
            continuation_taint: TaintLabel::Public,
            try_exits: 0,
            exit_taint: TaintLabel::Public,
            break_taint: TaintLabel::Public,
            break_envs: Vec::new(),
            continue_envs: Vec::new(),
            diverged: false,
            region_of: HashMap::new(),
            region_taint: HashMap::new(),
            next_region: 0,
            floors: HeapFloors::CLEAN,
        }
    }

    /// Raise the heap floors (never lowers either) — see the HEAP FLOOR block
    /// comment for what each label means.
    fn raise_floors(&mut self, floors: HeapFloors) {
        self.floors = self.floors.lub(floors);
    }

    /// S2 — a non-@Public value was written into linear memory. The written
    /// label is joined with the effective pc: a store that only happens under
    /// a secret branch leaks that branch through memory too.
    fn note_memory_write(&mut self, value_label: TaintLabel) {
        if HEAP_FLOOR_AFTER_STORE {
            let written = value_label.lub(self.effective_pc());
            if written > TaintLabel::Public {
                self.raise_floors(HeapFloors {
                    raw_load: written,
                    typed_read: TaintLabel::Public,
                });
            }
        }
    }

    /// S6 (typed side) — a write whose ADDRESS is not @Public: `a[i] = 1` with
    /// a @Secret `i` stores a @Public value, but WHICH element changed is the
    /// secret, and a later read of `a` — typed (`a[0]`) or raw — recovers it
    /// (verified end-to-end: `sigil forge` returns 1 byte for secret 40 and 0
    /// bytes for 41). Both floors rise, because the observation is the memory
    /// image, not the value.
    fn note_secret_address_write(&mut self, address_label: TaintLabel) {
        if HEAP_FLOOR_AFTER_STORE {
            let written = address_label.lub(self.effective_pc());
            if written > TaintLabel::Public {
                self.raise_floors(HeapFloors {
                    raw_load: written,
                    typed_read: written,
                });
            }
        }
    }

    /// S7 — a non-@Public value was written through a PROJECTED place (`a[i] =
    /// s`, `r.f = s`). The checker labels the place's ROOT name, but records
    /// and arrays are reference-semantic: `let b = a; a[0] = s; b[0]` reads the
    /// secret back through `b`, which no rebind reaches (verified end-to-end on
    /// main at ae026aec and on round 2: `sigil forge` returned 42 bytes for
    /// secret 42 and 7 for 7). Raising the typed-read floor is alias-blind,
    /// hence sound without an alias analysis. `value_label` already carries
    /// the pc (the caller joins it), so a @Public write under a secret branch
    /// raises the floor too. FAILURE DIRECTION: fail closed and imprecise —
    /// every LATER typed read in the function is floored, including reads of
    /// aggregates the write provably did not touch.
    fn note_typed_place_write(&mut self, value_label: TaintLabel) {
        if HEAP_FLOOR_TYPED_WRITE_TYPED_READS {
            let written = value_label.lub(self.effective_pc());
            if written > TaintLabel::Public {
                self.raise_floors(HeapFloors {
                    raw_load: written,
                    typed_read: written,
                });
            }
        }
    }

    /// S4 — a non-@Public value was written through a RAW store, whose address
    /// the checker does not verify: it may sit inside a live typed aggregate,
    /// so typed reads are floored too (S2 already floors the raw loads).
    ///
    /// `written_label` is the lub of the store's VALUE **and** ADDRESS operands
    /// (S6, see the block comment): which cell a raw store touched is part of
    /// the memory image a later raw load observes, so a @Public byte written at
    /// a @Secret-derived address is a @Secret write. Callers pass the join over
    /// ALL operands rather than indexing one, so a missing operand cannot
    /// silently drop the floor (fail closed).
    fn note_raw_store(&mut self, written_label: TaintLabel) {
        self.note_memory_write(written_label);
        if HEAP_FLOOR_RAW_STORE_TYPED_READS {
            let written = written_label.lub(self.effective_pc());
            if written > TaintLabel::Public {
                self.raise_floors(HeapFloors {
                    raw_load: written,
                    typed_read: written,
                });
            }
        }
    }

    /// S1 — control passed through a host boundary that writes guest memory
    /// at the bump pointer: an extern call, or a call whose callee may make
    /// one. Everything the host wrote is @Internal at best.
    fn note_ffi_boundary(&mut self) {
        if HEAP_FLOOR_AFTER_FFI {
            self.raise_floors(HeapFloors {
                raw_load: TaintLabel::Internal,
                typed_read: TaintLabel::Public,
            });
        }
    }

    fn lookup(&self, name: &str) -> TaintLabel {
        // B1: the name is hashed into both maps, a record's fields are folded (`label`) and every
        // candidate region's taint is read, so a lookup costs a step per region and per
        // `NAME_BYTES_PER_STEP` bytes of the name beyond the node's own.
        charge_steps(name_steps(name));
        let value = self
            .bindings
            .get(name)
            .map(|b| b.label())
            .unwrap_or(TaintLabel::Public);
        // M6 — fold the pointed-to regions' current taint. This is what
        // makes an alias see a secret stored through a sibling pointer. Every
        // candidate region counts (a local rebound on one path of a merge
        // has several): fail closed. M6 PROVENANCE (round 9): a pointer into
        // ANY region also folds UNKNOWN's taint — a write this function could
        // not attribute may have landed in its buffer (address-blind, like
        // the floors). A local with no region is not a pointer and folds
        // neither.
        let region = self
            .region_of
            .get(name)
            .map(|regions| {
                charge_steps(regions.len());
                let unknown = self
                    .region_taint
                    .get(&UNKNOWN_REGION)
                    .copied()
                    .unwrap_or(TaintLabel::Public);
                regions
                    .iter()
                    .filter_map(|r| self.region_taint.get(r))
                    .copied()
                    .fold(unknown, TaintLabel::lub)
            })
            .unwrap_or(TaintLabel::Public);
        value.lub(region)
    }

    /// M6 ADDRESS LABEL (round 10) — the label of a pointer's BITS. `lookup`
    /// is the CONFLATED label, the binding joined with the contents the
    /// regions hold, and every consumer reads it (fail closed: a pointer
    /// handed to a sink, a callee or an operator may be dereferenced there).
    /// Two questions are about the bits alone: WHICH cell a raw access
    /// touches (CT006 — the access pattern is the address, never what the
    /// cell holds), and what a `let` or an assignment DECLARES a pointer's
    /// own label to be (the contents stay in its regions and come back
    /// through `lookup`). Until round 10 both read the conflated label, so
    /// the second `store8` into a buffer holding a `@SecretCT` byte was
    /// `T025` and `let q: i64 @Public = out + 1` after such a store was
    /// `T001` — the buffer's contents masquerading as the pointer's bits.
    ///
    /// `Some` for exactly the shapes an address is built from: a scalar local
    /// (its binding alone, @Public when unbound as `lookup` reads it; a
    /// heap-resident local is a typed read of its bytes and has no bits apart
    /// from them), an integer or boolean literal (a `str` literal is a typed
    /// read of static data), the arithmetic and bitwise operators (`+ - * & |
    /// << >>`: the bits of
    /// the result are a function of the bits of the operands, and the
    /// operand CT rules still fire from `compute_expr_taint`) and
    /// `ct_select` (a branch-free choice carries the selector's bits and
    /// both candidates'). `None` for every other shape — a load, a call, a
    /// field, a division — so the caller falls back to the conflated label
    /// it already computed: a pointer whose bits this function cannot tell
    /// from its contents is read as both (fail closed). The pc is NOT in
    /// here — `value_bits` joins it, as `compute_expr_taint` does for every
    /// label. Pure: it mints no region and emits no diagnostic, so reading it
    /// beside `compute_expr_taint` double-counts nothing and moves no region
    /// id.
    ///
    /// SOUNDNESS of binding the bits: a name bound at `address_label(v)`
    /// with regions `regions_of(v)` reads back through `lookup` as its bits
    /// joined with those regions' CURRENT taint, and region taint only ever
    /// rises within a function (`taint_region`, the merge joins, the loop
    /// fixpoint), so that read is at least the conflated label of `v` at the
    /// binding. No consumer other than the two above sees a lower label than
    /// before round 10; a `@SecretCT` PARAMETER's bits are `@SecretCT` by
    /// declaration, so a dereference of one stays CT006 — the formal kernel
    /// labels a parameter the same way, and a buffer that crosses a function
    /// boundary is a typed array (`formal.rs`, the dynamic-access class).
    fn address_label(&self, expr: &TypedExpr) -> Option<TaintLabel> {
        match &expr.kind {
            // A `str` literal is a typed read of shared static data (S11) and
            // takes the typed-read floor: no bits to read off.
            TypedExprKind::Literal(lit) => {
                (!literal_reads_static(lit)).then_some(TaintLabel::Public)
            }
            // A heap-resident local — a record, an array, a `str` — is a typed
            // read of its bytes (S4) and takes the typed-read floor: its value
            // IS its contents, so it has no bits label apart from them.
            TypedExprKind::Local(name) => (!is_heap_resident(&expr.ty)).then(|| {
                self.bindings
                    .get(name)
                    .map(|b| b.label())
                    .unwrap_or(TaintLabel::Public)
            }),
            TypedExprKind::Binary(b) => match b.op {
                crate::ast::BinaryOp::Add
                | crate::ast::BinaryOp::Sub
                | crate::ast::BinaryOp::Mul
                | crate::ast::BinaryOp::BitAnd
                | crate::ast::BinaryOp::BitOr
                | crate::ast::BinaryOp::Shl
                | crate::ast::BinaryOp::Shr => {
                    Some(self.address_label(&b.lhs)?.lub(self.address_label(&b.rhs)?))
                }
                _ => None,
            },
            TypedExprKind::Intrinsic(i) if matches!(i.kind, TypedIntrinsicKind::CtSelect) => {
                let mut bits = TaintLabel::Public;
                for arg in &i.args {
                    bits = bits.lub(self.address_label(arg)?);
                }
                Some(bits)
            }
            // Every other shape: the bits cannot be told from the contents
            // here, so the caller reads the conflated label (fail closed).
            _ => None,
        }
    }

    /// The label a value's BITS carry at this point: `address_label` joined
    /// with the effective pc — a value computed under a secret branch, or in
    /// the continuation of a secret early exit, is control-dependent on the
    /// secret whatever its operands are, exactly as `compute_expr_taint`
    /// folds the pc into every label — or `conflated`, the label
    /// `compute_expr_taint` already produced for the expression (which
    /// carries the pc), when the bits cannot be read off.
    fn value_bits(&self, expr: &TypedExpr, conflated: TaintLabel) -> TaintLabel {
        self.address_label(expr)
            .map(|bits| bits.lub(self.effective_pc()))
            .unwrap_or(conflated)
    }

    /// Mint a fresh region id for an `alloc` site.
    fn fresh_region(&mut self) -> u32 {
        let r = self.next_region;
        self.next_region += 1;
        r
    }

    /// Record (or clear) the regions a local points into. Clearing on a
    /// non-pointer rebind (an empty set) is essential — otherwise a reused
    /// name keeps a stale region and a later store would taint the wrong value.
    fn set_region(&mut self, name: &str, regions: RegionSet) {
        // B1: the name is copied and hashed; the set is moved in (a caller that copies one pays
        // for the copy, `cloned_regions`).
        charge_steps(name_steps(name));
        if regions.is_empty() {
            self.region_of.remove(name);
        } else {
            self.region_of.insert(name.to_owned(), regions);
        }
    }

    /// Raise a region's taint (a store of a tainted value into it).
    fn taint_region(&mut self, region: u32, taint: TaintLabel) {
        let slot = self
            .region_taint
            .entry(region)
            .or_insert(TaintLabel::Public);
        *slot = slot.lub(taint);
    }

    /// The M6 regions `expr` may point into — M6 PROVENANCE (round 9), TOTAL
    /// over `TypedExprKind` with no `_` arm, so a new expression kind must say
    /// where its value can point. The union over every operand of every
    /// operator, because a pointer survives arithmetic of any kind (`out | 0`
    /// and `out * 1` leaked the bit end-to-end on main), a selection
    /// (`ct_select`), a call (a callee's result may alias any pointer
    /// argument) and an aggregate (an element or field read gives back what
    /// was stored in). Every `alloc` leaf MINTS a fresh region, in the
    /// expression's left-to-right order so `loop_fixpoint`'s stable-id rule
    /// holds: a bound `alloc`'s region is the one its local keeps; an `alloc`
    /// used unbound (`store8(alloc(8), s)`) gets a region nothing else can
    /// name, which attributes the store to a buffer no sink of this function
    /// reaches. A pointer the function cannot attribute points into
    /// [`UNKNOWN_REGION`]: a raw read (the pointer was in memory), a state
    /// field (another handler may have put any pointer there), the result of a
    /// callee whose result may be such a pointer (`returns_unknown` — `get(plan,
    /// 6)`, returning a raw read, in a table-of-pointers program), of one this
    /// pass cannot name (an indirect call, a `perform`, an `ask`,
    /// a `grant` of a non-literal body, an effect handler's value) or of an
    /// extern call (the host's cell). Leaves that are no pointer contribute
    /// nothing: literals, capabilities, an actor ref, a `str` or f-string (its
    /// bytes are reached by typed reads the floors cover, never by a raw
    /// store), a region block's unit. EMPTY therefore means "no buffer this
    /// function knows of", and the raw-write arm and the call-site rule read an
    /// empty ADDRESS as UNKNOWN: a store at a bare constant, or through an
    /// integer, is unattributed (fail closed). The region still bounds neither
    /// the packed LENGTH the host reads nor an offset that leaves its buffer
    /// (HF-1 discloses both).
    fn regions_of(&mut self, expr: &TypedExpr, program: &TypedProgram) -> RegionSet {
        // B1: a node visited, as in `compute_expr_taint`, and each union costs a step per region
        // it carries (`union_regions`): a match walks its scrutinee once per arm.
        charge_steps(1usize.saturating_add(node_name_steps(expr)));
        let mut regions = RegionSet::new();
        match &expr.kind {
            TypedExprKind::Literal(_)
            | TypedExprKind::CapRestrict(_)
            | TypedExprKind::CapSplit(_)
            | TypedExprKind::CapDraw(_)
            | TypedExprKind::Mint(_)
            | TypedExprKind::Send(_)
            | TypedExprKind::Spawn(_)
            | TypedExprKind::Region(_)
            | TypedExprKind::FString(_) => {}
            TypedExprKind::Local(name) => {
                charge_steps(name_steps(name));
                if let Some(known) = self.region_of.get(name) {
                    charge_steps(known.len());
                    regions.extend(known.iter().copied());
                }
            }
            TypedExprKind::StateField(_)
            | TypedExprKind::ExternCall(_)
            | TypedExprKind::Ask(_)
            | TypedExprKind::Perform(_)
            | TypedExprKind::Handle(_)
            | TypedExprKind::ClauseHandle(_) => {
                regions.insert(UNKNOWN_REGION);
            }
            TypedExprKind::Call(c) => {
                // What the result points into is the callee's to say
                // (`returns_pointer`, `returns_unknown`: its return expressions'
                // provenance, transitive over the call graph). A pointer result
                // may alias any argument and may be a buffer the callee allocated
                // — minted fresh here, stable per pass like every mint — and an
                // integer result (`poke(out)` returning a count) points nowhere,
                // so it does not fold the regions of the buffers it was handed.
                // A name the summaries lack takes the program-wide bound, which
                // returns a pointer of unknown provenance (fail closed).
                let summary = call_summary(&c.callee, program);
                if summary.returns_pointer {
                    for arg in &c.args {
                        union_regions(&mut regions, self.regions_of(arg, program));
                    }
                    regions.insert(self.fresh_region());
                }
                if summary.returns_unknown {
                    regions.insert(UNKNOWN_REGION);
                }
            }
            TypedExprKind::IndirectCall(c) => {
                if let Some(known) = self.region_of.get(&c.callee_local) {
                    charge_steps(known.len());
                    regions.extend(known.iter().copied());
                }
                for arg in &c.args {
                    union_regions(&mut regions, self.regions_of(arg, program));
                }
                regions.insert(UNKNOWN_REGION);
            }
            TypedExprKind::Grant(g) => {
                union_regions(&mut regions, self.regions_of(&g.body, program));
                regions.insert(UNKNOWN_REGION);
            }
            TypedExprKind::Intrinsic(i) => match intrinsic_memory(&i.kind) {
                IntrinsicMemory::RawRead => {
                    regions.insert(UNKNOWN_REGION);
                }
                IntrinsicMemory::RawWrite
                | IntrinsicMemory::CheckedWrite
                | IntrinsicMemory::Inert => {
                    if matches!(i.kind, TypedIntrinsicKind::Alloc) {
                        regions.insert(self.fresh_region());
                    } else {
                        for arg in &i.args {
                            union_regions(&mut regions, self.regions_of(arg, program));
                        }
                    }
                }
            },
            TypedExprKind::ResultCtor(r) => {
                union_regions(&mut regions, self.regions_of(&r.value, program))
            }
            TypedExprKind::EnumConstruct(e) => {
                for field in &e.fields {
                    union_regions(&mut regions, self.regions_of(field, program));
                }
            }
            TypedExprKind::Try(t) => {
                union_regions(&mut regions, self.regions_of(&t.value, program))
            }
            TypedExprKind::Binary(b) => {
                union_regions(&mut regions, self.regions_of(&b.lhs, program));
                union_regions(&mut regions, self.regions_of(&b.rhs, program));
            }
            TypedExprKind::RecordConstruct(r) => {
                for (_, field) in &r.fields {
                    union_regions(&mut regions, self.regions_of(field, program));
                }
            }
            TypedExprKind::FieldAccess(f) => {
                union_regions(&mut regions, self.regions_of(&f.object, program))
            }
            TypedExprKind::ArrayLit(a) => {
                for element in &a.elements {
                    union_regions(&mut regions, self.regions_of(element, program));
                }
            }
            TypedExprKind::Index(i) => {
                union_regions(&mut regions, self.regions_of(&i.array, program));
                union_regions(&mut regions, self.regions_of(&i.index, program));
            }
            TypedExprKind::Slice(s) => {
                union_regions(&mut regions, self.regions_of(&s.array, program));
                if let Some(start) = &s.start {
                    union_regions(&mut regions, self.regions_of(start, program));
                }
                if let Some(end) = &s.end {
                    union_regions(&mut regions, self.regions_of(end, program));
                }
            }
            TypedExprKind::ClosureConstruct(c) => {
                for cap in &c.captures {
                    if let Some(known) = self.region_of.get(&cap.name) {
                        charge_steps(known.len());
                        regions.extend(known.iter().copied());
                    }
                }
            }
            TypedExprKind::Borrow(b) => {
                union_regions(&mut regions, self.regions_of(&b.inner, program))
            }
            TypedExprKind::Resume(r) => {
                union_regions(&mut regions, self.regions_of(&r.value, program))
            }
            TypedExprKind::Declassify(d) => {
                union_regions(&mut regions, self.regions_of(&d.value, program))
            }
            TypedExprKind::DeclassifyCt(d) => {
                union_regions(&mut regions, self.regions_of(&d.value, program))
            }
        }
        regions
    }

    fn lookup_field(&self, name: &str, field: &str) -> TaintLabel {
        // B1: both names are hashed.
        charge_steps(name_steps(name).saturating_add(name_steps(field)));
        match self.bindings.get(name) {
            Some(TaintBinding::Record(fields)) => {
                fields.get(field).copied().unwrap_or(TaintLabel::Public)
            }
            Some(TaintBinding::Scalar(t)) => *t,
            None => TaintLabel::Public,
        }
    }

    fn bind(&mut self, name: &str, taint: TaintLabel) {
        // B1: the name is copied and hashed.
        charge_steps(name_steps(name));
        self.bindings
            .insert(name.to_owned(), TaintBinding::Scalar(taint));
    }

    fn bind_record(&mut self, name: &str, fields: HashMap<String, TaintLabel>) {
        let binding = TaintBinding::Record(fields);
        // B1: the name is copied and hashed, and every field was built and hashed into the map.
        charge_steps(name_steps(name).saturating_add(binding.weight()));
        self.bindings.insert(name.to_owned(), binding);
    }

    fn effective_pc(&self) -> TaintLabel {
        self.pc_taint.lub(self.continuation_taint)
    }

    fn child_scope(&self) -> Self {
        charge_env(self);
        Self {
            bindings: self.bindings.clone(),
            pc_taint: self.pc_taint,
            continuation_taint: self.continuation_taint,
            try_exits: self.try_exits,
            exit_taint: self.exit_taint,
            break_taint: self.break_taint,
            break_envs: Vec::new(),
            continue_envs: Vec::new(),
            diverged: false,
            // M6 regions are FUNCTION-scoped, not block-scoped: a pointer bound
            // outside a branch keeps its region (and that region's accumulated
            // taint) inside, so a child scope inherits all three. `next_region`
            // carries forward so a fresh `alloc` in the child cannot collide
            // with a region the parent already minted.
            region_of: self.region_of.clone(),
            region_taint: self.region_taint.clone(),
            next_region: self.next_region,
            // The heap floors are function-scoped and monotone: a child scope
            // starts at the parent's floors (bytes written before the scope
            // are still reachable inside it).
            floors: self.floors,
        }
    }
}

/// Join a per-variable binding across two control-flow paths — the least upper bound, so a taint
/// present on EITHER path is preserved at the merge and can never be lowered by the other path
/// (SC-T1). Records join field-by-field; a field absent on one side takes that side's overall
/// label as a sound floor.
fn join_binding(a: &TaintBinding, b: &TaintBinding) -> TaintBinding {
    match (a, b) {
        (TaintBinding::Record(fa), TaintBinding::Record(fb)) => {
            // Each side's overall label is folded at most once (B1): folded again for every field
            // the other side lacks, a join of records with different fields was quadratic.
            let (mut whole_a, mut whole_b) = (None, None);
            let mut out = HashMap::new();
            for k in fa.keys().chain(fb.keys()) {
                let la = match fa.get(k) {
                    Some(label) => *label,
                    None => *whole_a.get_or_insert_with(|| a.label()),
                };
                let lb = match fb.get(k) {
                    Some(label) => *label,
                    None => *whole_b.get_or_insert_with(|| b.label()),
                };
                out.insert(k.clone(), la.lub(lb));
            }
            TaintBinding::Record(out)
        }
        _ => TaintBinding::Scalar(a.label().lub(b.label())),
    }
}

/// Replace `env.bindings` with the join of several branch-result maps, keeping ONLY names that
/// existed in `pre` (bindings introduced inside a branch do not escape it — SC-T2). Each surviving
/// name's taint is the lub over every branch; a branch that never rebound the name contributes its
/// pre-branch value. `branches` must be non-empty.
fn merge_branch_bindings(
    env: &mut TaintEnv,
    pre: &HashMap<String, TaintBinding>,
    branches: &[HashMap<String, TaintBinding>],
) {
    let mut merged = HashMap::with_capacity(pre.len());
    for (name, pre_b) in pre {
        let mut acc = branches[0].get(name).unwrap_or(pre_b).clone();
        for br in &branches[1..] {
            acc = join_binding(&acc, br.get(name).unwrap_or(pre_b));
        }
        merged.insert(name.clone(), acc);
    }
    env.bindings = merged;
}

/// Join `pre`, `base`, and every env in `others` (all restricted to `pre`'s names, SC-T2), returning
/// the lub. `pre` is ALWAYS a floor: for the fixpoint it is the zero-iteration path (the loop body
/// may not run, so the pre-loop state survives — SC-T3); for the break-join `head ⊒ pre` already, so
/// flooring is a harmless no-op there. A name missing from an env contributes its `pre` value.
fn join_envs_into(
    base: &HashMap<String, TaintBinding>,
    others: &[ExitSnapshot],
    pre: &HashMap<String, TaintBinding>,
) -> HashMap<String, TaintBinding> {
    let mut out = HashMap::with_capacity(pre.len());
    for (name, pre_b) in pre {
        let mut acc = join_binding(pre_b, base.get(name).unwrap_or(pre_b));
        for o in others {
            acc = join_binding(&acc, o.bindings.get(name).unwrap_or(pre_b));
        }
        out.insert(name.clone(), acc);
    }
    out
}

/// Join the M6 region map across control-flow paths, restricted to `names` (the
/// bindings live BEFORE the merged construct, SC-T2 — a pointer `let`-bound
/// inside a block does not escape it). A local's candidate set is the UNION
/// over `floor` (the path that skips the merged code: the pre-loop map for a
/// loop head's zero-iteration path and the head itself at the loop exit; EMPTY
/// for an `if`/`match`, whose arms each started from the pre-branch map and so
/// carry it for every name they did not rebind), the fall-through path `base`
/// and every path in `others` (`continue`s at a loop head, `break`s at its
/// exit, the further arms of a branch). So a pointer rebound to another region
/// on ONE path is attributed to every candidate at every later store and read
/// — fail closed: never fewer candidates than any path that reaches the merge.
/// A name absent from a path's map is unregioned on that path and contributes
/// nothing; a name absent from every path is dropped (unregioned).
fn join_regions(
    floor: &RegionMap,
    base: &RegionMap,
    others: &[&RegionMap],
    names: &HashMap<String, TaintBinding>,
) -> RegionMap {
    let mut out = RegionMap::with_capacity(names.len());
    for name in names.keys() {
        let mut acc: RegionSet = floor.get(name).cloned().unwrap_or_default();
        if let Some(regions) = base.get(name) {
            acc.extend(regions.iter().copied());
        }
        for o in others {
            if let Some(regions) = o.get(name) {
                acc.extend(regions.iter().copied());
            }
        }
        if !acc.is_empty() {
            out.insert(name.clone(), acc);
        }
    }
    out
}

/// The region map after an `if`/`match`: the union over the arms that FALL
/// THROUGH to the code after it (each arm's map started from the pre-branch
/// map, so a name no arm rebound keeps its region through them; a name every
/// arm rebound loses the pre-branch region, exactly as its binding does). With
/// no falling-through arm the code after is unreachable and the caller keeps
/// the pre-branch map.
fn merge_branch_regions(arms: &[RegionMap], names: &HashMap<String, TaintBinding>) -> RegionMap {
    match arms.split_first() {
        Some((first, rest)) => {
            let rest: Vec<&RegionMap> = rest.iter().collect();
            join_regions(&RegionMap::new(), first, &rest, names)
        }
        None => RegionMap::new(),
    }
}

/// `regions_of`'s union of an operand's candidate regions into the node's: a step per region
/// carried (B1).
fn union_regions(regions: &mut RegionSet, more: RegionSet) {
    charge_steps(more.len());
    regions.extend(more);
}

/// A copy of a region set, a step per region (B1).
fn cloned_regions(regions: &RegionSet) -> RegionSet {
    charge_steps(regions.len());
    regions.clone()
}

/// Pointwise lub of two region-taint maps (a region absent from one side is
/// @Public there). Region taint only ever rises, so this is the join a
/// back-edge needs.
fn join_region_taint(
    a: &HashMap<u32, TaintLabel>,
    b: &HashMap<u32, TaintLabel>,
) -> HashMap<u32, TaintLabel> {
    let mut out = a.clone();
    for (region, taint) in b {
        let slot = out.entry(*region).or_insert(TaintLabel::Public);
        *slot = slot.lub(*taint);
    }
    out
}

fn apply_restore(map: &mut HashMap<String, TaintBinding>, name: &str, old: &Option<TaintBinding>) {
    match old {
        Some(b) => {
            map.insert(name.to_owned(), b.clone());
        }
        None => {
            map.remove(name);
        }
    }
}

/// `apply_restore` for the region map: the outer region set comes back
/// (`Some`), or a name that had none outside is unregioned again (`None`).
fn apply_restore_region(map: &mut RegionMap, name: &str, old: &Option<RegionSet>) {
    match old {
        Some(regions) => {
            map.insert(name.to_owned(), regions.clone());
        }
        None => {
            map.remove(name);
        }
    }
}

/// Restore the outer bindings for names a block lexically shadowed (task #252, root cause 3). A
/// `let x` inside a block shadows any outer `x` and is dropped at block end; because `TaintEnv` is
/// one flat map with no scope stack, the shadow overwrites the outer entry, so a merge would keep
/// the (higher) shadow taint and reject a safe program. Restoring the captured outer value —
/// `Some(b)` for a shadow, `None` for a genuinely new name that must be removed — fixes that.
///
/// The restore also applies to any `break`/`continue` envs CAPTURED DURING this block (the slices
/// from `break_base`/`continue_base`): a shadow is out of scope at the loop exit / head those envs
/// flow to, so the value they carry for a shadowed name must be the OUTER binding, not the shadow.
/// Without this a `while c { y = 0; let y = s; break; }` captures the inner `y = s` and false-rejects
/// on the outer (public) `y`.
///
/// The M6 region set is restored alongside the binding (round 7): the shadow's
/// region on the outer name after the block let a secret stored through the
/// OUTER pointer before the block read back clean at the return.
fn restore_shadowed(
    env: &mut TaintEnv,
    shadowed: Vec<Shadow>,
    break_base: usize,
    continue_base: usize,
) {
    // B1: each shadow is put back in the environment and in every snapshot taken in the block.
    let copies = 1usize
        .saturating_add(env.break_envs.len().saturating_sub(break_base))
        .saturating_add(env.continue_envs.len().saturating_sub(continue_base));
    for shadow in shadowed.into_iter().rev() {
        charge_steps(copies.saturating_mul(shadow.weight()));
        apply_restore(&mut env.bindings, &shadow.name, &shadow.binding);
        apply_restore_region(&mut env.region_of, &shadow.name, &shadow.region);
        for be in env.break_envs[break_base..].iter_mut() {
            apply_restore(&mut be.bindings, &shadow.name, &shadow.binding);
            apply_restore_region(&mut be.region_of, &shadow.name, &shadow.region);
        }
        for ce in env.continue_envs[continue_base..].iter_mut() {
            apply_restore(&mut ce.bindings, &shadow.name, &shadow.binding);
            apply_restore_region(&mut ce.region_of, &shadow.name, &shadow.region);
        }
    }
}

/// The names a pattern binds (for restoring an arm-scoped pattern binding that collides with an
/// outer variable — task #252, root cause 3). Mirrors `bind_pattern_taint`.
fn pattern_bound_names(pattern: &crate::type_check::TypedPattern) -> Vec<String> {
    use crate::type_check::TypedPattern;
    let mut out = Vec::new();
    match pattern {
        TypedPattern::Binding(name) => out.push(name.clone()),
        TypedPattern::EnumVariant { bindings, .. } => {
            for (name, _) in bindings {
                out.push(name.clone());
            }
        }
        TypedPattern::Array {
            elem_binds, rest, ..
        } => {
            for (name, _) in elem_binds {
                if let Some(name) = name {
                    out.push(name.clone());
                }
            }
            if let Some((Some(rest_name), _)) = rest {
                out.push(rest_name.clone());
            }
        }
        TypedPattern::Literal(_) | TypedPattern::Range { .. } | TypedPattern::Wildcard => {}
    }
    out
}

/// Bounded fixpoint for a loop's control-flow join (SC-T3, X-T2). A loop body may run ZERO times, so
/// the state after the loop is the least fixpoint of `I = pre ⊔ body(I) ⊔ continue-paths(I)`: the
/// LUB of the pre-loop (zero-iteration) state, the fall-through effect of every iteration, and the
/// state at each `continue` (which jumps back to the head). The taint lattice is finite, so this
/// converges (for all-@Public code — the whole compiler — the first pass already converges).
///
/// Each pass reports into its own sink: the body is re-run to propagate second-order taint (`x = y;
/// y = secret` needs a second pass before `x` is seen as secret), and only the FINAL pass's
/// diagnostics count. That pass started from the returned head — the soundest point, since every
/// taint that can reach the body across iterations is present there — so it is the caller's one
/// real diagnostic pass, returned as a `FinalPass` instead of walked again (IR-03: the walk again
/// at every level made a body nested n loops deep cost at least 2^n walks). The caller separately
/// folds in the `break` paths for the loop EXIT.
///
/// `run_body` runs the loop body against a scratch env (binding the loop variable and, for `while`,
/// re-deriving the guard's pc-taint from the current head). Only names present in `pre` survive into
/// the returned maps — loop-body-local names do not escape (SC-T2). The bound is sized to the state:
/// each non-converging pass raises ≥1 component by ≥1 lattice step, and every component is finite
/// (see the bound at the end of the loop). It fails LOUD in debug and CLOSED in release (top-taint)
/// if convergence is somehow not reached.
///
/// The loop-carried state is everything a back-edge can change that the next iteration observes:
/// the bindings (task #252), the heap floors (BUG-2 — an FFI call or a secret store late in
/// iteration N precedes a load early in iteration N+1) and, since round 7, the M6 region facts.
/// Without the last, each pass rebuilt its env with NO regions and the caller's real pass walked the
/// body ONCE with every pointer local in its PRE-loop region, so `let mut q = alloc(8); while i < 2
/// { store8(q, s & 1); q = out; i = i + 1; }` then `return out << 32 | 1` attributed both stores to
/// the fresh region and `sigil forge` printed the bit (the round-6 review's q5, `00` / `01` on main;
/// the same body inside a callee was already closed by the flow-INsensitive S5 rooted scan).
fn loop_fixpoint(
    site: usize,
    pre: &TaintEnv,
    pc_taint: TaintLabel,
    continuation_taint: TaintLabel,
    mut run_body: impl FnMut(&mut TaintEnv, &mut Vec<Diagnostic>),
) -> (LoopHead, Option<FinalPass>) {
    let names = &pre.bindings;
    let mut head = LoopHead {
        bindings: pre.bindings.clone(),
        floors: pre.floors,
        region_of: pre.region_of.clone(),
        region_taint: pre.region_taint.clone(),
        next_region: pre.next_region,
        exits: TaintLabel::Public,
        breaks: TaintLabel::Public,
    };
    // IR-03 review — WARM START: a loop walked again in this body walk (an enclosing loop's next
    // pass) starts from the head it last converged to, joined with this walk's pre-loop state,
    // instead of from the pre-loop state alone. That head is the least fixpoint for the start it
    // was computed from; when this walk's start is at or above that one in every component the
    // transfer function reads (`LoopStart`: the pre-loop state, the pc and the continuation), this
    // walk's least fixpoint is at or above it too, and iterating from it reaches that fixpoint —
    // the same final pass, the same diagnostics — in fewer passes. The premise is CHECKED, not
    // assumed (round 2, R2), and it does fail: an enclosing fixpoint's passes only rise, but a loop
    // inside a closure built in a `while` guard is entered from that guard's evaluation at the
    // loop's entry, which sees the pre-loop state, after it was entered from evaluations that saw
    // the loop-carried state (round 3), so its starts fall as well as rise. A head is taken only
    // when `LoopStart::at_or_below` confirms it.
    // FAILURE DIRECTION: a missing head, or one whose start is not at or below this one, is a cold
    // start — the walk this replaced, costing passes, never soundness.
    let start = LoopStart::of(pre, pc_taint, continuation_taint);
    if let Some(warm) = warm_loop_head(site, &start) {
        head = LoopHead {
            bindings: join_envs_into(&warm.bindings, &[], names),
            floors: head.floors.lub(warm.floors),
            region_of: join_regions(&pre.region_of, &warm.region_of, &[], names),
            region_taint: join_region_taint(&pre.region_taint, &warm.region_taint),
            next_region: pre.next_region.max(warm.next_region),
            exits: warm.exits,
            breaks: warm.breaks,
        };
    }
    let mut passes: usize = 0;
    loop {
        let mut env = TaintEnv::new();
        env.bindings = head.bindings.clone();
        env.pc_taint = pc_taint;
        // W8: an iteration after the first runs only when no earlier one left the function; F2:
        // and when no earlier one broke.
        env.continuation_taint = continuation_taint.lub(head.exits).lub(head.breaks);
        env.floors = head.floors;
        env.region_of = head.region_of.clone();
        env.region_taint = head.region_taint.clone();
        // STABLE REGION IDS: every pass — and the caller's real pass, which starts from the same
        // `next_region` — mints a body `alloc`'s region at the SAME id, so all iterations'
        // allocations at one site share one region (the join over iterations: sound, and the one
        // counted cost of this rule — a pointer allocated in the body reads the taint an earlier
        // iteration stored through the same site's pointer). Letting the ids run on would add a
        // fresh `region_taint` key every pass and the fixpoint could never be reached.
        env.next_region = pre.next_region;
        let mut pass_diagnostics = Vec::new();
        note_loop_body_visit();
        charge_env(&env);
        run_body(&mut env, &mut pass_diagnostics);
        // I' = pre ⊔ fall-through(I) ⊔ (⊔ continue paths), restricted to pre's names (SC-T2). The
        // join with `pre` (never dropped) is the zero-iteration path (SC-T3); the continue paths are
        // the iterations that jumped back to the head early via `continue`. The regions join the
        // same way — a local's candidate set is the UNION over the paths — and the region taint is
        // monotone, so the body's end state already holds every store on any path through it.
        let continue_regions: Vec<&RegionMap> =
            env.continue_envs.iter().map(|c| &c.region_of).collect();
        let next = LoopHead {
            bindings: join_envs_into(&env.bindings, &env.continue_envs, names),
            floors: head.floors.lub(env.floors),
            region_of: join_regions(&pre.region_of, &env.region_of, &continue_regions, names),
            region_taint: join_region_taint(&head.region_taint, &env.region_taint),
            next_region: head.next_region.max(env.next_region),
            exits: head.exits.lub(env.exit_taint),
            breaks: head.breaks.lub(env.break_taint),
        };
        // CONVERGED when the next pass would start exactly where this one did (`starts_like`): it
        // would repeat this walk, so this pass is the fixpoint's final one. `next_region` is not
        // compared — no pass starts from it — so a body that only mints regions converges in one
        // pass (IR-03: comparing it forced a repeat at every allocating level, 3^n walks).
        if next.starts_like(&head, continuation_taint) {
            remember_warm_loop_head(site, start, &next);
            return (
                next,
                Some(FinalPass {
                    env,
                    diagnostics: pass_diagnostics,
                }),
            );
        }
        head = next;
        passes += 1;
        // BOUND, sized to the state. Bindings: ≤ names × 4 levels; floors: 2 × 4; region taint:
        // ≤ regions × 4; region sets: ≤ names × regions elements; the exits label (W8): 4; the
        // breaks label (F2): 4.
        // `head.next_region` is the number of
        // regions the state can ever name (ids are stable, so one pass mints them all); it is re-read
        // every pass, so a walk that only reaches a further `alloc` later can only widen the bound.
        let names_n = names.len();
        let regions_n = head.next_region as usize;
        let max_iters = names_n
            .saturating_mul(4)
            .saturating_add(8)
            .saturating_add(regions_n.saturating_mul(4))
            .saturating_add(names_n.saturating_mul(regions_n))
            .saturating_add(4)
            .saturating_add(4)
            .saturating_add(4);
        if passes >= max_iters {
            break;
        }
    }
    // Unreachable given the size-scaled bound; a hit means a monotonicity bug. Fail LOUD in debug,
    // and fail CLOSED in release: top-taint every pre name, both floors and every region the loop
    // can name, so nothing is under-tainted (X-T2).
    debug_assert!(
        false,
        "taint loop fixpoint did not converge within {passes} iterations"
    );
    let top = LoopHead {
        bindings: names
            .keys()
            .map(|k| (k.clone(), TaintBinding::Scalar(TaintLabel::Secret)))
            .collect(),
        floors: HeapFloors {
            raw_load: TaintLabel::Secret,
            typed_read: TaintLabel::Secret,
        },
        region_taint: (0..head.next_region)
            .chain(std::iter::once(UNKNOWN_REGION))
            .map(|r| (r, TaintLabel::Secret))
            .collect(),
        region_of: head.region_of,
        next_region: head.next_region,
        exits: TaintLabel::Secret,
        breaks: TaintLabel::Secret,
    };
    (top, None)
}

/// IR-03 — the final pass of a converged loop fixpoint: its end state and its diagnostics.
struct FinalPass {
    env: TaintEnv,
    diagnostics: Vec<Diagnostic>,
}

impl LoopHead {
    /// Whether a pass from `self` would start exactly where a pass from `other` did (IR-03): the
    /// state a pass installs — the bindings, the floors, the region map, the continuation (the
    /// enclosing `continuation` joined with the exits and breaks labels, so a rise in either that
    /// an enclosing continuation already holds changes nothing a pass sees: IR-03 review), and the
    /// region taint compared as a map in which an absent region is @Public, as every reader of it
    /// treats one. `next_region` is not installed: every pass mints from the pre-loop id. A pass
    /// is a function of its start state, so two passes from equal starts walk alike.
    fn starts_like(&self, other: &LoopHead, continuation: TaintLabel) -> bool {
        self.bindings == other.bindings
            && self.floors == other.floors
            && self.region_of == other.region_of
            && continuation.lub(self.exits).lub(self.breaks)
                == continuation.lub(other.exits).lub(other.breaks)
            && self
                .region_taint
                .keys()
                .chain(other.region_taint.keys())
                .all(|region| {
                    self.region_taint
                        .get(region)
                        .copied()
                        .unwrap_or(TaintLabel::Public)
                        == other
                            .region_taint
                            .get(region)
                            .copied()
                            .unwrap_or(TaintLabel::Public)
                })
    }
}

/// IR-03 — the diagnostic pass over a loop body after its fixpoint. A converged fixpoint's final
/// pass started from the head this pass starts from, under the same pc and continuation and
/// minting region ids from the same pre-loop id, so it IS this pass: install its end state and
/// report its diagnostics instead of walking the body again. A fixpoint that hit its bound has no
/// such pass (its head is the fail-closed top), and the body is walked from that head. The running
/// `?`-exit counter stays monotone across the install (it is only ever compared within one walk).
fn finish_loop_body(
    env: &mut TaintEnv,
    final_pass: Option<FinalPass>,
    diagnostics: &mut Vec<Diagnostic>,
    walk: impl FnOnce(&mut TaintEnv, &mut Vec<Diagnostic>),
) {
    match final_pass {
        Some(pass) => {
            let try_exits = env.try_exits;
            *env = pass.env;
            env.try_exits = env.try_exits.saturating_add(try_exits);
            diagnostics.extend(pass.diagnostics);
        }
        None => {
            note_loop_body_visit();
            charge_env(env);
            walk(env, diagnostics);
        }
    }
}

thread_local! {
    /// IR-03 review — what the current walk of one function body has learned about its loops
    /// (`LoopCache`). `None` outside a body walk: nothing is remembered, and every loop is walked
    /// cold, as before the cache existed.
    static LOOP_CACHE: RefCell<Option<LoopCache>> = const { RefCell::new(None) };
}

/// IR-03 review — one body walk's memory of its loops. A loop nested in another is walked again
/// by every pass of the loop around it, and each of those walks restarted its own fixpoint cold,
/// so a nest whose every level needs a confirming pass still cost an exponential number of walks
/// after IR-03 (the review's nests with a secret `return` or `?` innermost, and with a local
/// declared one level up). Two facts per loop statement, keyed by its address, which stays alive
/// for the whole walk `BodyWalkScope` bounds: the head its fixpoint last converged to, with the
/// start it was computed from (`warm_loop_head`), and its most recent recorded walks, at most
/// `LOOP_MEMO_WALKS_PER_SITE`, each with the environment it began in (`recall_loop_walk`).
#[derive(Default)]
struct LoopCache {
    /// How many loop statements are being walked now. Only a loop walked inside another can be
    /// walked again in this body walk, so only such a loop's walks are recorded.
    active: usize,
    sites: HashMap<usize, LoopSite>,
}

#[derive(Default)]
struct LoopSite {
    /// The head the loop's fixpoint last converged to, with the start it was computed from.
    warm: Option<(LoopStart, LoopHead)>,
    /// The loop statement's most recent recorded walks with distinct entries, at most
    /// `LOOP_MEMO_WALKS_PER_SITE`, the most recently used last (`recall_loop_walk`). Keeping every
    /// walk cost 3 GB on a 1,228-line nest (round 2, S1); keeping only the latest made a loop whose
    /// entries cycle miss on every switch (round 3, F1).
    recent: Vec<LoopWalk>,
}

/// How many recorded walks a loop site keeps (IR-03 review, round 3, F1). A loop inside a closure
/// built in a `while` guard is entered from the guard's evaluation at the loop's entry and from its
/// evaluations at every pass and at the head, and those entries take three states: the entry
/// evaluation's (the pre-loop state, with the closure's regions minted before the loop fixes the
/// region id its passes mint from, so they take other ids), the first pass's (the passes' region
/// ids, the pre-loop labels) and every later evaluation's (the loop-carried labels). Each walk of
/// the `while` around it cycles through all three. Keeping one walk missed on every switch (round
/// 2's S1 made that nest 14 to 21 times slower), and keeping two still missed once per cycle
/// (measured: 9,799 walks at depth 10). Three replays every repeat: measured equal to keeping every
/// walk on that nest (2,557 at depth 10), with the memo bounded to three entry and exit
/// environments per site.
const LOOP_MEMO_WALKS_PER_SITE: usize = 3;

/// What a loop's fixpoint starts from besides its body (round 2, R2): the pre-loop state and the
/// pc and continuation its passes run under. Every input of the passes' transfer function is one
/// of these or is computed from them, so a fixpoint whose start lies at or below another's lies
/// at or below that other's fixpoint (`loop_fixpoint`'s warm start).
struct LoopStart {
    bindings: HashMap<String, TaintBinding>,
    floors: HeapFloors,
    region_of: RegionMap,
    region_taint: HashMap<u32, TaintLabel>,
    next_region: u32,
    pc_taint: TaintLabel,
    continuation_taint: TaintLabel,
}

impl LoopStart {
    fn of(pre: &TaintEnv, pc_taint: TaintLabel, continuation_taint: TaintLabel) -> Self {
        Self {
            bindings: pre.bindings.clone(),
            floors: pre.floors,
            region_of: pre.region_of.clone(),
            region_taint: pre.region_taint.clone(),
            next_region: pre.next_region,
            pc_taint,
            continuation_taint,
        }
    }

    /// Whether `self` lies at or below `other` in every component: each binding (`a` is at or
    /// below `b` when joining them gives `b`), the floors, each region set (a subset), each
    /// region's taint (an absent region is @Public), the pc and the continuation; and the passes
    /// mint region ids from the same pre-loop id, so both name the same regions. A name `self`
    /// binds and `other` does not, or bindings of different kinds, answer no. FAILURE DIRECTION:
    /// every doubt answers no, which costs a cold start.
    fn at_or_below(&self, other: &LoopStart) -> bool {
        let below = |a: TaintLabel, b: TaintLabel| a.lub(b) == b;
        self.next_region == other.next_region
            && below(self.pc_taint, other.pc_taint)
            && below(self.continuation_taint, other.continuation_taint)
            && self.floors.lub(other.floors) == other.floors
            && self.bindings.iter().all(|(name, binding)| {
                other
                    .bindings
                    .get(name)
                    .is_some_and(|theirs| join_binding(binding, theirs) == *theirs)
            })
            && self.region_of.iter().all(|(name, regions)| {
                other
                    .region_of
                    .get(name)
                    .is_some_and(|theirs| regions.is_subset(theirs))
            })
            && self.region_taint.iter().all(|(region, taint)| {
                below(
                    *taint,
                    other
                        .region_taint
                        .get(region)
                        .copied()
                        .unwrap_or(TaintLabel::Public),
                )
            })
    }
}

/// IR-03 review — one walk of a loop statement: the environment it began in and what it left.
struct LoopWalk {
    entry: LoopEnvState,
    exit: LoopEnvState,
    diagnostics: Vec<Diagnostic>,
    /// How many `?` exits the walk checked (`TaintEnv::try_exits` is a running count).
    try_exits: u32,
}

/// The part of a `TaintEnv` a loop statement's walk reads and writes. Left out: the running
/// `?`-exit count (only its rise belongs to the walk, and `LoopWalk` keeps that) and the
/// enclosing loop's `break`/`continue` collectors, which a loop statement sets aside and puts
/// back untouched.
#[derive(Clone, PartialEq)]
struct LoopEnvState {
    bindings: HashMap<String, TaintBinding>,
    pc_taint: TaintLabel,
    continuation_taint: TaintLabel,
    exit_taint: TaintLabel,
    break_taint: TaintLabel,
    diverged: bool,
    region_of: RegionMap,
    region_taint: HashMap<u32, TaintLabel>,
    next_region: u32,
    floors: HeapFloors,
}

impl LoopEnvState {
    fn of(env: &TaintEnv) -> Self {
        Self {
            bindings: env.bindings.clone(),
            pc_taint: env.pc_taint,
            continuation_taint: env.continuation_taint,
            exit_taint: env.exit_taint,
            break_taint: env.break_taint,
            diverged: env.diverged,
            region_of: env.region_of.clone(),
            region_taint: env.region_taint.clone(),
            next_region: env.next_region,
            floors: env.floors,
        }
    }

    fn install(&self, env: &mut TaintEnv) {
        env.bindings = self.bindings.clone();
        env.pc_taint = self.pc_taint;
        env.continuation_taint = self.continuation_taint;
        env.exit_taint = self.exit_taint;
        env.break_taint = self.break_taint;
        env.diverged = self.diverged;
        env.region_of = self.region_of.clone();
        env.region_taint = self.region_taint.clone();
        env.next_region = self.next_region;
        env.floors = self.floors;
    }
}

/// One walk of one function body: it gets an empty `LoopCache`, and whatever was there is put back
/// when the walk ends (an early return or a panic included). So no walk reads what another learned
/// — a `@Flow` instantiation, an S10 round and every cloned body start empty — and no key outlives
/// the node it names. Its count starts where the function's earlier walks in this pass left it and
/// is kept for the next (`FUNCTION_STEPS`, S1): every walk of one function draws on one budget
/// (`TAINT_WORK_LIMIT`).
struct BodyWalkScope {
    function: String,
    outer: Option<LoopCache>,
    outer_steps: Option<u64>,
}

impl BodyWalkScope {
    fn enter(function: &str) -> Self {
        let taken = FUNCTION_STEPS.with(|tally| {
            tally
                .borrow()
                .as_ref()
                .and_then(|tally| tally.get(function).copied())
                .unwrap_or(0)
        });
        Self {
            function: function.to_owned(),
            outer: LOOP_CACHE.with(|cache| cache.replace(Some(LoopCache::default()))),
            outer_steps: TAINT_STEPS.with(|steps| steps.replace(Some(taken))),
        }
    }

    /// The steps the function has taken over its walks in this pass so far, this one included,
    /// recorded under `walk` while `taint_steps_per_walk` measures.
    fn steps(&self, walk: &str) -> u64 {
        let taken = TAINT_STEPS.with(|steps| steps.get().unwrap_or(0));
        TAINT_STEP_RECORDS.with(|records| {
            if let Some(records) = records.borrow_mut().as_mut() {
                records.push((walk.to_owned(), taken));
            }
        });
        taken
    }
}

impl Drop for BodyWalkScope {
    fn drop(&mut self) {
        let taken = TAINT_STEPS.with(|steps| steps.get().unwrap_or(0));
        let function = std::mem::take(&mut self.function);
        FUNCTION_STEPS.with(|tally| {
            if let Some(tally) = tally.borrow_mut().as_mut() {
                tally.insert(function, taken);
            }
        });
        let outer = self.outer.take();
        LOOP_CACHE.with(|cache| *cache.borrow_mut() = outer);
        let outer_steps = self.outer_steps;
        TAINT_STEPS.with(|steps| steps.set(outer_steps));
    }
}

thread_local! {
    /// IR-03 (owner, 2026-11-11) — the steps the function being walked has taken over its walks
    /// in this pass (`charge_steps`); `None` outside a body walk, where nothing is counted or
    /// capped.
    static TAINT_STEPS: Cell<Option<u64>> = const { Cell::new(None) };
    /// IR-03 review round 4 (S1) — the steps each function has taken over every walk of it in the
    /// current pass, by name: its `@Flow` instantiations, its S10 rounds and its diagnostic walk.
    /// Armed by `CallSummaryScope` for one pass. `None` outside a pass, where each walk counts from
    /// zero and is capped alone. Keyed by name, as the call summaries key the functions the source
    /// defines (a lifted closure is walked inside the walk of the function that builds it, on that
    /// function's budget): functions sharing a name would share a budget (FAILURE DIRECTION:
    /// refused sooner, never later).
    static FUNCTION_STEPS: RefCell<Option<HashMap<String, u64>>> = const { RefCell::new(None) };
    /// Test instrumentation: armed by `taint_steps_per_walk`, each body walk and its function's
    /// steps so far.
    static TAINT_STEP_RECORDS: RefCell<Option<Vec<(String, u64)>>> = const { RefCell::new(None) };
    /// IR-03 review round 5 — the steps the current pass has taken over all its work, walks and
    /// the work outside them (`charge_steps`); armed by `CallSummaryScope`, `None` outside a pass.
    static PASS_STEPS: Cell<Option<u64>> = const { Cell::new(None) };
    /// IR-03 review round 5 — the units of outside-walk work not yet making a whole step
    /// (`OUTSIDE_WORK_PER_STEP`); reset when a pass is armed, so equal passes count equally.
    static OUTSIDE_UNITS: Cell<u64> = const { Cell::new(0) };
    /// Test instrumentation: armed by `taint_steps_per_pass`, each pass's total.
    static TAINT_PASS_RECORDS: RefCell<Option<Vec<u64>>> = const { RefCell::new(None) };
    /// Test instrumentation: the steps a pass is armed with as already taken
    /// (`taint_pass_starting_at`); zero everywhere else.
    static PASS_PRELOAD: Cell<u64> = const { Cell::new(0) };
    /// Test instrumentation: whether a pass keys and charges each lifted closure by the name the
    /// type checker gave it (`taint_pass_keying_closures_by_name`); `false` everywhere else.
    static CLOSURE_KEYING_PLANT: Cell<bool> = const { Cell::new(false) };
}

/// IR-03 (owner, 2026-11-11) — THE COMPILE-WORK BUDGET: the most steps (`charge_steps`) the walks
/// of one function may take together in one pass before it is refused (S009): its `@Flow`
/// instantiations, its S10 rounds and its diagnostic walk (`FUNCTION_STEPS`; review round 4, S1).
/// Sized from the corpus on 2026-11-11 (review round 4) and re-measured on 2026-11-12, after the
/// T3 review charged the names a node binds (B1) and a step per 8 bytes of a name (S1), its
/// closure shapes on 2026-11-13, after the review's second round charged a closure's name at a
/// fixed width (B-1; the certified source builds no closure the pass sees, and the two tracked
/// files whose closures reach it take at most 82 steps a function), and the corpus again on
/// 2026-11-16, on main after car T2 landed: over the 505 of the 658 tracked `.sigil` files that
/// reach the taint pass when each is compiled alone (the other 153 stop earlier; the self-hosted
/// modules among them are covered by the composed source) and the composed certified source, the
/// heaviest function takes 147,028 steps (the certified source's `cv_walk_stmts`: 142,310 when
/// round 4 sized the limit, 145,969 after the review's charges and before main's self-hosted
/// changes; outside it none passes 17,133, the stdlib's `json::skip_value`), so the limit is about
/// 13.6 times that. The shapes the reviews found lie
/// far past it, counted with the limits lifted: loops nested through `while`-guard closures take
/// 5,952,520 steps at depth 14 (1,486,182 at depth 12, under it; 5,772,324 and 1,441,154 with
/// each closure's name charged at its own length), a 12-link assignment chain at
/// every level 20,988,527 at depth 48 (33,939,265 with its locals declared before the nest), a
/// pointer with 500 candidate regions copied 100 times and then branched on 500 times 25,637,460,
/// 30 names of 25,000 bytes branched on 800 times 75,404,754, and the depth-12 guard nest with a
/// closure of 4,000 parameters in its innermost loop 42,757,292 (1,254,855 while bound names were
/// uncharged: 22.9 s, 18 µs a step). A step costs 0.07 to 1.47 µs on the debug build in every
/// shape measured, these and the corpus alike (1.47 for a record's fields named with 7 bytes, the
/// most a name shorter than `NAME_BYTES_PER_STEP` adds; round 4's 1.3 µs held only for names of a
/// few bytes, S1), so a function that will be refused stops within about 3 s. Public for the
/// tests that pin it, hidden from the API.
#[doc(hidden)]
pub const TAINT_WORK_LIMIT: u64 = 2_000_000;

/// IR-03 review round 5 (the owner's compilation cap) — THE COMPILATION BUDGET: the most steps one
/// pass over a compilation may take in all: every function's walks (`TAINT_WORK_LIMIT` caps each)
/// and the work outside them, charged in the same unit (`OUTSIDE_WORK_PER_STEP`): the call-summary
/// pass (`call_summaries`: a share per function per visit of its closure's worklists, and a unit
/// per name its sort, its callers lists and its scans compare, look up or copy and per node its
/// scans visit), the facts read once about the whole program (`PassFacts`) and the `@Flow`
/// prefixes (`check_function`). Past it the pass analyses no further function and refuses the
/// compilation (S010). The pass's total does not depend on the order the functions are defined in
/// when the functions the source defines have distinct names (the T3 review, B4:
/// `call_summaries_visiting`; with closures keyed by where their literals stand and their names
/// charged at a fixed width since its second round, B-1: `keyed_scans`), so neither does this
/// verdict. Two functions sharing a name (a generic's instance and a free function, a method and a
/// free function, spelled alike) share no summary, in any order: the name is left out of the
/// summaries, and every call naming it takes the program-wide bound (the review's third round, B1,
/// NC-2). A call by that name is still walked against the first of them in program order
/// (`find_function`, as the search it replaced was), with that function's parameter labels and
/// `@Flow`, so such a program's total can follow the order they are defined in, and so can its
/// verdict (the final review's B3, OPEN: tests/attack/KNOWN_GAPS.md, "A call by a name two
/// functions share is walked against the first one defined"). The formal
/// projection's re-run is a pass of its own, counted alike (`flow_call_instantiations`). Sized
/// from the corpus on 2026-11-12, after the fifth review (F2) took the whole-program scan out of
/// the pass, and re-measured after the T3 review made the closure a worklist (B4) and charged a
/// step per 8 bytes of a name (S1), on 2026-11-13 after its third round charged the copies of the
/// names the summaries file (B2), and on 2026-11-16, on main after car T2 landed: the heaviest
/// compilation is the composed certified source, 2,027,406 steps in its one pass (1,044,723 in
/// walks, the rest its call-summary pass and its facts; 2,023,681 before main's self-hosted
/// changes); the heaviest tracked file outside it, the stdlib's `json`, takes 77,170 in each of its
/// two passes (505 of the 658 tracked files reach the taint pass when each is compiled alone). So
/// the limit is about 22 times the certified source; it was sized at 10.6 times when the
/// whole-program scan still cost the certified source 2.7 M steps. A step costs at most 1.47 µs on
/// the debug build in every shape measured (a record's fields named with 7 bytes; steps outside
/// walks cost 0.47 to 0.55 µs), so a pass that will be refused stops within about 66 s, and a
/// program the formal projection re-runs within twice that. (The review measured 107.6 s before
/// S1, with names of 63 bytes at 2.36 µs a step.) The self-hosted taint pass
/// (`selfhost/taint_check.sigil`) has neither budget and needs none: no product binary runs it (the
/// CLI, MCP and serve crates reference neither the seed nor the self-hosted sources, and the
/// compiler includes them only in `formal.rs`'s test module), and it runs only in tests, on the
/// certified source and the differential corpora. Public for the tests that pin it, hidden from
/// the API.
#[doc(hidden)]
pub const TAINT_COMPILATION_WORK_LIMIT: u64 = 45_000_000;

/// Charge `n` steps to the function being walked. A STEP is the unit the budget counts, chosen so
/// that the analysis's time is at most a constant per step on every shape measured (IR-03 review
/// round 4, B1): one statement or expression node visited (`check_stmt`, `compute_expr_taint`,
/// `regions_of`), and one unit of every collection the walk copies, joins, compares or folds —
/// a binding, a record field, a candidate region, a region's taint, a diagnostic, and
/// `NAME_BYTES_PER_STEP` bytes of every name it hashes or copies. Counting environment ENTRIES
/// (round 3) was not enough: a record binding is as costly as its fields, a region set as its
/// regions and a name as its bytes, and every branch copies and merges the whole environment, so
/// shapes of a few thousand steps ran for minutes.
fn charge_steps(n: usize) {
    let n = n as u64;
    let in_walk = TAINT_STEPS.with(|steps| match steps.get() {
        Some(taken) => {
            steps.set(Some(taken.saturating_add(n)));
            true
        }
        None => false,
    });
    // Round 5: every step counts toward the pass's total. Outside any walk the work is counted in
    // units of which `OUTSIDE_WORK_PER_STEP` make a step, the remainder carried.
    let pass_steps = if in_walk {
        n
    } else {
        OUTSIDE_UNITS.with(|units| {
            let total = units.get().saturating_add(n);
            units.set(total % OUTSIDE_WORK_PER_STEP);
            total / OUTSIDE_WORK_PER_STEP
        })
    };
    PASS_STEPS.with(|steps| {
        if let Some(taken) = steps.get() {
            steps.set(Some(taken.saturating_add(pass_steps)));
        }
    });
}

/// IR-03 review round 5 — how many units of the work done outside any walk make one step: a node
/// the call-summary pass's scans visit, a name or provenance they copy or compare, one function's
/// share of a visit of its closure, a copy of a `@Flow` prefix. Measured on the debug build such a
/// unit costs 0.12 to 0.14 µs (the T3 review: the worklists over call chains and rings of 4,045 to
/// 9,990 functions and 4,990 helpers with their callers; 0.16 µs in round 5's rounds, up to 0.32
/// in the one whole-program scan the fifth review took out of the pass), where a walk step costs
/// 0.07 to 1.47 µs, so four units make a step of 0.47 to 0.55 µs: the owner's "a step costs about
/// the same time wherever it is spent".
const OUTSIDE_WORK_PER_STEP: u64 = 4;

/// IR-03 review round 4 (B1) — how many bytes of a name one step pays to hash, compare or copy.
/// A name shorter than this costs nothing beyond its node or entry. The T3 review (S1): 64 until
/// then, and a step over a name of up to 63 bytes cost up to 2.36 µs on the debug build where one
/// over a short name cost 1.28 (a record's 1,000 fields branched on 1,000 times), about 18 ns a
/// byte the step did not pay for; at 8 the most a name below the unit adds is 0.19 µs a step (1.47
/// µs with 7-byte names), and a longer one pays for its bytes (0.30 µs a step at 63). Public for
/// the tests that pin it, hidden from the API.
#[doc(hidden)]
pub const NAME_BYTES_PER_STEP: usize = 8;

/// The steps beyond its node's or entry's own that hashing, comparing or copying `name` costs.
fn name_steps(name: &str) -> usize {
    name.len() / NAME_BYTES_PER_STEP
}

/// The T3 review, round 2 (B-1) — the bytes a lifted closure's lift counter is charged for,
/// whatever its digits. The type checker names a closure `{module}::__closure_{N}`, N the order it
/// lifted the closure in, which follows the order the functions are defined in: charged at their
/// own length, the digits made the compilation budget's verdict near a limit follow that order
/// (`abcdefghij::__closure_9` cost 2 steps, `abcdefghij::__closure_10` 3). Twenty bytes is the
/// most a 64-bit counter prints, so no counter costs more than it is charged.
const CLOSURE_COUNTER_BYTES: usize = 20;

/// The steps beyond its node's or entry's own that hashing, comparing or copying a lifted
/// closure's name costs (`name_steps`), its counter charged at `CLOSURE_COUNTER_BYTES` whatever
/// its digits: a function of the module's name alone, never of the order the closure was lifted
/// in. Under the plant (`taint_pass_keying_closures_by_name`, tests only) the name's own length.
fn closure_name_steps(name: &str) -> usize {
    if closures_keyed_by_name() {
        return name_steps(name);
    }
    let stem = name.trim_end_matches(|byte: char| byte.is_ascii_digit());
    stem.len().saturating_add(CLOSURE_COUNTER_BYTES) / NAME_BYTES_PER_STEP
}

/// Charge the environment once: what copying, joining or comparing it costs — a step per binding
/// (`TaintBinding::weight`), per region set and each of its regions, per region taint, and per
/// `NAME_BYTES_PER_STEP` bytes of every name. The work a loop pass, a branch merge, a match arm, a
/// `break`/`continue` snapshot, a closure's environment and a child scope each do over the whole
/// environment; computing the sum costs less than the copy it pays for.
fn charge_env(env: &TaintEnv) {
    let bindings = env
        .bindings
        .iter()
        .map(|(name, binding)| name_steps(name).saturating_add(binding.weight()))
        .fold(0, usize::saturating_add);
    let regions = env
        .region_of
        .iter()
        .map(|(name, regions)| (1 + name_steps(name)).saturating_add(regions.len()))
        .fold(0, usize::saturating_add);
    charge_steps(
        1usize
            .saturating_add(bindings)
            .saturating_add(regions)
            .saturating_add(env.region_taint.len()),
    );
}

/// Charge one copy of `diagnostics` (a loop walk recorded or replayed): a step per diagnostic and
/// per `NAME_BYTES_PER_STEP` bytes of its message, which can quote a name of any length (B1).
fn charge_diagnostics(diagnostics: &[Diagnostic]) {
    charge_steps(
        diagnostics
            .iter()
            .map(|diagnostic| 1 + diagnostic.message().len() / NAME_BYTES_PER_STEP)
            .fold(0, usize::saturating_add),
    );
}

/// T2 review round 5 (F1) — how many items of a cheap linear scan (a parameter's `@Flow` flag) one
/// step pays for. A function with fewer parameters costs nothing beyond its node.
const SCAN_ITEMS_PER_STEP: usize = 64;

/// Whether `f` has a `@Flow` position: a scan of its parameters, a step per `SCAN_ITEMS_PER_STEP`
/// of them, made at every `let` and every call (F1: 41 and 62 µs a step with 50,000 parameters).
fn has_flow_position(f: &TypedFunction) -> bool {
    charge_steps(f.params.len() / SCAN_ITEMS_PER_STEP);
    f.ret_flow || f.params.iter().any(|p| p.flow)
}

/// IR-03 review round 5 — the most bytes of a name a message quotes (`name_excerpt`).
const NAME_EXCERPT_BYTES: usize = 64;

/// IR-03 review round 5 — a name as a message repeated for every finding quotes it: whole when it
/// is at most `NAME_EXCERPT_BYTES` bytes, else its first bytes up to a character boundary and an
/// ellipsis, so a copy costs a bounded number of steps. The names it quotes are qualified (`tool::f`);
/// the longest of a `@Flow` function in the corpus is 20 bytes (`json::skip_key_colon`).
fn name_excerpt(name: &str) -> std::borrow::Cow<'_, str> {
    if name.len() <= NAME_EXCERPT_BYTES {
        return std::borrow::Cow::Borrowed(name);
    }
    let mut end = NAME_EXCERPT_BYTES;
    while !name.is_char_boundary(end) {
        end -= 1;
    }
    std::borrow::Cow::Owned(format!("{}…", &name[..end]))
}

/// IR-03 review round 4 (B1) — the steps the names an expression node carries cost each time it
/// is visited: what the walk hashes or copies for the node itself, its operands being nodes of
/// their own. A `Local` or `StateField` name is charged where it is looked up (`lookup`,
/// `regions_of`). Total over `TypedExprKind` with no `_` arm, so a new kind must say what its
/// names cost.
fn node_name_steps(expr: &TypedExpr) -> usize {
    fn all<'a>(names: impl IntoIterator<Item = &'a str>) -> usize {
        names
            .into_iter()
            .map(name_steps)
            .fold(0, usize::saturating_add)
    }
    match &expr.kind {
        TypedExprKind::Literal(_)
        | TypedExprKind::Local(_)
        | TypedExprKind::StateField(_)
        | TypedExprKind::Intrinsic(_)
        | TypedExprKind::ResultCtor(_)
        | TypedExprKind::Try(_)
        | TypedExprKind::Binary(_)
        | TypedExprKind::ArrayLit(_)
        | TypedExprKind::Index(_)
        | TypedExprKind::Slice(_)
        | TypedExprKind::Borrow(_)
        | TypedExprKind::Grant(_)
        | TypedExprKind::Resume(_)
        | TypedExprKind::Declassify(_)
        | TypedExprKind::DeclassifyCt(_)
        | TypedExprKind::FString(_) => 0,
        TypedExprKind::Call(c) => name_steps(&c.callee),
        TypedExprKind::IndirectCall(c) => name_steps(&c.callee_local),
        TypedExprKind::ExternCall(e) => name_steps(&e.extern_name),
        TypedExprKind::EnumConstruct(e) => name_steps(&e.enum_name),
        TypedExprKind::Send(s) => all([s.target.as_str(), &s.actor, &s.handler]),
        TypedExprKind::Ask(a) => all([a.target.as_str(), &a.actor, &a.handler]),
        TypedExprKind::Spawn(s) => name_steps(&s.actor),
        TypedExprKind::RecordConstruct(r) => {
            all(std::iter::once(r.type_name.as_str())
                .chain(r.fields.iter().map(|(f, _)| f.as_str())))
        }
        TypedExprKind::FieldAccess(f) => name_steps(&f.field),
        TypedExprKind::CapRestrict(c) => all([c.cap.as_str(), &c.restriction_name]),
        TypedExprKind::CapSplit(c) => name_steps(&c.cap),
        TypedExprKind::CapDraw(c) => name_steps(&c.cap),
        TypedExprKind::Mint(m) => {
            all(std::iter::once(m.cap_name.as_str()).chain(m.authority_var.as_deref()))
        }
        // B-1: the closure's name at a fixed width (`closure_name_steps`), its captures' at theirs.
        TypedExprKind::ClosureConstruct(c) => closure_name_steps(&c.synthesized_name)
            .saturating_add(all(c.captures.iter().map(|capture| capture.name.as_str()))),
        TypedExprKind::Handle(h) => all(h.effects.iter().map(String::as_str)),
        TypedExprKind::Perform(p) => all([p.effect.as_str(), &p.op]),
        TypedExprKind::ClauseHandle(c) => all(c.clauses.iter().flat_map(|clause| {
            [clause.effect.as_str(), &clause.op]
                .into_iter()
                .chain(clause.binders.iter().map(String::as_str))
        })),
        TypedExprKind::Region(r) => name_steps(&r.name),
    }
}

/// Whether the function being walked has run past `TAINT_WORK_LIMIT`, or the pass past
/// `TAINT_COMPILATION_WORK_LIMIT`. Once it has, every statement and expression returns at once
/// (`check_stmt`, `compute_expr_taint`), so the walk ends as its recursion unwinds, and its owner
/// refuses the function (S009) or the compilation (S010), or, for an S10 round, takes the top
/// floors. FAILURE DIRECTION: nothing an abandoned walk computed is trusted.
fn steps_exhausted() -> bool {
    TAINT_STEPS.with(|steps| steps.get().is_some_and(|taken| taken > TAINT_WORK_LIMIT))
        || pass_exhausted()
}

/// Whether the current pass has run past `TAINT_COMPILATION_WORK_LIMIT` (round 5); never outside a
/// pass.
fn pass_exhausted() -> bool {
    PASS_STEPS.with(|steps| {
        steps
            .get()
            .is_some_and(|taken| taken > TAINT_COMPILATION_WORK_LIMIT)
    })
}

/// IR-03 review round 5 — the refusal of a compilation whose pass ran past
/// `TAINT_COMPILATION_WORK_LIMIT`, reported once, at the start of the source as the other
/// whole-compilation limits are (S004, S006).
fn compilation_budget_refusal() -> Diagnostic {
    Diagnostic::error(
        codes::S010,
        format!(
            "taint analysis of this compilation stopped at its work budget of \
             {TAINT_COMPILATION_WORK_LIMIT} steps (S010): its functions together, with the analysis \
             of its call graph, need more work than the analysis allows; split the program into \
             separate compilations"
        ),
        Some(Span::default()),
    )
}

/// The T3 review (S2, N3) — every taint pass `run` arms starts `taken` steps into its compilation
/// budget (at most the whole budget), so a small program reaches `TAINT_COMPILATION_WORK_LIMIT`
/// where a large one would, and a test can count what the pass does after it: the pins that the
/// scans, the walks and the loop over the functions stop at the limit. It can only make a pass
/// refuse sooner, never later. TEST INSTRUMENTATION, not an API: nothing in the compiler calls it.
#[doc(hidden)]
pub fn taint_pass_starting_at<T>(taken: u64, run: impl FnOnce() -> T) -> T {
    let outer =
        PASS_PRELOAD.with(|preload| preload.replace(taken.min(TAINT_COMPILATION_WORK_LIMIT)));
    let result = run();
    PASS_PRELOAD.with(|preload| preload.set(outer));
    result
}

/// The T3 review, round 2 (B-1) — THE PLANT: every taint pass `run` arms keys and charges each
/// lifted closure by the name the type checker gave it, `{module}::__closure_{N}` with N its lift
/// counter, as the pass did before round 3 (`closure_name_steps`, `keyed_scans`), so the tests that
/// require a closure program to cost one total in every definition order can show that their
/// comparison detects the difference those names made. TEST INSTRUMENTATION, not an API: nothing
/// in the compiler calls it.
#[doc(hidden)]
pub fn taint_pass_keying_closures_by_name<T>(run: impl FnOnce() -> T) -> T {
    let outer = CLOSURE_KEYING_PLANT.with(|plant| plant.replace(true));
    let result = run();
    CLOSURE_KEYING_PLANT.with(|plant| plant.set(outer));
    result
}

/// Whether the plant is armed (`taint_pass_keying_closures_by_name`, tests only).
fn closures_keyed_by_name() -> bool {
    CLOSURE_KEYING_PLANT.with(Cell::get)
}

/// IR-03 — every function-body walk `run` makes through the taint pass, each with its function's
/// steps over all its walks in the pass so far (S1), so a function's last record is its total:
/// the diagnostic walk of each function (by its name) and S10's actor-floor walks (`S10 <name>`).
/// TEST INSTRUMENTATION, not an API: it sizes `TAINT_WORK_LIMIT` against the corpus, and nothing
/// in the compiler calls it.
#[doc(hidden)]
pub fn taint_steps_per_walk<T>(run: impl FnOnce() -> T) -> (T, Vec<(String, u64)>) {
    let outer = TAINT_STEP_RECORDS.with(|records| records.replace(Some(Vec::new())));
    let result = run();
    let records = TAINT_STEP_RECORDS
        .with(|records| records.replace(outer))
        .unwrap_or_default();
    (result, records)
}

/// IR-03 review round 5 — the total steps of every pass `run` makes through the taint pass, in
/// order: the diagnostic pass, the S10 rounds and call-summary pass inside it, and the formal
/// projection's re-run when `run` reaches it. TEST INSTRUMENTATION, not an API: it sizes
/// `TAINT_COMPILATION_WORK_LIMIT` against the corpus, and nothing in the compiler calls it.
#[doc(hidden)]
pub fn taint_steps_per_pass<T>(run: impl FnOnce() -> T) -> (T, Vec<u64>) {
    let outer = TAINT_PASS_RECORDS.with(|records| records.replace(Some(Vec::new())));
    let result = run();
    let records = TAINT_PASS_RECORDS
        .with(|records| records.replace(outer))
        .unwrap_or_default();
    (result, records)
}

/// A loop statement's cache key: its address, alive for the whole body walk.
fn loop_site(stmt: &TypedStmt) -> usize {
    std::ptr::from_ref(stmt) as usize
}

/// The head `site`'s fixpoint last converged to in this body walk, if the start it was computed
/// from lies at or below `start` (see the warm start in `loop_fixpoint`).
fn warm_loop_head(site: usize, start: &LoopStart) -> Option<LoopHead> {
    LOOP_CACHE.with(|cache| {
        cache
            .borrow()
            .as_ref()
            .and_then(|cache| cache.sites.get(&site))
            .and_then(|site| site.warm.as_ref())
            .filter(|(from, _)| from.at_or_below(start))
            .map(|(_, head)| head.clone())
    })
}

fn remember_warm_loop_head(site: usize, start: LoopStart, head: &LoopHead) {
    LOOP_CACHE.with(|cache| {
        if let Some(cache) = cache.borrow_mut().as_mut() {
            cache.sites.entry(site).or_default().warm = Some((start, head.clone()));
        }
    });
}

/// What `recall_loop_walk` found.
enum LoopRecall {
    /// An earlier walk began in this exact environment, and its effect is now installed.
    Replayed,
    /// Walk the loop, recording the walk under this entry state when there is one.
    Walk(Option<LoopEnvState>),
}

/// IR-03 review — MEMO: a loop statement whose recorded walk began in an environment equal to
/// this one, in every field the walk reads (`LoopEnvState`), left exactly what this walk would.
/// The walk is a function of that state, the statement, the function and the program, all the
/// same here; the program-wide tables it reads are armed once per check and do not change; and
/// the one table it writes, the `@Flow` call-site recorder, keeps a join that an equal walk
/// cannot raise. So the recorded end state, diagnostics and `?`-exit count are installed instead
/// of walking it again. Only the site's `LOOP_MEMO_WALKS_PER_SITE` most recent distinct walks are
/// kept (rounds 2 and 3, S1 and F1). A replay still needs an equal entry, so that stays exact; it
/// loses no replay where a site's entries cycle among at most that many states, as they do in every
/// nest measured. A site's entries do not only rise: a loop inside a closure built in a `while`
/// guard is entered low again after it was entered high (`LOOP_MEMO_WALKS_PER_SITE`). FAILURE
/// DIRECTION: no cache, or no equal entry among the kept walks, walks the loop — time, not
/// soundness.
fn recall_loop_walk(
    site: usize,
    env: &mut TaintEnv,
    diagnostics: &mut Vec<Diagnostic>,
) -> LoopRecall {
    LOOP_CACHE.with(|cache| {
        let mut cache = cache.borrow_mut();
        let Some(cache) = cache.as_mut() else {
            return LoopRecall::Walk(None);
        };
        if cache.active == 0 {
            return LoopRecall::Walk(None);
        }
        let entry = LoopEnvState::of(env);
        let Some(site) = cache.sites.get_mut(&site) else {
            return LoopRecall::Walk(Some(entry));
        };
        let Some(at) = site.recent.iter().position(|walk| walk.entry == entry) else {
            return LoopRecall::Walk(Some(entry));
        };
        // The replayed walk becomes the most recently used, so an alternation keeps both.
        let walk = site.recent.remove(at);
        walk.exit.install(env);
        env.try_exits = env.try_exits.saturating_add(walk.try_exits);
        charge_diagnostics(&walk.diagnostics);
        diagnostics.extend(walk.diagnostics.iter().cloned());
        site.recent.push(walk);
        LoopRecall::Replayed
    })
}

fn remember_loop_walk(site: usize, walk: LoopWalk) {
    LOOP_CACHE.with(|cache| {
        if let Some(cache) = cache.borrow_mut().as_mut() {
            // Recorded only after a miss, so no kept walk has this entry; the least recently
            // used one makes room.
            let recent = &mut cache.sites.entry(site).or_default().recent;
            if recent.len() >= LOOP_MEMO_WALKS_PER_SITE {
                recent.remove(0);
            }
            recent.push(walk);
        }
    });
}

/// Count a loop statement's walk as active while it runs (`LoopCache::active`).
fn loop_walk_active(entering: bool) {
    LOOP_CACHE.with(|cache| {
        if let Some(cache) = cache.borrow_mut().as_mut() {
            cache.active = if entering {
                cache.active.saturating_add(1)
            } else {
                cache.active.saturating_sub(1)
            };
        }
    });
}

/// The loop-carried state at a loop head (`loop_fixpoint`): the bindings, the heap floors, the M6
/// region map and region taint, the region id the body's allocations reached — the caller's
/// real pass restarts minting at the pre-loop id so it names the same regions the passes did, and
/// continues from `next_region` after the loop — (W8) the label controlling every function
/// exit in the body, which the next iteration and the code after the loop depend on, and (F2) the
/// label controlling every `break` of the loop, which only the next iteration depends on.
#[derive(Clone, PartialEq)]
struct LoopHead {
    bindings: HashMap<String, TaintBinding>,
    floors: HeapFloors,
    region_of: RegionMap,
    region_taint: HashMap<u32, TaintLabel>,
    next_region: u32,
    exits: TaintLabel,
    breaks: TaintLabel,
}

/// Install a loop's fixpoint head as the env the real diagnostic pass over the body starts from:
/// the head's bindings, floors and region facts, minting body regions from the pre-loop id exactly
/// as the passes did (`pre_next_region`).
fn enter_loop_head(env: &mut TaintEnv, head: &LoopHead, pre_next_region: u32) {
    env.bindings = head.bindings.clone();
    env.floors = head.floors;
    env.region_of = head.region_of.clone();
    env.region_taint = head.region_taint.clone();
    env.next_region = pre_next_region;
}

/// W8 — the real pass over a loop body starts where the fixpoint passes did: with the
/// continuation raised by every function exit and (F2) every `break` the body can take (the head
/// is reached again only when no earlier iteration left or broke), and with the body's own exits
/// and breaks collected afresh.
fn begin_loop_body(env: &mut TaintEnv, outer_continuation: TaintLabel, head: &LoopHead) {
    env.continuation_taint = outer_continuation.lub(head.exits).lub(head.breaks);
    env.exit_taint = TaintLabel::Public;
    env.break_taint = TaintLabel::Public;
}

/// W8 — leaving a loop: the code after it runs only when no iteration left the function, so the
/// continuation is the pre-loop one raised by the exits inside, and the enclosing loop (or the
/// function) inherits them. Until W8 every loop arm put the pre-loop continuation back here, and a
/// `return`/`?` under a @Secret condition inside the body left no trace on the code after the
/// loop. A `break` is not carried out (F2): the code after the loop runs either way, and the
/// enclosing loop's own breaks label is put back as it was. FAILURE DIRECTION: only raises.
fn end_loop_exits(
    env: &mut TaintEnv,
    outer_continuation: TaintLabel,
    outer_exits: TaintLabel,
    outer_breaks: TaintLabel,
    head: &LoopHead,
) {
    let inside = head.exits.lub(env.exit_taint);
    env.continuation_taint = outer_continuation.lub(inside);
    env.exit_taint = outer_exits.lub(inside);
    env.break_taint = outer_breaks;
}

/// The post-loop state: bindings = head ⊔ every `break` env (a `break` jumps to the exit), and the
/// region map = head ∪ the real pass's end state ∪ every `break` path, restricted to the pre-loop
/// names (SC-T2). The region taint is monotone and already in `env`. `next_region` continues past
/// every region the body named so a later `alloc` cannot collide with one.
fn exit_loop(
    env: &mut TaintEnv,
    head: &LoopHead,
    breaks: &[ExitSnapshot],
    pre: &HashMap<String, TaintBinding>,
) {
    env.bindings = join_envs_into(&head.bindings, breaks, pre);
    let body_end = std::mem::take(&mut env.region_of);
    let break_regions: Vec<&RegionMap> = breaks.iter().map(|b| &b.region_of).collect();
    env.region_of = join_regions(&head.region_of, &body_end, &break_regions, pre);
    env.next_region = env.next_region.max(head.next_region);
}

/// The checking context of a `@Flow` call site: the `@Flow` function instance whose body was
/// being checked (`None` for ordinary functions), so a closure body checked inside an
/// instantiation records under that instantiation. The function is named by the index
/// `FlowCallInstantiations::contexts` gives its name, not by the name (the T3 review, B2): every
/// site recorded under one instantiation kept a copy of the name, 1.45 GB for 4,000 calls in a
/// closure of a function named with 100 KB.
pub type FlowContext = Option<(usize, TaintLabel)>;

/// One call site to a taint-polymorphic (`@Flow`) callee, keyed by its checking context
/// (`FlowContext`) and the call expression's span.
pub type FlowCallSite = (FlowContext, (usize, usize, u32));

/// The instantiation label every `@Flow` call site resolved to during the per-label body
/// checks: the join of all argument taints, exactly the label the call's result carries.
/// `formal.rs` projects one concrete instance of the callee per label that actually occurs,
/// so the Lean kernel checks the same instantiations the type checker did; a site that is
/// absent here falls back to the `@Secret`-seeded original, which can only over-taint.
#[derive(Clone, Debug, Default, PartialEq, Eq)]
pub struct FlowCallInstantiations {
    /// The name of every `@Flow` function whose body was checked, once each, with the index a
    /// `FlowContext` names it by.
    pub contexts: BTreeMap<String, usize>,
    pub sites: BTreeMap<FlowCallSite, TaintLabel>,
}

impl FlowCallInstantiations {
    /// The context key of the `label` instantiation of the `@Flow` function `name` (`None`, an
    /// ordinary function's, for `None`); `None` if no body of that name was checked as an
    /// instantiation, so that no site was recorded under it.
    pub fn context(&self, context: Option<(&str, TaintLabel)>) -> Option<FlowContext> {
        match context {
            None => Some(None),
            Some((name, label)) => self.contexts.get(name).map(|&index| Some((index, label))),
        }
    }

    /// The recorded instantiation for a call at `span` checked under `context`.
    pub fn label(&self, context: FlowContext, span: Span) -> Option<TaintLabel> {
        self.sites
            .get(&(context, (span.start, span.end, span.source.0)))
            .copied()
    }
}

struct FlowRecorder {
    context: FlowContext,
    contexts: BTreeMap<String, usize>,
    sites: BTreeMap<FlowCallSite, TaintLabel>,
}

thread_local! {
    /// Active only inside `flow_call_instantiations`; `None` during ordinary checking, so the
    /// diagnostic pass never pays for or depends on recording.
    static FLOW_RECORDER: RefCell<Option<FlowRecorder>> = const { RefCell::new(None) };
}

/// Name the instantiation whose body is checked next (`None` after it): its function's name is
/// stored once, at its first instantiation, and later ones find its index. Uncharged, like the copy
/// of the function each instantiation is checked on (`check_function`): three lookups per `@Flow`
/// function in a pass, each as long as its name, so linear in the source.
fn set_flow_context(context: Option<(&str, TaintLabel)>) {
    FLOW_RECORDER.with(|recorder| {
        if let Some(recorder) = recorder.borrow_mut().as_mut() {
            recorder.context = context.map(|(name, label)| {
                let index = match recorder.contexts.get(name) {
                    Some(&index) => index,
                    None => {
                        let index = recorder.contexts.len();
                        recorder.contexts.insert(name.to_owned(), index);
                        index
                    }
                };
                (index, label)
            });
        }
    });
}

/// Record the instantiation label of the `@Flow` call at `span`, under the context set last.
/// The T3 review (B2): a step per call, in both passes and whatever function is being walked,
/// where the copy of the instantiation's name this replaced was charged only when the walked
/// function had a `@Flow` position, which a closure in a `@Flow` function's body does not; and
/// the key copies an index, not the name. Charged in the diagnostic pass, where nothing is
/// recorded, too, so the formal re-run counts what that pass did.
fn record_flow_call(span: Span, label: TaintLabel) {
    charge_steps(1);
    FLOW_RECORDER.with(|recorder| {
        if let Some(recorder) = recorder.borrow_mut().as_mut() {
            let key = (recorder.context, (span.start, span.end, span.source.0));
            recorder
                .sites
                .entry(key)
                .and_modify(|existing| *existing = existing.lub(label))
                .or_insert(label);
        }
    });
}

/// Re-run the per-instantiation checks with the call-site recorder armed and return every
/// `@Flow` call site's instantiation label. Diagnostics are discarded: the caller has already
/// run `check_taints`, and a program that fails it never reaches the formal projection.
///
/// IR-03 review round 5 (the owner's point 4) — THE RE-RUN IS A PASS OF ITS OWN: it arms its own
/// totals (`CallSummaryScope`), so a compilation that reaches the projection makes two passes,
/// each capped by `TAINT_COMPILATION_WORK_LIMIT`, and its worst case is twice one pass's. It
/// cannot accept what the diagnostic pass refused: it runs only on a program that pass accepted,
/// and it makes the same walks, charged the same steps (the recorder's extra costs, a lookup of
/// the instantiation's name and an entry for each call it records, are charged in both passes),
/// so its total is the diagnostic pass's, under the limit. FAILURE DIRECTION: were it to run out, it
/// would stop like that pass, and a call it did not record stays on the callee's @Secret
/// instance in the projection (formal.rs), which can refuse more and accept nothing more.
pub fn flow_call_instantiations(program: &TypedProgram) -> FlowCallInstantiations {
    // HEAP FLOOR (S5): the same summaries this program's diagnostic pass used —
    // the recorded instantiations must come from the identical analysis.
    let _summaries = CallSummaryScope::arm(program);
    FLOW_RECORDER.with(|recorder| {
        *recorder.borrow_mut() = Some(FlowRecorder {
            context: None,
            contexts: BTreeMap::new(),
            sites: BTreeMap::new(),
        });
    });
    let mut diagnostics = Vec::new();
    'functions: for module in &program.modules {
        for function in &module.functions {
            if pass_exhausted() {
                break 'functions;
            }
            if matches!(function.kind, crate::typed_ast::TypedFunctionKind::Closure) {
                continue;
            }
            check_function(function, program, &mut diagnostics);
        }
    }
    FLOW_RECORDER.with(|recorder| {
        recorder
            .borrow_mut()
            .take()
            .map(|recorder| FlowCallInstantiations {
                contexts: recorder.contexts,
                sites: recorder.sites,
            })
            .unwrap_or_default()
    })
}

thread_local! {
    /// IR-03 — counts loop-body walks while `loop_body_visits` measures a program; `None` during
    /// ordinary checking, so the diagnostic pass never pays for or depends on it.
    static LOOP_BODY_VISITS: Cell<Option<usize>> = const { Cell::new(None) };
}

/// One walk of a loop body: a fixpoint pass, or a walk after the fixpoint (IR-03's counted
/// quantity).
fn note_loop_body_visit() {
    LOOP_BODY_VISITS.with(|visits| {
        if let Some(n) = visits.get() {
            visits.set(Some(n.saturating_add(1)));
        }
    });
}

/// IR-03 — how many loop-body walks `check_taints` makes on `program`: every fixpoint pass over a
/// body and every walk of a body after its fixpoint, a nested loop counted at each walk of the
/// body that holds it (a replayed walk, `recall_loop_walk`, walks nothing and counts nothing). A
/// loop nest's checking time is this count times the bodies' size, so a count that grows
/// exponentially with nesting depth is the compile-time blow-up the 2026-11-10 audit measured
/// (x47 from 12 to 18 nested `while`s). Diagnostics are discarded.
///
/// TEST INSTRUMENTATION, not an API (IR-03 review, F4b): it exists so tests can pin the counted
/// quantity, it runs the whole check again, and nothing in the compiler calls it.
#[doc(hidden)]
pub fn loop_body_visits(program: &TypedProgram) -> usize {
    LOOP_BODY_VISITS.with(|visits| visits.set(Some(0)));
    let _ = check_taints(program);
    LOOP_BODY_VISITS.with(Cell::take).unwrap_or(0)
}

pub fn check_taints(program: &TypedProgram) -> Result<(), Vec<Diagnostic>> {
    let mut diagnostics = Vec::new();
    // HEAP FLOOR (S5): compute the per-callee write summaries once for this
    // program; the guard clears them when this pass returns.
    let _summaries = CallSummaryScope::arm(program);

    'functions: for module in &program.modules {
        for function in &module.functions {
            // IR-03 review round 5 — the compilation budget: once the pass's total is spent (in the
            // call-summary pass, an S10 round or a walk), no further function is analysed, and the
            // compilation is refused below. FAILURE DIRECTION: what the functions already analysed
            // reported stands beside the refusal; nothing is accepted.
            if pass_exhausted() {
                break 'functions;
            }
            // Closures are checked at their construct site (see
            // `TypedExprKind::ClosureConstruct` in `compute_expr_taint`)
            // with their capture taints propagated from the enclosing
            // scope (spec §3.7, E4). Skipping them here avoids a
            // double-check with all-@Public captures that would miss
            // CT violations inside closure bodies.
            if matches!(function.kind, crate::typed_ast::TypedFunctionKind::Closure) {
                continue;
            }
            check_function(function, program, &mut diagnostics);
        }
    }
    if pass_exhausted() {
        diagnostics.push(compilation_budget_refusal());
    }

    if diagnostics.is_empty() {
        Ok(())
    } else {
        Err(diagnostics)
    }
}

/// The labels a `@Flow` signature quantifies over. `@SecretCT` is deliberately
/// absent: constant-time is a property of the CODE (branching, indexing, and
/// allocation are all restricted under it), so one body cannot satisfy both the
/// CT and non-CT disciplines. A `@SecretCT` argument to a `@Flow` parameter is
/// rejected at the call site (T030) rather than silently checked as `@Secret`.
const FLOW_INSTANTIATIONS: [TaintLabel; 3] =
    [TaintLabel::Public, TaintLabel::Internal, TaintLabel::Secret];

fn check_function(
    function: &TypedFunction,
    program: &TypedProgram,
    diagnostics: &mut Vec<Diagnostic>,
) {
    // Taint polymorphism: a `@Flow` signature promises the body is safe at EVERY
    // admissible label, so check it once per label with the `@Flow` positions
    // (parameters and, if declared, the return) instantiated to that label. This
    // is what earns the right to skip the parameter check at call sites — a body
    // that laundered a `@Flow` value into a `@Public` sink passes the `@Public`
    // instantiation but fails at `@Internal`.
    //
    // Only the FIRST failing instantiation is reported: a genuine leak fails at
    // every label, and emitting it three times would bury the signal. The label
    // is named in the message so the failing instantiation is never a guess.
    if function.ret_flow || function.params.iter().any(|p| p.flow) {
        for label in FLOW_INSTANTIATIONS {
            let mut instance = function.clone();
            for param in &mut instance.params {
                if param.flow {
                    param.taint = label;
                }
            }
            if instance.ret_flow {
                instance.ret_taint = label;
            }

            let mut instance_diagnostics = Vec::new();
            set_flow_context(Some((&function.name, label)));
            check_function_body(&instance, program, &mut instance_diagnostics);
            set_flow_context(None);
            if !instance_diagnostics.is_empty() {
                // IR-03 review round 5 — each diagnostic keeps a copy of this prefix, so it quotes a
                // bounded excerpt of the function's name (`name_excerpt`): quoting the whole name
                // made the copies grow with the name's length times the number of diagnostics, a
                // 50,000-byte name with 8,000 diagnostics held 1.4 GB, and charging the copies
                // could not bound memory they keep. Each copy is charged to the pass. FAILURE
                // DIRECTION: once the pass's total is spent the compilation is refused (S010), and
                // the remaining diagnostics are reported without the prefix.
                let prefix = format!(
                    "in the @{label:?} instantiation of taint-polymorphic `{}`: ",
                    name_excerpt(&function.name)
                );
                for diagnostic in instance_diagnostics {
                    charge_steps(1 + prefix.len() / NAME_BYTES_PER_STEP);
                    diagnostics.push(if pass_exhausted() {
                        diagnostic
                    } else {
                        diagnostic.with_message_prefix(prefix.clone())
                    });
                }
                return;
            }
        }
        return;
    }

    check_function_body(function, program, diagnostics);
}

fn check_function_body(
    function: &TypedFunction,
    program: &TypedProgram,
    diagnostics: &mut Vec<Diagnostic>,
) {
    // HEAP FLOOR (S3/S10): the entry floors — see the block comment. With S3
    // off a module function starts with a clean heap, which is exactly the
    // documented intraprocedural boundary; an actor's `init`/handler starts at
    // its actor's dispatch floors.
    let walk = BodyWalkScope::enter(&function.name);
    let mut env = function_entry_env(function, function_entry_floors(function, program));
    check_block(&function.body, &mut env, function, program, diagnostics);
    // IR-03 — the compile-work budget. FAILURE DIRECTION: a walk past the limit stopped walking, so
    // its verdict is unknown and the function is refused (S009); what it reported before it stopped
    // stands beside the refusal.
    if walk.steps(&function.name) > TAINT_WORK_LIMIT {
        diagnostics.push(Diagnostic::error(
            codes::S009,
            format!(
                "taint analysis of `{}` stopped at its work budget of {TAINT_WORK_LIMIT} steps \
                 (S009): its loops, branches and state need more work than the analysis allows; \
                 split the function, or move inner loops and branches into helper functions",
                function.name
            ),
            Some(function.span),
        ));
    }
}

/// The environment a function body is checked in: parameters and captures
/// bound at their declared taints, the heap floors at `floors`. Shared by the
/// diagnostic pass and the S10 fixpoint so both walk the SAME entry state.
fn function_entry_env(function: &TypedFunction, floors: HeapFloors) -> TaintEnv {
    let mut env = TaintEnv::new();
    env.floors = floors;
    // The T3 review (B1): every walk of the body (each `@Flow` instantiation, each S10 round, the
    // diagnostic walk) binds each parameter and capture and mints it a region, a step for each
    // (`bind` and `set_region` charge the names' bytes), as a closure's construct does.
    charge_steps(
        function
            .params
            .len()
            .saturating_add(function.captures.len())
            .saturating_mul(2),
    );

    // Bind parameters with their declared taints
    for param in &function.params {
        env.bind(&param.name, param.taint);
        // HEAP FLOOR (S2): a heap-typed parameter's bytes are ALREADY in linear
        // memory (the caller wrote them), reachable by a raw load in this body.
        if is_heap_resident(&param.ty) {
            env.note_memory_write(param.taint);
        }
        // M6 PROVENANCE (round 9): as far as this body can tell a parameter is
        // a pointer into the CALLER's memory — `tool_main`'s `input_ptr` is the
        // host's buffer — so it gets a region of its own: a store through it,
        // or through a local derived from it, taints what the parameter and
        // every pointer built from it fold, and the call site maps the region
        // onto the argument's (`taint_written_argument_regions`). A parameter
        // that is not a pointer is never a store address, so its region stays
        // @Public until an unattributed write raises UNKNOWN (a counted cost).
        // Minted before any loop, so the ids are stable across the fixpoint.
        let region = env.fresh_region();
        env.set_region(&param.name, RegionSet::from([region]));
    }
    // Bind captures
    for cap in &function.captures {
        env.bind(&cap.name, cap.taint);
        // HEAP FLOOR (S2): actor state lives in the persistent heap — same rule.
        if is_heap_resident(&cap.ty) {
            env.note_memory_write(cap.taint);
        }
        // M6 PROVENANCE (round 9): a capture is a pointer the construct site
        // holds — the same rule as a parameter, slot for slot.
        let region = env.fresh_region();
        env.set_region(&cap.name, RegionSet::from([region]));
    }
    env
}

fn check_block(
    block: &TypedBlock,
    env: &mut TaintEnv,
    current_fn: &TypedFunction,
    program: &TypedProgram,
    diagnostics: &mut Vec<Diagnostic>,
) -> Option<TaintLabel> {
    check_stmt_seq(&block.statements, env, current_fn, program, diagnostics)
}

/// Walk a statement sequence (a block body or a for-loop body) with two soundness rules from task
/// #252: STOP at the first diverging statement (`break`/`continue`/`return` make the rest of the
/// sequence unreachable, so their taint-lowering strong updates must not be applied on the exit
/// path — root cause 1), and RESTORE any name a `let` here shadowed to its outer binding on exit
/// (a shadow is lexically scoped and must not corrupt the outer variable at a merge — root cause 3).
fn check_stmt_seq(
    stmts: &[TypedStmt],
    env: &mut TaintEnv,
    current_fn: &TypedFunction,
    program: &TypedProgram,
    diagnostics: &mut Vec<Diagnostic>,
) -> Option<TaintLabel> {
    let break_base = env.break_envs.len();
    let continue_base = env.continue_envs.len();
    let mut shadowed: Vec<Shadow> = Vec::new();
    // N5 (IR-03 review round 4): the names already in `shadowed`, so a `let` checks them with one
    // hash lookup; a scan of the list made a block quadratic in its `let`s.
    let mut shadowed_names: HashSet<&str> = HashSet::new();
    let mut tail_taint = None;
    for (index, stmt) in stmts.iter().enumerate() {
        // A walk the budget stopped (`steps_exhausted`) stops here too, rather than capturing the
        // shadows of a block it no longer walks (N5).
        if env.diverged || steps_exhausted() {
            break;
        }
        if let TypedStmt::Let(s) = stmt
            && shadowed_names.insert(s.name.as_str())
        {
            let shadow = Shadow {
                name: s.name.clone(),
                binding: env.bindings.get(&s.name).cloned(),
                region: env.region_of.get(&s.name).cloned(),
            };
            charge_steps(shadow.weight());
            shadowed.push(shadow);
        }
        if let TypedStmt::Expr(s) = stmt {
            let expr_taint = compute_expr_taint(&s.expr, env, current_fn, program, diagnostics);
            // M5b/M6 — storing a tainted value through a pointer taints the
            // pointer's REGION (its `alloc` site), so `store8(out, secret);
            // return out` and its alias `let q = out; store8(out, secret);
            // return q` both surface the secret at the return → T001. That
            // rule used to live HERE as a `Store8`-only arm over the VALUE
            // operand; it is now the `IntrinsicMemory::RawWrite` arm of
            // `compute_expr_taint_unfloored`, total over the write intrinsics
            // and their operands (address and bound too), and its
            // interprocedural side is `taint_written_argument_regions`.
            if index + 1 == stmts.len() {
                tail_taint = Some(expr_taint);
            }
        } else {
            check_stmt(stmt, env, current_fn, program, diagnostics);
        }
    }
    restore_shadowed(env, shadowed, break_base, continue_base);
    tail_taint
}

/// A statement; a loop statement is walked at most once per distinct environment it begins in
/// during one body walk (IR-03 review, `recall_loop_walk`), and any loop it holds counts as
/// nested while it runs.
fn check_stmt(
    stmt: &TypedStmt,
    env: &mut TaintEnv,
    current_fn: &TypedFunction,
    program: &TypedProgram,
    diagnostics: &mut Vec<Diagnostic>,
) {
    charge_steps(1);
    if steps_exhausted() {
        return;
    }
    if !matches!(
        stmt,
        TypedStmt::While(_) | TypedStmt::ForIn(_) | TypedStmt::ForRange(_)
    ) {
        check_stmt_kind(stmt, env, current_fn, program, diagnostics);
        return;
    }
    // A loop statement snapshots, joins and compares its environment around its passes.
    charge_env(env);
    let site = loop_site(stmt);
    let entry = match recall_loop_walk(site, env, diagnostics) {
        LoopRecall::Replayed => return,
        LoopRecall::Walk(entry) => entry,
    };
    let mark = diagnostics.len();
    let try_exits = env.try_exits;
    loop_walk_active(true);
    check_stmt_kind(stmt, env, current_fn, program, diagnostics);
    loop_walk_active(false);
    if let Some(entry) = entry {
        charge_diagnostics(&diagnostics[mark..]);
        remember_loop_walk(
            site,
            LoopWalk {
                entry,
                exit: LoopEnvState::of(env),
                diagnostics: diagnostics[mark..].to_vec(),
                try_exits: env.try_exits.saturating_sub(try_exits),
            },
        );
    }
}

fn check_stmt_kind(
    stmt: &TypedStmt,
    env: &mut TaintEnv,
    current_fn: &TypedFunction,
    program: &TypedProgram,
    diagnostics: &mut Vec<Diagnostic>,
) {
    match stmt {
        TypedStmt::Let(s) => {
            let expr_taint = compute_expr_taint(&s.value, env, current_fn, program, diagnostics);
            // M6 ADDRESS LABEL (round 10): what a `let` checks against its
            // declaration and binds is the value's BITS (`address_label`); a
            // pointer's CONTENTS live in its regions, set below, and come back
            // through `lookup` at every use. For a value that is no pointer
            // shape the two labels coincide. Until round 10 the conflated
            // label was declared here, so `let q: i64 @Public = out + 1`
            // after a `@SecretCT` store into `out` was `T001`.
            let value_taint = env.value_bits(&s.value, expr_taint);
            // An unannotated `let` is a @Public DECLARATION in a monomorphic
            // function — that is what makes `let x = <@Internal>;` an error
            // rather than a silent absorb. A taint-POLYMORPHIC body has no
            // fixed label for that default to mean: the same statement is
            // checked at @Public, @Internal and @Secret, and its locals hold
            // whatever the caller's data was. So there, an unannotated local
            // INFERS (binds at `effective` below, which already includes
            // `expr_taint`) and only an explicitly written `@Label` is a sink.
            //
            // This narrows where the early check applies; it does not weaken
            // the guarantee. The local still carries the initializer's taint,
            // so every real sink downstream — the function's own return, an
            // argument to a non-`@Flow` parameter, a store, a grant — still
            // fires. A polymorphic body that leaks is caught there.
            let is_polymorphic = has_flow_position(current_fn);
            let declared = match s.taint {
                Some(explicit) => explicit,
                None if is_polymorphic => value_taint,
                None => TaintLabel::Public,
            };

            // CT016 (T030) — source-of-CT (E1): assigning into a @SecretCT
            // binding from @Internal or @Secret is forbidden. Only @Public
            // and @SecretCT sources are permitted in @SecretCT typing position.
            // @Public→@SecretCT is allowed (literals, constants, masks).
            if declared.is_ct()
                && (value_taint == TaintLabel::Internal || value_taint == TaintLabel::Secret)
            {
                diagnostics.push(Diagnostic::error(
                    codes::T030,
                    format!(
                        "cannot upcast @{:?} value to @SecretCT binding; source must be @Public or @SecretCT (T030 / CT016)",
                        value_taint
                    ),
                    Some(s.span),
                ));
            }

            // Check for downgrade violation
            if !value_taint.can_flow_to(declared) {
                diagnostics.push(Diagnostic::error(
                    codes::T001,
                    format!(
                        "cannot assign @{:?} value to @{:?} binding without declassification (T001)",
                        value_taint, declared
                    ),
                    Some(s.span),
                ));
            }

            // Bind at effective taint (max of declared and computed bits)
            let effective = value_taint.lub(declared).lub(env.effective_pc());
            // Check if value is a record construct — track per-field
            if let TypedExprKind::RecordConstruct(r) = &s.value.kind {
                let mut field_taints = HashMap::new();
                for (fname, fexpr) in &r.fields {
                    let ft = compute_expr_taint(fexpr, env, current_fn, program, diagnostics)
                        .lub(env.effective_pc());
                    field_taints.insert(fname.clone(), ft);
                }
                env.bind_record(&s.name, field_taints);
            } else {
                env.bind(&s.name, effective);
            }
            // M6 — region assignment: every `alloc` in the value mints a
            // region and every pointer leaf contributes its regions
            // (`regions_of`, total over the expression — round 9); a value
            // with no pointer in it clears the name (a reused name must not
            // keep a stale region, or a later store would taint the wrong
            // value).
            let regions = env.regions_of(&s.value, program);
            env.set_region(&s.name, regions);
        }
        TypedStmt::Assign(s) => {
            let expr_taint = compute_expr_taint(&s.value, env, current_fn, program, diagnostics);
            let effective = expr_taint.lub(env.effective_pc());
            // Propagate the assigned taint to the place. A bare local is
            // rebound (flow-sensitive overwrite, as before); a field/index
            // place raises its root container's taint — a sound
            // over-approximation that never under-taints a secret written
            // into an aggregate.
            match &s.place.kind {
                crate::typed_ast::TypedExprKind::Local(name) => {
                    // M6 ADDRESS LABEL (round 10): a bare local is rebound at
                    // the value's BITS, exactly as `let` binds it; its
                    // regions, set below, carry the contents.
                    let value_taint = env.value_bits(&s.value, expr_taint);
                    env.bind(name, value_taint);
                    // M6 — rebinding a pointer local updates its regions
                    // (this is what makes rebinding to a fresh alloc — bare
                    // or inside an arithmetic chain — drop the old region
                    // and avoid a false positive on aliases).
                    let regions = env.regions_of(&s.value, program);
                    env.set_region(name, regions);
                }
                // Actor-state (M2) anti-laundering: a state field is a declared
                // taint SINK (captures are bound at their declared label; state
                // fields carry no annotation, so @Public). Handlers read it back
                // at that label, so storing a higher-taint value into it in `init`
                // would launder a secret across the immutable-state boundary
                // (F007's sibling). Sink-check the value against the field's
                // declared taint instead of flow-sensitively rebinding it.
                crate::typed_ast::TypedExprKind::StateField(name) => {
                    let declared = env.lookup(name);
                    if !effective.can_flow_to(declared) {
                        diagnostics.push(Diagnostic::error(
                            codes::T001,
                            format!(
                                "cannot store @{effective:?} value into actor state field \
                                 `{name}` declared @{declared:?} without declassification (T001)"
                            ),
                            Some(s.span),
                        ));
                    }
                }
                _ => {
                    // AGG-4 (aggregate-state taint hardening): a PROJECTED write into a
                    // state aggregate — `d.v = s`, `a[i] = s` (root is a StateField, not a
                    // Local) — is the taint-axis twin of the T123 projected-place gate. The
                    // bare-`StateField` arm above sink-checks a scalar `n = s`; without this,
                    // routing an @Secret through an aggregate field's projection silently
                    // DROPPED the taint (`place_root_local` returns None on a StateField
                    // root), laundering it to @Public on read-back. Root the place to its
                    // StateField and apply the SAME sink. Checked BEFORE the local fallback,
                    // so a projected LOCAL write (`localrec.f = x`) still rebinds.
                    // HEAP FLOOR (S2): an aggregate element/field write lands in
                    // linear memory (records and arrays are heap-resident), so a
                    // raw load elsewhere can reach the written value.
                    env.note_memory_write(effective);
                    // HEAP FLOOR (S7): and a TYPED read through any ALIAS of the
                    // written aggregate reads the value back — the root rebind
                    // below labels only the NAME written through.
                    env.note_typed_place_write(effective);
                    // HEAP FLOOR (S6, typed side): and WHICH cell it landed in is
                    // an observation of its own — `a[s & 1] = 1` then `a[0]`
                    // recovers the secret's low bit with no secret VALUE ever
                    // stored (verified end-to-end on main).
                    let address =
                        place_address_taint(&s.place, env, current_fn, program, diagnostics);
                    env.note_secret_address_write(address);
                    if let Some(root) = place_root_statefield(&s.place) {
                        let declared = env.lookup(root);
                        if !effective.can_flow_to(declared) {
                            diagnostics.push(Diagnostic::error(
                                codes::T001,
                                format!(
                                    "cannot store @{effective:?} value through actor state \
                                     field `{root}` declared @{declared:?} without \
                                     declassification (T001)"
                                ),
                                Some(s.span),
                            ));
                        }
                    } else if let Some(root) = place_root_local(&s.place) {
                        let raised = effective.lub(env.lookup(root));
                        env.bind(root, raised);
                        // M6 PROVENANCE (round 9): an aggregate holds what is
                        // stored into it, so a pointer written into an element
                        // or field (`a[0] = out`) makes every later read of the
                        // aggregate (`regions_of` on `a[0]`) point into that
                        // pointer's regions too. Extended, never replaced: the
                        // other elements keep theirs (fail closed).
                        let stored = env.regions_of(&s.value, program);
                        if !stored.is_empty() {
                            let mut held = env.region_of.get(root).cloned().unwrap_or_default();
                            held.extend(stored);
                            env.set_region(root, held);
                        }
                    }
                }
            }
        }
        TypedStmt::Expr(_) => unreachable!("expression statements are handled by check_stmt_seq"),
        TypedStmt::If(s) => {
            // M3: Implicit flow — push condition taint onto pc-taint
            let cond_taint =
                compute_expr_taint(&s.condition, env, current_fn, program, diagnostics);
            // CT001 (T020) — secret-dependent branch. Reject before descent so
            // pc-taint never holds SecretCT (spec §3.6 invariant).
            if cond_taint.is_ct() {
                diagnostics.push(Diagnostic::error(
                    codes::T020,
                    "secret-dependent branch: `if` condition has taint @SecretCT (T020 / CT001)"
                        .to_string(),
                    Some(s.span),
                ));
                return;
            }
            check_two_way_branch(
                env,
                cond_taint,
                diagnostics,
                |e, d| check_block(&s.then_branch, e, current_fn, program, d),
                |e, d| check_block(&s.else_branch, e, current_fn, program, d),
            );
        }
        TypedStmt::While(s) => {
            // The guard runs at loop entry and again at every iteration's head, and its
            // diagnostics are reported once. A guard holding a `?` is reported from the fixpoint
            // head below, which covers every iteration: its exit's return sink must see an
            // operand only the body makes non-public, and nothing else reports it (FG-1 review:
            // that `?` met its sink only in a discarded re-evaluation, and only the kernel refused
            // it, as I013, where the `match` it abbreviates is T001). Any other guard keeps the
            // entry evaluation's diagnostics, as before; a sink in it that only loop-carried taint
            // reaches is the kernel's to refuse during the dual-gate rollout
            // (`production_v9_rejects_actor_send_in_secret_loop_header`).
            let exits_before = env.try_exits;
            let mut entry_guard_diagnostics = Vec::new();
            let cond_taint = compute_expr_taint(
                &s.condition,
                env,
                current_fn,
                program,
                &mut entry_guard_diagnostics,
            );
            let report_at_head = env.try_exits != exits_before;
            // CT002 (T021) — secret-dependent loop.
            if cond_taint.is_ct() {
                diagnostics.append(&mut entry_guard_diagnostics);
                diagnostics.push(Diagnostic::error(
                    codes::T021,
                    "secret-dependent loop: `while` condition has taint @SecretCT (T021 / CT002)"
                        .to_string(),
                    Some(s.span),
                ));
                return;
            }
            if !report_at_head {
                diagnostics.append(&mut entry_guard_diagnostics);
            }
            let outer_pc = env.pc_taint;
            let outer_continuation = env.continuation_taint;
            let outer_exits = env.exit_taint;
            let outer_break_label = env.break_taint;
            // CONTROL-FLOW JOIN over the ZERO-ITERATION path (task #252, SC-T3). The body may run
            // zero times, so the post-loop state is the fixpoint of `pre ⊔ body ⊔ continue-paths`,
            // then joined with every `break` for the exit. Without this a variable lowered inside the
            // body (`x = 0`) wrongly reads @Public even when the loop never runs and `x` is still
            // @Secret from before the loop — a T001 fail-open.
            let pre = env.bindings.clone();
            let pre_next_region = env.next_region;
            // A loop OWNS its break/continue: install fresh collectors so a break/continue inside
            // binds to THIS loop and an enclosing loop's collectors are untouched (root cause 1).
            let outer_breaks = std::mem::take(&mut env.break_envs);
            let outer_continues = std::mem::take(&mut env.continue_envs);
            let site = loop_site(stmt);
            let (head, final_pass) =
                loop_fixpoint(site, env, outer_pc, outer_continuation, |e, d| {
                    // The `while` guard is re-evaluated EVERY iteration, so if a guard variable
                    // becomes tainted inside the loop the body is control-dependent on a secret.
                    // Re-derive the guard taint from the CURRENT head each pass and fold it into pc
                    // (Lens-E implicit flow). `for` loops fix their count at entry, so they snapshot
                    // body_pc once instead. The guard's diagnostics are the arm's to report (above
                    // and below), so a pass's sink holds the body's alone.
                    let mut guard_sink = Vec::new();
                    let ct =
                        compute_expr_taint(&s.condition, e, current_fn, program, &mut guard_sink);
                    e.pc_taint = outer_pc.lub(ct);
                    check_block(&s.body, e, current_fn, program, d);
                });
            // One real diagnostic pass from the fixpoint head — sinks inside the body must see every
            // taint any iteration can bring, the guard's fixpoint pc-taint, the loop-carried heap
            // floor and the loop-carried region facts. A guard holding a `?` reports this
            // evaluation's diagnostics (see the top of the arm); any other guard's go nowhere.
            enter_loop_head(env, &head, pre_next_region);
            // W8: the guard is re-evaluated at the head, which earlier iterations' exits control.
            begin_loop_body(env, outer_continuation, &head);
            let mut head_guard_diagnostics = Vec::new();
            let head_cond = compute_expr_taint(
                &s.condition,
                env,
                current_fn,
                program,
                &mut head_guard_diagnostics,
            );
            // The guard may start Public and become SecretCT through a loop-carried assignment.
            // The entry check above cannot see that second-iteration state, so reject from the
            // stabilized loop head before analysing the body for real. Restore the enclosing
            // collectors first so this fail-closed exit cannot corrupt an outer loop's analysis.
            if head_cond.is_ct() {
                diagnostics.append(&mut entry_guard_diagnostics);
                diagnostics.push(Diagnostic::error(
                    codes::T021,
                    "secret-dependent loop: `while` condition has taint @SecretCT (T021 / CT002)"
                        .to_string(),
                    Some(s.span),
                ));
                // The region facts stay at the head's (a superset of the pre-loop facts — fail
                // closed on a path that is an error anyway), and `next_region` moves past every
                // region the body named.
                env.bindings = pre;
                env.next_region = env.next_region.max(head.next_region);
                env.pc_taint = outer_pc;
                end_loop_exits(
                    env,
                    outer_continuation,
                    outer_exits,
                    outer_break_label,
                    &head,
                );
                env.break_envs = outer_breaks;
                env.continue_envs = outer_continues;
                env.diverged = false;
                return;
            }
            if report_at_head {
                diagnostics.append(&mut head_guard_diagnostics);
            }
            env.pc_taint = outer_pc.lub(head_cond);
            // The continuation keeps what `begin_loop_body` and the guard set (a `?` in it): the
            // body runs only when the guard did not return and no earlier iteration left, as the
            // fixpoint passes analyse it, with no reset in between.
            env.break_envs = Vec::new();
            env.continue_envs = Vec::new();
            env.diverged = false;
            finish_loop_body(env, final_pass, diagnostics, |e, d| {
                check_block(&s.body, e, current_fn, program, d);
            });
            // Post-loop state = the loop-head fixpoint ⊔ every `break` env (break jumps to the exit).
            let breaks = std::mem::take(&mut env.break_envs);
            exit_loop(env, &head, &breaks, &pre);
            env.pc_taint = outer_pc;
            end_loop_exits(
                env,
                outer_continuation,
                outer_exits,
                outer_break_label,
                &head,
            );
            // Restore the enclosing loop's collectors; a loop itself does not diverge (code after it
            // is reachable — a `break` exits to there).
            env.break_envs = outer_breaks;
            env.continue_envs = outer_continues;
            env.diverged = false;
        }
        TypedStmt::ForIn(s) => {
            let iter_taint = compute_expr_taint(&s.iterable, env, current_fn, program, diagnostics);
            // CT003 (T022) — secret-dependent iteration count.
            if iter_taint.is_ct() {
                diagnostics.push(Diagnostic::error(
                    codes::T022,
                    "secret-dependent iteration: `for` iterable has taint @SecretCT (T022 / CT003)"
                        .to_string(),
                    Some(s.iterable.span),
                ));
                return;
            }
            let outer_pc = env.pc_taint;
            let outer_continuation = env.continuation_taint;
            let outer_exits = env.exit_taint;
            let outer_break_label = env.break_taint;
            let body_pc = outer_pc.lub(iter_taint);
            let var_taint = iter_taint.lub(body_pc);
            // CONTROL-FLOW JOIN over the ZERO-ITERATION path (task #252, SC-T3): a `for` over an
            // empty iterable runs the body zero times, so the post-loop state must join the body
            // effect (plus continue/break paths) with the pre-loop state. The loop variable is
            // re-bound each iteration and does not escape (absent from `pre`, so it is dropped —
            // SC-T2). body_pc is fixed for the whole loop: the iteration count is set at entry, so
            // — unlike `while` — the body is NOT control-dependent on a variable that mutates inside.
            let pre = env.bindings.clone();
            let pre_next_region = env.next_region;
            // M6 PROVENANCE (round 9): the loop variable reads an element of the
            // iterable, so it points wherever the iterable's elements can (a
            // `Vec` of pointers); its outer region, if the name shadows one, is
            // restored with the binding at the exit.
            let var_regions = env.regions_of(&s.iterable, program);
            let pre_var_regions = env.region_of.get(&s.var).cloned().unwrap_or_default();
            let outer_breaks = std::mem::take(&mut env.break_envs);
            let outer_continues = std::mem::take(&mut env.continue_envs);
            let site = loop_site(stmt);
            let (head, final_pass) =
                loop_fixpoint(site, env, body_pc, outer_continuation, |e, d| {
                    e.bind(&s.var, var_taint);
                    e.set_region(&s.var, cloned_regions(&var_regions));
                    check_stmts(&s.body, e, current_fn, program, d);
                });
            enter_loop_head(env, &head, pre_next_region);
            env.pc_taint = body_pc;
            begin_loop_body(env, outer_continuation, &head);
            env.break_envs = Vec::new();
            env.continue_envs = Vec::new();
            env.diverged = false;
            env.bind(&s.var, var_taint);
            env.set_region(&s.var, cloned_regions(&var_regions));
            finish_loop_body(env, final_pass, diagnostics, |e, d| {
                check_stmts(&s.body, e, current_fn, program, d)
            });
            let breaks = std::mem::take(&mut env.break_envs);
            exit_loop(env, &head, &breaks, &pre);
            // The loop variable is scoped to the body: if its name COLLIDES with an outer variable it
            // is a shadow, so restore the outer binding at the loop exit (a non-colliding name is
            // absent from `pre` and already dropped by join_envs_into). Without this,
            // `for x in it { x = s }` over-taints an outer `x` the body never actually writes.
            apply_restore(&mut env.bindings, &s.var, &pre.get(&s.var).cloned());
            env.set_region(&s.var, pre_var_regions);
            env.pc_taint = outer_pc;
            end_loop_exits(
                env,
                outer_continuation,
                outer_exits,
                outer_break_label,
                &head,
            );
            env.break_envs = outer_breaks;
            env.continue_envs = outer_continues;
            env.diverged = false;
        }
        TypedStmt::ForRange(s) => {
            // The bounds ARE the iteration count — the same CT003 (T022) rule as
            // ForIn's iterable applies to `start` ⊔ `end`.
            let start_taint = compute_expr_taint(&s.start, env, current_fn, program, diagnostics);
            let end_taint = compute_expr_taint(&s.end, env, current_fn, program, diagnostics);
            let bound_taint = start_taint.lub(end_taint);
            if bound_taint.is_ct() {
                diagnostics.push(Diagnostic::error(
                    codes::T022,
                    "secret-dependent iteration: `for` range bound has taint @SecretCT (T022 / CT003)"
                        .to_string(),
                    Some(s.span),
                ));
                return;
            }
            let outer_pc = env.pc_taint;
            let outer_continuation = env.continuation_taint;
            let outer_exits = env.exit_taint;
            let outer_break_label = env.break_taint;
            let body_pc = outer_pc.lub(bound_taint);
            let var_taint = bound_taint.lub(body_pc);
            // CONTROL-FLOW JOIN over the ZERO-ITERATION path (task #252, SC-T3): a `for i in a..b`
            // with `a >= b` runs zero times, so the post-loop state must join the body (plus
            // continue/break paths) with the pre-loop state. Same shape as `ForIn` (fixed body_pc).
            let pre = env.bindings.clone();
            let pre_next_region = env.next_region;
            let outer_breaks = std::mem::take(&mut env.break_envs);
            let outer_continues = std::mem::take(&mut env.continue_envs);
            let site = loop_site(stmt);
            let (head, final_pass) =
                loop_fixpoint(site, env, body_pc, outer_continuation, |e, d| {
                    e.bind(&s.var, var_taint);
                    check_stmts(&s.body, e, current_fn, program, d);
                });
            enter_loop_head(env, &head, pre_next_region);
            env.pc_taint = body_pc;
            begin_loop_body(env, outer_continuation, &head);
            env.break_envs = Vec::new();
            env.continue_envs = Vec::new();
            env.diverged = false;
            env.bind(&s.var, var_taint);
            finish_loop_body(env, final_pass, diagnostics, |e, d| {
                check_stmts(&s.body, e, current_fn, program, d)
            });
            let breaks = std::mem::take(&mut env.break_envs);
            exit_loop(env, &head, &breaks, &pre);
            // The range-loop variable is body-scoped: restore an outer binding it shadows (see ForIn).
            apply_restore(&mut env.bindings, &s.var, &pre.get(&s.var).cloned());
            env.pc_taint = outer_pc;
            end_loop_exits(
                env,
                outer_continuation,
                outer_exits,
                outer_break_label,
                &head,
            );
            env.break_envs = outer_breaks;
            env.continue_envs = outer_continues;
            env.diverged = false;
        }
        TypedStmt::Match(s) => {
            let mut scrutinee_taint =
                compute_expr_taint(&s.scrutinee, env, current_fn, program, diagnostics);
            // HEAP FLOOR (S11): a `str` literal pattern compares the scrutinee
            // against SHARED static bytes a raw store may have changed, so
            // which arm runs is floored like any typed read. Unreachable from
            // source today (the parser rejects a `str` pattern); fail closed.
            if HEAP_FLOOR_STATIC_READS
                && s.arms.iter().any(|arm| pattern_reads_static(&arm.pattern))
            {
                scrutinee_taint = scrutinee_taint.lub(env.floors.typed_read);
            }
            // CT004 (T023) — secret-dependent dispatch.
            if scrutinee_taint.is_ct() {
                diagnostics.push(Diagnostic::error(
                    codes::T023,
                    "secret-dependent dispatch: `match` scrutinee has taint @SecretCT (T023 / CT004)"
                        .to_string(),
                    Some(s.span),
                ));
                return;
            }
            let outer_pc = env.pc_taint;
            let outer_continuation = env.continuation_taint;
            // Reaching a later guarded arm depends on every earlier guard being false, so the
            // selection pc accumulates guard taints in source order.
            let mut selection_pc = outer_pc.lub(scrutinee_taint);

            // CONTROL-FLOW JOIN across arms (task #252, SC-T4). Previously every arm ran against the
            // SAME env, so the last arm's strong-update relabels won and a secret bound in an earlier
            // arm vanished at the merge. Snapshot, run each arm from the snapshot, and lub the arm
            // results. Match exhaustiveness (T087, verified before taint check) guarantees SOME arm
            // always runs, so — exactly like `If`'s then/else — the merge is the lub over arms with
            // NO separate fall-through (`pre`) path; adding one would over-taint the common
            // `match c { A => x = 0, B => x = 0 }` and wrongly reject it.
            let pre = env.bindings.clone();
            // M6 (round 7): each arm starts from the pre-match region map and the falling-through
            // arms' maps are unioned after, exactly as `If` does — before, the last arm's map won.
            let pre_regions = env.region_of.clone();
            let mut arm_maps: Vec<HashMap<String, TaintBinding>> = Vec::with_capacity(s.arms.len());
            let mut arm_regions: Vec<RegionMap> = Vec::with_capacity(s.arms.len());
            let mut all_diverge = !s.arms.is_empty();
            let mut continuation = outer_continuation;
            let mut divergence_taint = TaintLabel::Public;
            for arm in &s.arms {
                charge_env(env);
                env.bindings = pre.clone();
                env.region_of = pre_regions.clone();
                env.pc_taint = selection_pc;
                env.continuation_taint = outer_continuation;
                env.diverged = false;
                let break_base = env.break_envs.len();
                let continue_base = env.continue_envs.len();
                // A pattern binding whose name COLLIDES with an outer variable would otherwise
                // overwrite it in the flat env and survive the merge (root cause 3). Restore those
                // names to their outer (`pre`) value after the arm so only genuine assignments to an
                // outer variable are merged; the pattern binding itself is arm-scoped.
                let pat_names = pattern_bound_names(&arm.pattern);
                // M6 PROVENANCE (round 9): a name the pattern binds reads a part
                // of the scrutinee — a pointer in a tuple, an `Option`, an enum
                // field — so it points wherever the scrutinee's parts can.
                let scrutinee_regions = env.regions_of(&s.scrutinee, program);
                bind_pattern_taint(
                    &arm.pattern,
                    scrutinee_taint.lub(env.effective_pc()),
                    &scrutinee_regions,
                    env,
                );
                if let Some(g) = &arm.guard {
                    let guard_taint = compute_expr_taint(g, env, current_fn, program, diagnostics);
                    // A SecretCT guard is secret-dependent dispatch just like a SecretCT
                    // scrutinee. Reject before descending to avoid a cascade under a CT pc.
                    if guard_taint.is_ct() {
                        diagnostics.push(Diagnostic::error(
                            codes::T023,
                            "secret-dependent dispatch: `match` guard has taint @SecretCT (T023 / CT004)"
                                .to_string(),
                            Some(g.span),
                        ));
                        env.bindings = pre;
                        env.region_of = pre_regions;
                        env.pc_taint = outer_pc;
                        env.continuation_taint = outer_continuation;
                        env.diverged = false;
                        return;
                    }
                    selection_pc = selection_pc.lub(guard_taint);
                    env.pc_taint = selection_pc;
                }
                check_block(&arm.body, env, current_fn, program, diagnostics);
                let arm_div = env.diverged;
                let arm_control = env.effective_pc();
                all_diverge = all_diverge && arm_div;
                // Restore the collided pattern names in env.bindings AND in any break/continue env
                // captured during this arm — a `break`/`continue` inside a colliding-pattern arm
                // captures the arm-scoped (scrutinee-tainted) binding, which is out of scope at the
                // loop exit/head those envs flow to (the same fix `restore_shadowed` applies to
                // `let` shadows; the pattern channel needed it too).
                // B1: each name is put back in the environment and in every snapshot the arm took.
                let copies = 1usize
                    .saturating_add(env.break_envs.len().saturating_sub(break_base))
                    .saturating_add(env.continue_envs.len().saturating_sub(continue_base));
                for n in &pat_names {
                    let old = pre.get(n).cloned();
                    charge_steps(
                        copies.saturating_mul(
                            (1 + name_steps(n))
                                .saturating_add(old.as_ref().map_or(0, TaintBinding::weight)),
                        ),
                    );
                    apply_restore(&mut env.bindings, n, &old);
                    for be in env.break_envs[break_base..].iter_mut() {
                        apply_restore(&mut be.bindings, n, &old);
                    }
                    for ce in env.continue_envs[continue_base..].iter_mut() {
                        apply_restore(&mut ce.bindings, n, &old);
                    }
                }
                let arm_map = std::mem::replace(&mut env.bindings, pre.clone());
                let arm_region_map = std::mem::replace(&mut env.region_of, pre_regions.clone());
                // Only arms that FALL THROUGH reach the code after the match; a diverging arm
                // (`return`/`break`/`continue`) must not be lubbed in, else its stale pre-value
                // over-taints a variable a falling-through arm lowered (the divergence false-reject).
                if !arm_div {
                    arm_maps.push(arm_map);
                    arm_regions.push(arm_region_map);
                    continuation = continuation.lub(env.continuation_taint);
                } else {
                    divergence_taint = divergence_taint.lub(arm_control);
                }
            }
            if !arm_maps.is_empty() {
                merge_branch_bindings(env, &pre, &arm_maps);
                env.region_of = merge_branch_regions(&arm_regions, &pre);
            }
            env.pc_taint = outer_pc;
            env.continuation_taint = if all_diverge {
                outer_continuation
            } else {
                continuation.lub(divergence_taint)
            };
            // The match diverges (code after it is unreachable) only if EVERY arm diverges.
            env.diverged = all_diverge;
        }
        TypedStmt::Break(_) => {
            // `break` jumps to the loop EXIT with the current env; capture it (bindings and M6
            // region map) for the post-loop join and mark the rest of this block unreachable (task
            // #252, root cause 1).
            charge_env(env);
            let snap = ExitSnapshot {
                bindings: env.bindings.clone(),
                region_of: env.region_of.clone(),
            };
            env.break_envs.push(snap);
            // F2: whether this `break` runs is what the effective pc says; the loop carries that
            // to its next iteration, which runs only when no earlier one broke.
            env.break_taint = env.break_taint.lub(env.effective_pc());
            env.diverged = true;
        }
        TypedStmt::Continue(_) => {
            // `continue` jumps to the loop HEAD with the current env; the fixpoint folds it in.
            charge_env(env);
            let snap = ExitSnapshot {
                bindings: env.bindings.clone(),
                region_of: env.region_of.clone(),
            };
            env.continue_envs.push(snap);
            env.diverged = true;
        }
        TypedStmt::Return(s) => {
            // M4: Sink checking — return value must satisfy declared ret_taint
            if let Some(v) = &s.value {
                let return_taint = compute_expr_taint(v, env, current_fn, program, diagnostics);
                check_return_sink(return_taint, s.span, current_fn, diagnostics);
            }
            // W8: whether this `return` runs is what the effective pc says; a loop around it carries
            // that to its next iteration and to the code after it.
            env.exit_taint = env.exit_taint.lub(env.effective_pc());
            // `return` leaves the function; the rest of the enclosing block is unreachable, so its
            // taint updates must not be applied on this path (task #252, root cause 1).
            env.diverged = true;
        }
    }
}

/// The CONTROL-FLOW JOIN of a two-way branch on a condition labelled `cond_taint` (task #252,
/// docs/specs/taint-join-soundness.md) — the ONE rule for every construct that runs code only on a
/// condition: the `if` statement, and the right operand of `&&` / `||` (`a && b` runs `b` only when
/// `a` holds and `a || b` only when it does not, so each is an `if` whose other arm is empty). Both
/// arms run in the LIVE environment from the same pre-branch snapshot, under the pc raised by the
/// condition, and the state after is their join. Returns what each arm returned.
///
/// What each component of the state does: the bindings and the M6 region map are per-path facts,
/// restored to the snapshot before each arm and joined over the arms that fall through (an `if`
/// that ran both against one map let the last writer win — `if c { x = s } else { x = 0 }` left x
/// @Public, and the round-7 region twin printed the bit on main). The heap floors, the region taint
/// and `next_region` are monotone, so the arms raise them in place and nothing an arm did to them
/// is dropped. FG-2 (the 2026-11-10 audit): the operators analysed their right operand in a CLONE
/// of the environment that was then dropped, so what a callee there wrote through a pointer — the
/// floors it raised (S5) and the region it tainted — was lost, and a tool returned a buffer holding
/// its @Secret input byte; routing them through this rule is the fix. The continuation inherits
/// every falling-through arm's early-exit dependence and, when exactly one arm exits, the condition
/// itself (the secret-guarded break/continue/return channel; a `?` in an arm reaches it this way).
/// FAILURE DIRECTION: every label is joined or raised, never lowered, and a divergence the code
/// before the branch already reached is kept (an `&&` after a `return` inside a `region` or
/// `handle` body in the same expression is unreachable, and clearing that would hand the
/// enclosing `if` a falling-through arm and drop its condition from the code after it: FG-2
/// review); the snapshot restores only what a path-insensitive join must not carry from one arm
/// into the other.
fn check_two_way_branch<T, E>(
    env: &mut TaintEnv,
    cond_taint: TaintLabel,
    diagnostics: &mut Vec<Diagnostic>,
    then_arm: impl FnOnce(&mut TaintEnv, &mut Vec<Diagnostic>) -> T,
    else_arm: impl FnOnce(&mut TaintEnv, &mut Vec<Diagnostic>) -> E,
) -> (T, E) {
    charge_env(env);
    let outer_pc = env.pc_taint;
    let outer_continuation = env.continuation_taint;
    let entry_diverged = env.diverged;
    let branch_pc = outer_pc.lub(cond_taint);
    let pre = env.bindings.clone();
    let pre_regions = env.region_of.clone();
    env.pc_taint = branch_pc;
    env.continuation_taint = outer_continuation;
    env.diverged = false;
    let then_value = then_arm(env, diagnostics);
    let then_div = env.diverged;
    let then_continuation = env.continuation_taint;
    let then_map = std::mem::replace(&mut env.bindings, pre.clone());
    let then_regions = std::mem::replace(&mut env.region_of, pre_regions.clone());
    env.pc_taint = branch_pc;
    env.continuation_taint = outer_continuation;
    env.diverged = false;
    let else_value = else_arm(env, diagnostics);
    let else_div = env.diverged;
    let else_continuation = env.continuation_taint;
    let else_map = std::mem::replace(&mut env.bindings, pre.clone());
    let else_regions = std::mem::replace(&mut env.region_of, pre_regions);
    // Merge ONLY the arms that fall through to the code after the branch. An arm that diverges
    // (`return`/`break`/`continue`) does not reach the merge, so its snapshot must NOT be lubbed in
    // — otherwise the common `if c { return err } else { x = <public> }` over-taints x with the
    // diverging arm's stale pre-value (task #252, the divergence false-reject). A break/continue's
    // state is carried by the loop collectors instead.
    let mut fallthrough: Vec<HashMap<String, TaintBinding>> = Vec::with_capacity(2);
    let mut fallthrough_regions: Vec<RegionMap> = Vec::with_capacity(2);
    if !then_div {
        fallthrough.push(then_map);
        fallthrough_regions.push(then_regions);
    }
    if !else_div {
        fallthrough.push(else_map);
        fallthrough_regions.push(else_regions);
    }
    if !fallthrough.is_empty() {
        merge_branch_bindings(env, &pre, &fallthrough);
        env.region_of = merge_branch_regions(&fallthrough_regions, &pre);
    }

    env.pc_taint = outer_pc;
    let mut continuation = outer_continuation;
    if !then_div {
        continuation = continuation.lub(then_continuation);
    }
    if !else_div {
        continuation = continuation.lub(else_continuation);
    }
    if then_div != else_div {
        continuation = continuation.lub(cond_taint);
    }
    env.continuation_taint = continuation;
    // The branch diverges (the code after it is unreachable) if BOTH arms do, or if the code
    // before it already had.
    env.diverged = entry_diverged || (then_div && else_div);
    (then_value, else_value)
}

/// The RETURN SINK — the one rule for every way a value leaves a function to its caller: a
/// `return v`, and the early exit of `x?`, which hands the caller `x` itself when it is
/// `None`/`Err` (`wasm.rs` emits `return src`; FG-1, the 2026-11-10 audit: the `?` exit had no
/// sink, so a function declared @Public returned a @Secret operand). `returned` already carries
/// the effective pc, as every `compute_expr_taint` result does. FAILURE DIRECTION: each check
/// only adds a diagnostic, so a caller that routes a new exit through here can only be refused
/// more, never accepted where `return` would not be.
fn check_return_sink(
    returned: TaintLabel,
    span: Span,
    current_fn: &TypedFunction,
    diagnostics: &mut Vec<Diagnostic>,
) {
    // Forge tools intentionally bridge @Internal FFI results back to the host via
    // `tool_main`'s packed ptr/len return. Keep Secret->Public blocked, but allow Internal tool
    // output without forcing an explicit capability.
    let declared = current_fn.effective_return_taint();

    // CT016 (T030) — source-of-CT (E1) at return position.
    if declared.is_ct() && (returned == TaintLabel::Internal || returned == TaintLabel::Secret) {
        diagnostics.push(Diagnostic::error(
            codes::T030,
            format!(
                "cannot return @{:?} value from @SecretCT function; source must be @Public or @SecretCT (T030 / CT016)",
                returned
            ),
            Some(span),
        ));
    }

    if !returned.can_flow_to(declared) {
        diagnostics.push(Diagnostic::error(
            codes::T001,
            format!(
                "returning @{:?} value from function declared @{:?} (T001)",
                returned, declared
            ),
            Some(span),
        ));
    }
}

/// FG-1 (the 2026-11-10 audit) — `x?` is a CONDITIONAL RETURN: the `match x { Some(v) => v, None
/// => return None }` (or its `Ok`/`Err` twin) that it abbreviates. When `x` is `None`/`Err` the
/// enclosing function returns `x` itself, so the operand meets the return sink; and the code
/// after the `?` runs only when it did not return, so the operand's label is raised on the
/// continuation for the rest of the enclosing block, exactly as a one-sided `return` under `if`
/// raises its condition's (the `If` arm's early-exit rule). `operand` carries the effective pc.
/// Until FG-1 the `Try` arm computed the operand's label and did neither, while the explicit
/// spelling was `T001`.
///
/// A @SecretCT operand makes the tag test a secret-dependent dispatch: refused as T023, the
/// `match` scrutinee's code, BEFORE the continuation is raised, so the pc never holds @SecretCT
/// (spec §3.6) — and, like the `match` arm, without checking the sink of a program already
/// refused. FAILURE DIRECTION: every path either adds a diagnostic or raises a label.
fn check_try_early_return(
    operand: TaintLabel,
    span: Span,
    env: &mut TaintEnv,
    current_fn: &TypedFunction,
    diagnostics: &mut Vec<Diagnostic>,
) {
    env.try_exits = env.try_exits.saturating_add(1);
    if operand.is_ct() {
        diagnostics.push(Diagnostic::error(
            codes::T023,
            "secret-dependent dispatch: `?` operand has taint @SecretCT (T023 / CT004)".to_string(),
            Some(span),
        ));
        return;
    }
    check_return_sink(operand, span, current_fn, diagnostics);
    env.continuation_taint = env.continuation_taint.lub(operand);
    // W8: an enclosing loop carries the exit to its next iteration and to the code after it.
    env.exit_taint = env.exit_taint.lub(operand);
}

fn check_stmts(
    stmts: &[TypedStmt],
    env: &mut TaintEnv,
    current_fn: &TypedFunction,
    program: &TypedProgram,
    diagnostics: &mut Vec<Diagnostic>,
) {
    let _ = check_stmt_seq(stmts, env, current_fn, program, diagnostics);
}

/// The innermost local a place expression writes through (`x` for `x`,
/// `a` for `a.b.c` or `a.b[i]`). Returns `None` for a non-place expr,
/// which the type checker has already rejected (T243). Used to propagate
/// assignment taint to the root container of a field/index write.
fn place_root_local(place: &crate::typed_ast::TypedExpr) -> Option<&str> {
    match &place.kind {
        crate::typed_ast::TypedExprKind::Local(name) => Some(name.as_str()),
        crate::typed_ast::TypedExprKind::FieldAccess(fa) => place_root_local(&fa.object),
        crate::typed_ast::TypedExprKind::Index(ix) => place_root_local(&ix.array),
        _ => None,
    }
}

/// The state field a place writes THROUGH (`d` for `d.f`, `a` for `a[i]`), or
/// `None` for a place not rooted in a state field. The taint-axis twin of
/// `place_root_local`, used to sink-check a projected write into an aggregate
/// state field (AGG-4). Mirrors `type_check::statements::place_root_statefield`
/// (re-added locally — that copy is `pub(super)` and unreachable from here).
fn place_root_statefield(place: &crate::typed_ast::TypedExpr) -> Option<&str> {
    match &place.kind {
        crate::typed_ast::TypedExprKind::StateField(name) => Some(name.as_str()),
        crate::typed_ast::TypedExprKind::FieldAccess(fa) => place_root_statefield(&fa.object),
        crate::typed_ast::TypedExprKind::Index(ix) => place_root_statefield(&ix.array),
        _ => None,
    }
}

// ---------------------------------------------------------------------------
// HEAP FLOOR helpers (BUG-2; see the block comment at the top).
// ---------------------------------------------------------------------------

/// Whether `callee`'s declared effect row carries `FFI`. Extern declarations
/// must declare `FFI` (T160) and a caller's row must cover its callees', so a
/// function that can reach the host boundary carries `FFI` here.
fn callee_has_ffi(callee: &TypedFunction, program: &TypedProgram) -> bool {
    program
        .effect_registry
        .lookup("FFI")
        .is_some_and(|id| callee.effects.effects.contains(&id))
}

/// Whether ANY function in the program carries `FFI` in its row or makes an
/// extern call directly. Used where the callee is unknown (indirect calls).
fn program_has_ffi(program: &TypedProgram) -> bool {
    if let Some(has_ffi) = pass_facts(program, |facts| facts.has_ffi) {
        return has_ffi;
    }
    let scan = scan_program(program);
    scan.has_extern_call
        || program
            .modules
            .iter()
            .flat_map(|m| m.functions.iter())
            .any(|f| callee_has_ffi(f, program))
}

/// S3 — the program-wide heap floors every function starts at. Clean unless
/// `HEAP_FLOOR_PROGRAM_ENTRY` is on; then both floors carry the syntactic
/// upper bound on any label a value in this program can carry (every taint
/// annotation), and `raw_load` is additionally @Internal if the program can
/// reach the host boundary at all. A program with no FFI and no non-@Public
/// annotation stays clean.
fn program_entry_floors(program: &TypedProgram) -> HeapFloors {
    if !HEAP_FLOOR_PROGRAM_ENTRY {
        return HeapFloors::CLEAN;
    }
    let scan = scan_program(program);
    let mut raw_load = scan.max_annotation;
    if scan.has_extern_call || program_has_ffi(program) {
        raw_load = raw_load.lub(TaintLabel::Internal);
    }
    HeapFloors {
        raw_load,
        typed_read: scan.max_annotation,
    }
}

/// S5 (region side) — a set of a function's SLOTS: its captures first (an
/// actor's state fields, a lifted closure's captured locals), then its
/// parameters, in declaration order. `Known(mask)` names slots by bit;
/// `All` is the fail-closed top, taken wherever the set cannot be named — a
/// slot past the 64-bit mask, an unnamed callee, a scan that did not converge.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
enum SlotSet {
    Known(u64),
    All,
}

impl SlotSet {
    const NONE: Self = Self::Known(0);

    /// The singleton set of one slot; `All` past the mask (fail closed).
    fn slot(index: usize) -> Self {
        if index < 64 {
            Self::Known(1 << index)
        } else {
            Self::All
        }
    }

    fn covers(self, index: usize) -> bool {
        match self {
            Self::All => true,
            Self::Known(mask) => index < 64 && mask & (1 << index) != 0,
        }
    }

    /// Set union — the join; `All` absorbs.
    fn lub(self, other: Self) -> Self {
        match (self, other) {
            (Self::Known(a), Self::Known(b)) => Self::Known(a | b),
            _ => Self::All,
        }
    }
}

/// S5 (region side) — one call edge in a function body: which callee, and for
/// each argument position the slots of THIS function the argument's pointer is
/// rooted in. `params` says which of the callee's slots the vector fills: a
/// named call's arguments fill its PARAMETER slots (numbered after its
/// captures), a closure literal's vector holds its CAPTURE slots directly.
#[derive(Debug, Clone, PartialEq, Eq)]
struct CallEdge {
    callee: String,
    arg_roots: Vec<SlotSet>,
    /// M6 PROVENANCE (round 9) — each argument's syntactic provenance, read in
    /// the closure once the callee's `writes_through` is known: a slot the
    /// callee writes through, filled with a pointer this body cannot attribute,
    /// makes the body `writes_unregioned` (its call sites then taint UNKNOWN).
    arg_prov: Vec<Prov>,
    params: bool,
}

/// S5 — what a CALL to one function can leave behind in linear memory (see the
/// block comment). Syntactic and transitive over the call graph: no attempt is
/// made to prove WHICH value was stored, only an upper bound on its label.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
struct CallSummary {
    /// Some write into linear memory at an EXISTING address is reachable from
    /// this callee: a raw store, a projected-place assignment (`a[i] = v`,
    /// `r.f = v`, an actor state field), or a slot write. Round 3 made this
    /// the ONLY write fact gating the typed-read floor — a separate raw-store
    /// flag used to gate it and left typed writes through `@Mut` open (see
    /// `CallSummary::floors`).
    writes_memory: bool,
    /// Round 4 — some heap-resident value is BUILT into fresh cells by this
    /// callee (`HeapScan::materializes`). Raises the caller's raw-load floor
    /// only, exactly as the intraprocedural S2 note does.
    materializes: bool,
    /// S8 — a raw memory read is reachable from this callee, so its RESULT
    /// (and anything it wrote) may carry bytes the CALLER's raw-load floor
    /// labels: the interprocedural LOAD direction, result side.
    reads_raw: bool,
    /// S8/S11 — the callee may read TYPED memory the CALLER's typed-read
    /// floor labels, so its RESULT joins that floor. Round 4 set this false
    /// for every NAMED callee on the premise that its typed reads reach only
    /// its own fresh cells or its parameters; that premise was FALSE — string
    /// literal bytes are SHARED static data (S11), so a callee's
    /// `"AAAAAAAA".byte_at(3)` reads the bytes the caller's raw store put
    /// there (2a / 07 end-to-end, the round-4 review). Now true for a named
    /// callee whose body performs ANY typed read — every memory-touching
    /// intrinsic (hence every raw read; `reads_typed_memory` exempts `alloc`,
    /// the CT intrinsics, a width conversion and a trap since round 10), every
    /// heap-resident local, every projection, every
    /// `str` literal or f-string (`HeapScan::reads_typed`, transitive over the
    /// call graph) — and for the program-wide bound (a closure reads its
    /// captures with no argument at all). Fail closed and address-blind: a
    /// callee reading its OWN fresh aggregate is floored too (counted cost).
    reads_typed: bool,
    /// Upper bound on the label of anything this callee can have written from
    /// its OWN sources: every taint annotation reachable from it, plus
    /// @Internal if it can reach the host (an FFI result is @Internal by rule,
    /// not by annotation). Values that arrived as ARGUMENTS are not in here —
    /// the call site joins those in, where they are known exactly
    /// (`CallSummary::floors`).
    annotation: TaintLabel,
    /// S5 (region side) — the slots (captures first, then parameters) whose
    /// POINTER a raw write reachable from this callee can go THROUGH, so the
    /// call site can taint the corresponding argument's M6 region — the
    /// returned-pointer sink the floors do not see (a caller that never READS
    /// the byte but hands the buffer to the host). Transitive over the call
    /// graph through each edge's argument roots (`CallEdge`). `All` for the
    /// program-wide bound: every pointer handed over may have been written
    /// through (fail closed).
    writes_through: SlotSet,
    /// M6 PROVENANCE (round 9) — some raw write reachable from this callee goes
    /// through a pointer no region of its own frame can name: an address with
    /// no region (a bare constant, an integer), one holding UNKNOWN (a reloaded
    /// pointer, a state field, the result of a callee whose result may be such
    /// a pointer or of one this pass cannot name, an extern call's cell), or a
    /// slot it writes through filled with such an argument. The call site then
    /// taints UNKNOWN (`taint_written_argument_regions`), exactly as the inline
    /// arm does, and every caller inherits the fact. Resolved in stratum 1 of
    /// `call_summaries`, after its pre-pass has made every function's
    /// `returns_pointer` and `returns_unknown` final: so against the facts the
    /// walk's own `regions_of` reads, whatever the visiting order (T2 ND-1).
    /// `true` for the program-wide bound.
    writes_unregioned: bool,
    /// M6 PROVENANCE (round 9) — the result may be a POINTER: some `return`
    /// value mentions a parameter, a capture, an `alloc`, a raw read, a state
    /// field, or the result of a callee that returns a pointer (`HeapScan::
    /// return_prov`, resolved in `call_summaries`). A caller then reads the
    /// result as aliasing every argument plus a fresh buffer (`regions_of`); a
    /// result that is a plain count points nowhere and folds nothing. `true`
    /// for the program-wide bound.
    returns_pointer: bool,
    /// M6 PROVENANCE (round 9) — the result may be a pointer the callee could
    /// not attribute (a reloaded pointer, a state field, an unnamed callee's
    /// result), or a pointer result built from an argument of UNKNOWN
    /// provenance: the caller reads it as UNKNOWN. `true` for the program-wide
    /// bound.
    returns_unknown: bool,
}

impl CallSummary {
    /// Nothing observed — the bottom of the lattice the S5 closure ascends.
    const CLEAN: Self = Self {
        writes_memory: false,
        materializes: false,
        reads_raw: false,
        reads_typed: false,
        annotation: TaintLabel::Public,
        writes_through: SlotSet::NONE,
        writes_unregioned: false,
        returns_pointer: false,
        returns_unknown: false,
    };

    /// The summary of a callee this pass cannot name (an indirect call, a
    /// `perform`, an actor message, a name missing from the map): writes
    /// everything, reads everything, at the program-wide annotation bound.
    /// Fail closed.
    fn program_bound(program: &TypedProgram) -> Self {
        Self {
            writes_memory: true,
            materializes: true,
            reads_raw: true,
            reads_typed: true,
            annotation: pass_facts(program, |facts| facts.max_annotation)
                .unwrap_or_else(|| scan_program(program).max_annotation),
            writes_through: SlotSet::All,
            writes_unregioned: true,
            returns_pointer: true,
            returns_unknown: true,
        }
    }

    /// Field-wise join — monotone, so the closure below terminates.
    fn lub(self, other: Self) -> Self {
        Self {
            writes_memory: self.writes_memory || other.writes_memory,
            materializes: self.materializes || other.materializes,
            reads_raw: self.reads_raw || other.reads_raw,
            reads_typed: self.reads_typed || other.reads_typed,
            annotation: self.annotation.lub(other.annotation),
            writes_through: self.writes_through.lub(other.writes_through),
            writes_unregioned: self.writes_unregioned || other.writes_unregioned,
            returns_pointer: self.returns_pointer || other.returns_pointer,
            returns_unknown: self.returns_unknown || other.returns_unknown,
        }
    }

    /// What a CALLER inherits from a callee it can reach: everything but
    /// `writes_through` — those are the CALLEE's slots, and which of the
    /// caller's own slots they map to is decided per edge through the call's
    /// argument roots in `call_summaries`, never by a bitwise union — and but
    /// `returns_pointer` / `returns_unknown`, which describe the callee's OWN
    /// result: a caller that calls `id(p)` does not return a pointer for it,
    /// and inheriting the flag read `poke`'s integer result as aliasing the
    /// buffer `poke` had written (the SHP-5c-2 nested-call twin). Those two are
    /// resolved from the function's own return provenance in `call_summaries`.
    fn absorb(self, callee: Self) -> Self {
        Self {
            writes_through: self.writes_through,
            returns_pointer: self.returns_pointer,
            returns_unknown: self.returns_unknown,
            ..self.lub(callee)
        }
    }

    /// S8 — the label of the CALLER's memory this callee can have read: the
    /// caller's raw-load floor if the callee raw-reads, its typed-read floor
    /// if the callee reads typed memory (S11: any typed read, since string
    /// literals are shared static data) or is unnamed. Joined into the call's
    /// result and into the site taint its writes are floored at (a callee that
    /// reads a floored cell and stores it into a `@Mut` argument hands the
    /// caller the same bytes through a typed read). @Public when S8 is off —
    /// the documented LOAD-direction gap.
    fn read_floor(self, floors: HeapFloors) -> TaintLabel {
        if !HEAP_FLOOR_CALLEE_READS {
            return TaintLabel::Public;
        }
        let mut label = TaintLabel::Public;
        if self.reads_raw {
            label = label.lub(floors.raw_load);
        }
        if self.reads_typed {
            label = label.lub(floors.typed_read);
        }
        label
    }

    /// The floors a CALL SITE raises. `site_taint` is the join over the
    /// arguments AND the call site's effective pc: a callee that writes memory
    /// can have written any label that reached it — as a VALUE, as an INDEX or
    /// field ADDRESS (`a[s & 1] = 1` with `s` an argument), or simply by being
    /// called under a secret branch — and those labels are known exactly here,
    /// which is what makes this sound for a `@Flow` callee (whose own
    /// annotations are placeholders) and precise for a callee that only moves
    /// @Public bytes. What the callee MINTS itself (`let s: i64 @Secret` it
    /// then writes, as a value or as an index) is covered by `annotation`.
    ///
    /// BOTH floors rise on `writes_memory`. Round 2 raised `typed_read` only
    /// for a callee that could RAW-store, on the reasoning that a typed write
    /// is bounds-checked into its own aggregate — true, but that aggregate can
    /// be the CALLER's, handed over as a `@Mut` parameter: `fn poke(a: [i64; 2]
    /// @Mut) { let s: i64 @Secret = 42; a[0] = s; }`, then `a[0]` in the caller
    /// read the secret back as @Public (verified end-to-end with `sigil forge`
    /// on the round-2 branch AND on main at ae026aec: 42 bytes of output for
    /// secret 42 and 7 for 7; the `a[s & 1] = 1` index form leaked the bit as
    /// 0 vs 1 byte).
    ///
    /// FAILURE DIRECTION: fail closed, and imprecise in two measured ways. The
    /// floor is not tied to the aggregate the callee wrote, so EVERY typed read
    /// after such a call is floored, not only reads of the `@Mut` argument; and
    /// `annotation` is a syntactic bound, so a callee that mentions a secret it
    /// never writes still raises the floor. The second cost is pinned by
    /// `callee_that_mentions_a_secret_but_writes_public_is_a_counted_false_positive`.
    ///
    /// Round 4: a callee that only MATERIALIZES (builds a fresh aggregate and
    /// stores nothing at an existing address) raises the raw-load floor alone,
    /// mirroring the intraprocedural S2 note — fresh cells overlap no live
    /// typed value, so the typed-read floor is untouched.
    fn floors(self, site_taint: TaintLabel) -> HeapFloors {
        let written = self.annotation.lub(site_taint);
        HeapFloors {
            raw_load: if self.writes_memory || self.materializes {
                written
            } else {
                TaintLabel::Public
            },
            typed_read: if self.writes_memory {
                written
            } else {
                TaintLabel::Public
            },
        }
    }
}

/// S6 (typed side) — the taint of the ADDRESS an assignment writes through:
/// the index and slice-bound expressions in the place chain, which choose WHICH
/// cell changes. The place's leaf object is NOT walked — its label is the
/// container's, which the root rules above already handle — and the diagnostics
/// the index expressions raise are DISCARDED, unless the walk checked a `?`.
///
/// FAILURE DIRECTION, three times over. (1) Discarding: this pass has never
/// walked an assignment's place at all, so emitting those diagnostics here would
/// be a new diagnostic surface rather than a floor fix; the consequence is that a
/// sink violation written inside an assignment place's index never becomes a
/// taint diagnostic — the formal bridge rejects such a program as an I-class
/// integrity failure instead, on main as much as here (pinned by
/// `secret_in_an_assignment_place_index_is_an_integrity_error_not_a_taint_one`).
/// (2) Except a `?`: its early return is a function exit whose sink the formal
/// bridge never sees (it projects no assignment-target index, and its AIR model
/// keeps `?` as one `Project`), so a walk that checked one reports every
/// diagnostic the place raised (FG-1 review: `a[classify(s)?] = 1` in a loop was
/// accepted where its spelled-out `match` was T001). (3) The `_` arm: a place
/// form not listed contributes no address taint, so a future place kind with an
/// index-like operand would not raise the floor — `Local`/`StateField` are the
/// only leaves the assignment arms above admit.
fn place_address_taint(
    place: &TypedExpr,
    env: &mut TaintEnv,
    current_fn: &TypedFunction,
    program: &TypedProgram,
    diagnostics: &mut Vec<Diagnostic>,
) -> TaintLabel {
    let exits_before = env.try_exits;
    let mut sink = Vec::new();
    let address = place_index_taint(place, env, current_fn, program, &mut sink);
    if env.try_exits != exits_before {
        diagnostics.append(&mut sink);
    }
    address
}

/// The walk behind `place_address_taint`, into the one sink it decides about.
fn place_index_taint(
    place: &TypedExpr,
    env: &mut TaintEnv,
    current_fn: &TypedFunction,
    program: &TypedProgram,
    sink: &mut Vec<Diagnostic>,
) -> TaintLabel {
    match &place.kind {
        TypedExprKind::Index(i) => place_index_taint(&i.array, env, current_fn, program, sink)
            .lub(compute_expr_taint(&i.index, env, current_fn, program, sink)),
        TypedExprKind::FieldAccess(f) => {
            place_index_taint(&f.object, env, current_fn, program, sink)
        }
        TypedExprKind::Slice(s) => {
            let mut acc = place_index_taint(&s.array, env, current_fn, program, sink);
            for bound in [s.start.as_ref(), s.end.as_ref()].into_iter().flatten() {
                acc = acc.lub(compute_expr_taint(bound, env, current_fn, program, sink));
            }
            acc
        }
        _ => TaintLabel::Public,
    }
}

/// One function's own syntactic facts (S5), before the call-graph closure.
/// `@Flow` positions are skipped for the same reason `scan_program` skips them
/// — an instantiation placeholder is not a source — and the label that
/// instantiates them reaches the floor through `args_taint` at the call site.
fn scan_function(f: &TypedFunction) -> HeapScan {
    let mut acc = HeapScan::empty();
    for p in f.params.iter().chain(f.captures.iter()) {
        if !p.flow {
            acc.max_annotation = acc.max_annotation.lub(p.taint);
        }
    }
    if !f.ret_flow {
        acc.max_annotation = acc.max_annotation.lub(f.ret_taint);
    }
    // S5 (region side): the SLOTS a raw write can go through — captures first
    // (an actor's state fields, a lifted closure's captured locals), then the
    // parameters — seed the rooted set. A slot past the 64-bit mask is `All`
    // (fail closed).
    for (slot, p) in f.captures.iter().chain(f.params.iter()).enumerate() {
        acc.rooted.insert(p.name.clone(), SlotSet::slot(slot));
        // M6 PROVENANCE (round 9): a slot is regioned at entry
        // (`function_entry_env`), so a store through it is attributed.
        acc.prov.insert(p.name.clone(), Prov::attributed());
    }
    // `rooted` is a fixpoint, not a single pass: a local bound BEFORE a loop
    // whose back-edge rebinds it (`let q = alloc(1); while c { store8(q, s);
    // q = p; }`) is unrooted when the store is first scanned, so the write
    // would be attributed to nothing. Re-scan until no name gains a slot and
    // take every attribution from the LAST pass, whose rooted set is complete.
    // Every changed pass adds at least one slot bit (or `All`) to one of the
    // names present after the first pass, so 65 × names + 2 passes suffice.
    // FAILURE DIRECTION: a body that runs out of that bound is one this scan
    // does not understand — every slot is written through (`All`), never fewer.
    let mut passes = 0usize;
    loop {
        // IR-03 review round 5: each pass copies and compares the two fixpoint variables, a step
        // per name and per name's provenance.
        charge_steps(scan_state_weight(&acc));
        let before = acc.rooted.clone();
        let before_prov = acc.prov.clone();
        acc.restart_pass();
        scan_stmts(&f.body.statements, &mut acc);
        if acc.rooted == before && acc.prov == before_prov {
            break;
        }
        passes += 1;
        // FAILURE DIRECTION: a pass whose total is spent stops here the way a scan that ran out of
        // its bound does (every slot written through, a store of unknown provenance); the
        // compilation is refused (S010), so these facts decide nothing.
        if pass_exhausted() {
            acc.writes_through = SlotSet::All;
            acc.store_prov.push(Prov::unknown());
            break;
        }
        // M6 PROVENANCE (round 9): a name's provenance has two flags and two
        // bits per distinct callee the body names (top and inner), on top of
        // its 65 slot bits; every changed pass sets at least one of them on
        // one name, so the lattice is finite and this bound is a guard.
        let callees = acc
            .calls
            .iter()
            .chain(acc.closures.iter())
            .collect::<BTreeSet<_>>()
            .len();
        let names = acc.rooted.len().max(acc.prov.len());
        if passes > (65 + 2 + 2 * callees) * names + 2 {
            acc.writes_through = SlotSet::All;
            acc.store_prov.push(Prov::unknown());
            break;
        }
    }
    acc
}

/// IR-03 review round 5 — the steps `scan_function` pays per pass to copy and compare its fixpoint
/// variables: a step per rooted name and per provenance, with their names' bytes.
fn scan_state_weight(acc: &HeapScan) -> usize {
    let rooted = acc
        .rooted
        .keys()
        .map(|name| 1 + name_steps(name))
        .fold(0, usize::saturating_add);
    let prov = acc
        .prov
        .iter()
        .map(|(name, prov)| name_steps(name).saturating_add(prov.weight()))
        .fold(0, usize::saturating_add);
    rooted.saturating_add(prov)
}

/// IR-03 review round 5 — the steps one visit of `call_summaries`' stratum 1 pays for one function:
/// its summary looked up and stored, each callee's absorbed, each call edge's argument roots and
/// provenances read, and each store's provenance resolved, with the bytes of the names hashed.
/// Fixed for the function once its scan is done, so it is computed once. The result's provenance
/// is resolved in stratum 0, which pays `return_round_weight` per visit.
fn summary_round_weight(name: &str, scan: &HeapScan) -> usize {
    let callees = scan
        .calls
        .iter()
        .map(|callee| 1 + name_steps(callee))
        .fold(0, usize::saturating_add);
    let edges = scan
        .call_arg_roots
        .iter()
        .map(|edge| {
            edge.arg_prov
                .iter()
                .map(|prov| prov.weight().saturating_mul(2))
                .fold(
                    (1 + name_steps(&edge.callee)).saturating_add(edge.arg_roots.len()),
                    usize::saturating_add,
                )
        })
        .fold(0, usize::saturating_add);
    let stores = scan
        .store_prov
        .iter()
        .map(|prov| prov.weight().saturating_mul(2))
        .fold(0, usize::saturating_add);
    (1 + name_steps(name))
        .saturating_add(callees)
        .saturating_add(edges)
        .saturating_add(stores)
}

/// T2 ND-1 under the compilation budget — the steps one visit of `call_summaries`' stratum 0 pays
/// for one function: its summary looked up and stored, and its result's provenance resolved twice
/// (`raise_return_facts`), with the bytes of the names hashed.
fn return_round_weight(name: &str, scan: &HeapScan) -> usize {
    (1 + name_steps(name)).saturating_add(scan.return_prov.weight().saturating_mul(2))
}

/// The height of one `CallSummary` in its lattice: four flags, three label
/// steps, and 64 slot bits plus `All`: how many times one function's summary
/// can rise, so it bounds stratum 1's worklist below (`call_summaries_visiting`).
const CALL_SUMMARY_HEIGHT: usize = 7 + 3 + 65;

/// How `call_summaries` visits the functions: in their CANONICAL order, sorted by key
/// (`keyed_scans`), the return facts resolved first (`SummaryVisit::CANONICAL`), everywhere the
/// compiler builds summaries.
///
/// TEST INSTRUMENTATION, every other setting (T2 ND-1; the T3 review, B4): the test that requires
/// the same summaries visited forward and in reverse
/// (`call_summaries_are_the_same_visited_forward_and_in_reverse`, below) reverses the order and
/// plants the order-dependence the strata removed (`stratified: false`), to show that its
/// comparison detects one; the test that requires the same work in every definition order
/// (`call_summary_work_is_the_same_in_every_definition_order`, below) plants a visit in program
/// order (`canonical: false`), to show that its comparison detects one. Nothing in the compiler
/// passes another setting.
#[derive(Debug, Clone, Copy)]
struct SummaryVisit {
    /// Visit the functions in the reverse of the order `canonical` chooses.
    reverse: bool,
    /// Resolve the return facts before the rounds (stratum 0). `false` raises them in the rounds
    /// instead, after the stores they gate were read: the closure before the strata, which can only
    /// add `writes_unregioned` (an over-taint), never remove one.
    stratified: bool,
    /// Visit the functions sorted by key (`keyed_scans`). `false` visits them in program order, as
    /// the closure did before the T3 review (B4), when its work, and so the compilation budget's
    /// verdict near its limit, followed the order the functions are defined in.
    canonical: bool,
}

impl SummaryVisit {
    const CANONICAL: Self = Self {
        reverse: false,
        stratified: true,
        canonical: true,
    };
}

/// S5 — the call-graph closure: every function's summary joined with those of everything it can
/// reach, visited in the canonical order (`call_summaries_visiting`).
fn call_summaries(
    program: &TypedProgram,
    scans: Vec<(&TypedFunction, HeapScan)>,
) -> HashMap<String, CallSummary> {
    call_summaries_visiting(program, scans, SummaryVisit::CANONICAL)
}

/// The T3 review, round 2 (B-1, NC-1) — every function's scan under the name the call summaries
/// know it by, its KEY, in program order. A function the source defines keeps its name. A lifted
/// closure is keyed by where its literal stands: the function the source defines whose body, or
/// whose closures' bodies, hold the literal, and the literal's ordinal in a preorder walk of that
/// function's closures, each body's literals in the order its scan meets them. The key names that
/// function by its rank among the sorted names of the functions the source defines
/// (`#{rank:08x}#{ordinal:08x}`, `closure_keys`), never by the name itself, so every key has one
/// width, eighteen bytes (the T3 review, round 3, B2: a key that copied its builder's name, a
/// megabyte, into each of 360 closures took 1.9 GB). Its own name carries the type checker's lift
/// counter, which follows the order the functions are defined in; the key is a function of the
/// program's names and bodies alone. A key holds a `#`, which no name the source spells can, so no
/// function shares a closure's scan (NC-1). Each scan's closure literals join its callees, and
/// each literal's edge (`CallEdge::params` false) names its closure, by key; a step for each name
/// looked up, with the bytes of the closure's name at a fixed width (`closure_name_steps`), and for
/// each key or name a scan takes, the bytes it copies (B2). The walk stops at the cap like every
/// other (B2): FAILURE DIRECTION, it keeps no scan, so no function has a summary, and the
/// compilation is refused (S010).
///
/// A lifted closure no literal reaches from a function the source defines is left out: nothing
/// builds it, so it never runs, and no edge names it; anything that reached for its summary would
/// take the program-wide bound (fail closed). A second closure lifted under one name is left out
/// too: its literal's edges name the first, as `find_closure` finds the first.
///
/// THE PLANT (`taint_pass_keying_closures_by_name`, tests only): every function keyed by its own
/// name, and a closure's literal joining the callees under it, as before round 3.
fn keyed_scans(scans: Vec<(&TypedFunction, HeapScan)>) -> Vec<(String, HeapScan)> {
    if closures_keyed_by_name() {
        return scans
            .into_iter()
            .map(|(f, mut scan)| {
                let closures = std::mem::take(&mut scan.closures);
                scan.calls.extend(closures);
                (f.name.clone(), scan)
            })
            .collect();
    }
    if pass_exhausted() {
        return Vec::new();
    }
    let keys = closure_keys(&scans);
    let key_of = |name: String| {
        charge_steps(1 + closure_name_steps(&name));
        let key = match keys.get(&name) {
            Some((key, _)) => key.clone(),
            // Every literal in a scan kept below has a key (`closure_keys` visits each); a name
            // without one names no closure the summaries know. FAILURE DIRECTION: it keeps a `#`,
            // so it names no function either, and an edge to it takes the program-wide bound.
            None => format!("{name}#"),
        };
        // The T3 review, round 3 (B2): the key it copies.
        charge_steps(name_steps(&key));
        key
    };
    let mut keyed = Vec::with_capacity(scans.len());
    for (at, (f, mut scan)) in scans.into_iter().enumerate() {
        if pass_exhausted() {
            return Vec::new();
        }
        let key = if is_lifted_closure(f) {
            charge_steps(1 + closure_name_steps(&f.name));
            match keys.get(&f.name) {
                Some((key, first)) if *first == at => key.clone(),
                _ => continue,
            }
        } else {
            f.name.clone()
        };
        // B2: the key or name it copies.
        charge_steps(name_steps(&key));
        for name in std::mem::take(&mut scan.closures) {
            if pass_exhausted() {
                return Vec::new();
            }
            scan.calls.push(key_of(name));
        }
        for edge in scan.call_arg_roots.iter_mut().filter(|edge| !edge.params) {
            if pass_exhausted() {
                return Vec::new();
            }
            edge.callee = key_of(std::mem::take(&mut edge.callee));
        }
        keyed.push((key, scan));
    }
    keyed
}

/// The keys of `keyed_scans`: for each closure literal reached from a function the source defines,
/// by the name the type checker gave it, its key and the place in `scans` of the closure lifted
/// under that name (the first in program order). Each such function's closures are walked in
/// preorder, each literal numbered in turn; a literal met again under the same function keeps its
/// first number, and one reached from two functions takes the least of its keys, whatever the
/// order the functions are met in. A key names its function by its rank among the sorted names of
/// the functions the source defines (`#{rank:08x}#{ordinal:08x}`; the T3 review, round 3, B2), so
/// two functions sharing a name give their closures the same keys, which `call_summaries_visiting`
/// leaves out (B1, NC-2).
/// A step for each closure indexed and each literal visited, with the bytes of its name at a
/// fixed width and of its key; the names' sort as `sort_by_name` charges one, with a step more per
/// name for removing the repeats and one for the rank's map, and a step per function whose rank is
/// looked up, with its name's bytes. FAILURE DIRECTION: a walk stopped by the pass's total (S010)
/// leaves the rest unkeyed, and the compilation is refused.
fn closure_keys(scans: &[(&TypedFunction, HeapScan)]) -> HashMap<String, (String, usize)> {
    if pass_exhausted() {
        return HashMap::new();
    }
    let mut lifted: HashMap<&str, usize> = HashMap::new();
    for (at, (f, _)) in scans.iter().enumerate() {
        if is_lifted_closure(f) {
            charge_steps(1 + closure_name_steps(&f.name));
            if pass_exhausted() {
                return HashMap::new();
            }
            lifted.entry(f.name.as_str()).or_insert(at);
        }
    }
    if lifted.is_empty() {
        return HashMap::new();
    }
    let mut names: Vec<&str> = scans
        .iter()
        .filter(|(f, _)| !is_lifted_closure(f))
        .map(|(f, _)| f.name.as_str())
        .collect();
    let comparisons = names
        .len()
        .checked_ilog2()
        .map_or(0, |log| log as usize + 1);
    for name in &names {
        charge_steps((1 + name_steps(name)).saturating_mul(comparisons.saturating_add(2)));
        if pass_exhausted() {
            return HashMap::new();
        }
    }
    names.sort_unstable();
    names.dedup();
    let rank: HashMap<&str, usize> = names
        .iter()
        .enumerate()
        .map(|(at, name)| (*name, at))
        .collect();
    let mut keys: HashMap<String, (String, usize)> = HashMap::with_capacity(lifted.len());
    let mut met_under: HashMap<&str, usize> = HashMap::with_capacity(lifted.len());
    for (root, (f, scan)) in scans.iter().enumerate() {
        if is_lifted_closure(f) || scan.closures.is_empty() {
            continue;
        }
        if pass_exhausted() {
            return keys;
        }
        charge_steps(1 + name_steps(&f.name));
        // FAILURE DIRECTION (the final review, S1): `names` holds every function the source
        // defines, so every builder here has a rank and the fallback is not taken. A builder
        // without one would take `usize::MAX`, which every such builder shares: their closures'
        // keys would collide and be left out of the summaries (fail closed: the program-wide
        // bound). Such a key prints sixteen hex digits where a rank prints eight, so it would
        // break the keys' fixed width; its copies are still charged by their bytes.
        let builder = rank.get(f.name.as_str()).copied().unwrap_or(usize::MAX);
        let mut ordinal = 0u64;
        let mut stack = vec![scan.closures.iter()];
        while let Some(literals) = stack.last_mut() {
            let Some(name) = literals.next() else {
                stack.pop();
                continue;
            };
            if pass_exhausted() {
                return keys;
            }
            charge_steps(1 + closure_name_steps(name));
            if met_under.insert(name.as_str(), root) == Some(root) {
                continue;
            }
            let key = format!("#{builder:08x}#{ordinal:08x}");
            ordinal = ordinal.saturating_add(1);
            charge_steps(name_steps(&key));
            let first = lifted.get(name.as_str()).copied();
            match keys.get_mut(name) {
                Some((least, _)) if *least <= key => {}
                Some((least, _)) => *least = key,
                None => {
                    keys.insert(name.clone(), (key, first.unwrap_or(usize::MAX)));
                }
            }
            if let Some(at) = first
                && let Some((_, body)) = scans.get(at)
            {
                stack.push(body.closures.iter());
            }
        }
    }
    keys
}

/// The closure behind `call_summaries`, in two strata (T2 ND-1: the owner's answer to the ND-1
/// review's F1), each a worklist (the T3 review, B4).
///
/// STRATUM 0 — THE RETURN FACTS, first. `returns_pointer` and `returns_unknown` read only each
/// other (`Prov::resolve_attributed`, `Prov::resolve_unknown`), never another field, and only
/// positively: a monotone system of two bits per function. Raised from the initial summaries until
/// no bit rises, it stops at its LEAST solution above them, whatever the visiting order: every
/// visit leaves each bit at or below any solution's (a monotone function of values at or below a
/// solution's is at or below it), and the worklist stops only at a solution. Least is the sound
/// choice here, not only the precise one: a returned pointer needs a finite derivation from a buffer
/// leaf, an UNKNOWN leaf or an unnamed callee, and a larger solution would make `g` in
/// `if n == 0 { return 7; } return g(n - 1);` pointer-returning, attributing `store8(g(5), s)` to a
/// fresh buffer instead of tainting UNKNOWN.
///
/// STRATUM 1 — EVERY OTHER FIELD, after it. With the return facts final, `Prov::is_unregioned`,
/// which reads `returns_pointer` NEGATED, is a constant for each provenance, and every other update
/// joins the function's own scan, its callees' summaries (`CallSummary::absorb`, which leaves the
/// return facts alone) and the roots of the edges whose slots a callee writes through
/// (`SlotSet::covers`): monotone, so by the same argument stratum 1 stops at the least solution of
/// these fields given stratum 0, whatever the visiting order. It reads the return facts and never
/// writes them.
///
/// WHY THE STRATA. The rounds used to raise all nine fields together, and decided
/// `writes_unregioned` against return facts still rising. A function visited before its callee's
/// result was known to be a pointer kept the flag for good, and so did a function storing through
/// its own recursive result, whose `returns_pointer` rose in the same visit after its store had
/// been read. So the verdict followed the visiting order: a map's, which changed from compile to
/// compile, and, once the rounds ran in program order, the order the functions are defined in (T2
/// review round 5, F3; the ND-1 review, F1 and F2). That closure's converging round re-evaluated
/// every function against the final map and changed nothing, so its result lay at or above this
/// least one: the strata remove only flags of that kind, and a verdict they change loses
/// diagnostics (T001, an over-taint), never gains one.
///
/// WHY ACCEPTING THOSE PROGRAMS IS SOUND. `writes_unregioned` is now false exactly when every raw
/// write a function can reach goes through an address whose provenance has a buffer leaf or a
/// pointer-returning callee and nothing UNKNOWN, judged against the final return facts. Those are
/// the facts the walk itself reads: `TaintEnv::regions_of` reads this map (armed by
/// `CallSummaryScope`), and its `Call` arm attributes the same store to the arguments' regions and a
/// fresh buffer, a pointer result aliasing its arguments. So a caller is told nothing the callee's
/// own walk does not conclude about the same write, and the write reaches the caller's argument
/// regions through `writes_through`, as every attributed write does (SR-027). That attribution has
/// one open shape (CA-1, SR-027's row, pre-existing): the fresh region is minted for any
/// pointer-returning call, so a call whose result is a constant, such as `id(2048)`, is read as
/// attributed. Where the old order happened to flag such a store from a caller, the strata, which
/// read the same final facts as the walk, accept it on every compile: a constant passed through
/// `id` in a callee, a callee returning `p` or a constant, and a self-recursive store through such
/// a result (the ND-1 review's witnesses).
///
/// THE WORKLISTS (the T3 review, B4). Each stratum queues every function once and visits it again
/// only when the summary of a function its scan names has changed since its last visit
/// (`run_worklist`, `summary_callers`): so it stops at the same least solution as rounds over every
/// function did, and makes at most a visit per function plus one per change and caller of the
/// changed function, where a round per link of a chain defined caller first made those rounds
/// quadratic in the chain (14 s for a 5,000-function return chain on the debug build, 36 s with a
/// write fact as well, and the compilation budget refused 9,990 such functions that the closure
/// before it accepted in 62 to 154 s).
///
/// WHY THE CANONICAL ORDER: the RESULT never depended on the visiting order (above), but the WORK
/// did, and the compilation budget reads the work: in program order one 4,047-function program
/// was refused caller first (S010) and accepted callee first and shuffled. A worklist
/// alone would not remove that, since whether a function waits for its callee also follows the
/// order it is visited in. So the queue starts in the functions' order by KEY, and each change
/// queues the changed function's callers in that order. A function the source defines is keyed by
/// its name; a lifted closure by where its literal stands (`keyed_scans`), not by its own name,
/// which carries the type checker's lift counter: that counter follows the order the functions are
/// defined in, and sorting and charging by it made the budget's verdict near a limit follow that
/// order again (the T3 review, round 2, B-1). A key filed by more than one scan (two functions
/// sharing a name, and so their closures) is left out before the queue is built (round 3, B1,
/// NC-2): its last scan stood for both, and which was last followed the definition order. Nothing
/// the worklists do reads that order, so the sequence of visits, and every step charged for it, is
/// a function of the program's functions (their keys and bodies) alone
/// (`call_summary_work_is_the_same_in_every_definition_order`; the definition-order pins in
/// `tests/taint_join_soundness.rs` compare the pass's whole total, closure programs included). The
/// walks read it in one place: a call by a name two functions share is walked against the first in
/// program order (`find_function`), with that function's parameter labels and `@Flow`, so such a
/// program's total and its verdict can both follow its order (the final review's B3, OPEN), though
/// its summary takes the program-wide bound in every order.
///
/// Both worklists are bounded by the height of what they raise: a visit per function, plus one per
/// caller of a function for each time that function's summary rises, at most twice in stratum 0
/// (two bits) and `CALL_SUMMARY_HEIGHT` times in stratum 1. Guards, not hopes.
fn call_summaries_visiting(
    program: &TypedProgram,
    scans: Vec<(&TypedFunction, HeapScan)>,
    visit: SummaryVisit,
) -> HashMap<String, CallSummary> {
    let program_bound = CallSummary::program_bound(program);
    // The T3 review, round 2 (B-1, NC-1): every scan under its function's key, in program order.
    let keyed = keyed_scans(scans);
    // The T3 review, round 3 (B1, NC-2): a key filed by more than one scan names no one function.
    // Two functions the source defines can share a name (a generic's instance and a free function
    // spelled like it, a method and a free function spelled like its mangled name), and then so do
    // their closures' keys. Such a key is left out of the summaries, so every call and edge naming
    // it takes the program-wide bound (`out.get` below, `call_summary` in the walk): fail closed,
    // and the same in every definition order. (That holds of the summaries; the walk of a call by
    // such a name still reads the first of the two in program order, so the verdict can follow the
    // order: the final review's B3, OPEN.) Kept, one scan stood for both: the last filed, so the
    // summary followed the definition order and could miss the other's write. A step per key
    // counted and per key looked up, with its bytes, and the bytes of each key kept (B2). Every loop
    // here stops at the cap (B2). FAILURE DIRECTION: no summary is kept, every lookup takes the
    // program-wide bound, and the compilation is refused (S010).
    let mut filed: HashMap<&str, usize> = HashMap::with_capacity(keyed.len());
    for (key, _) in &keyed {
        charge_steps(1 + name_steps(key));
        if pass_exhausted() {
            return HashMap::new();
        }
        *filed.entry(key.as_str()).or_insert(0) += 1;
    }
    let mut alone = Vec::with_capacity(keyed.len());
    for (key, _) in &keyed {
        charge_steps(1 + name_steps(key));
        if pass_exhausted() {
            return HashMap::new();
        }
        alone.push(filed.get(key.as_str()) == Some(&1));
    }
    let mut firsts: Vec<String> = Vec::with_capacity(keyed.len());
    let mut direct: HashMap<String, HeapScan> = HashMap::with_capacity(keyed.len());
    for ((key, scan), alone) in keyed.into_iter().zip(alone) {
        if !alone {
            continue;
        }
        charge_steps(name_steps(&key));
        if pass_exhausted() {
            return HashMap::new();
        }
        firsts.push(key.clone());
        direct.insert(key, scan);
    }
    // Each key is visited once, at its place in program order (`firsts`), with its scan. A closure's
    // key holds a `#`, which no name the source spells can, so no function shares a closure's scan
    // (NC-1: a function named `__closure_0` shared the first closure's), and a key filed twice is
    // gone (above). Every visit is charged, a fixed number of steps per function once its scan is
    // done (`return_round_weight`, `summary_round_weight`; the compilation budget, IR-03 review
    // round 5).
    let mut order: Vec<(&String, &HeapScan, usize, usize)> = Vec::with_capacity(direct.len());
    for key in &firsts {
        let Some((name, scan)) = direct.get_key_value(key) else {
            // `direct` holds every key by construction; a miss means this pass does not
            // understand the program. FAILURE DIRECTION: every function takes the program-wide
            // bound, as when a worklist does not converge (below), rather than the function being
            // left out of the closure.
            return direct.keys().map(|k| (k.clone(), program_bound)).collect();
        };
        order.push((
            name,
            scan,
            summary_round_weight(name, scan),
            return_round_weight(name, scan),
        ));
    }
    if visit.canonical {
        sort_by_name(&mut order);
    }
    if visit.reverse {
        order.reverse();
    }
    let callers = summary_callers(&order);
    // B2: the sort and the callers lists stop at the cap (`sort_by_name`, `summary_callers`).
    // FAILURE DIRECTION: as above.
    if pass_exhausted() {
        return HashMap::new();
    }
    let caller_entries = callers.iter().map(Vec::len).fold(0, usize::saturating_add);
    // S5 (region side): a named callee's PARAMETER slots start after its
    // capture slots, so an edge's argument index maps to slot
    // `captures + index`. A named call reaches only a function the source
    // defines (NC-1: a lifted closure sharing its name lends it no captures).
    let capture_slots: HashMap<&str, usize> = program
        .modules
        .iter()
        .flat_map(|m| m.functions.iter())
        .filter(|f| !is_lifted_closure(f))
        .map(|f| (f.name.as_str(), f.captures.len()))
        .collect();

    // B2: each name a summary is filed under is a copy, charged by its bytes, in the canonical
    // order, and the loop stops at the cap. FAILURE DIRECTION: as above.
    let mut out: HashMap<String, CallSummary> = HashMap::with_capacity(order.len());
    for &(name, scan, ..) in &order {
        charge_steps(name_steps(name));
        if pass_exhausted() {
            return HashMap::new();
        }
        let mut summary = CallSummary {
            writes_memory: scan.writes_memory,
            materializes: scan.materializes,
            reads_raw: scan.reads_raw,
            // S11: any typed read in the body reads memory the caller's
            // floor may label (shared static data at the least). With the
            // switch off this is round 4's false premise — the hole.
            reads_typed: HEAP_FLOOR_STATIC_READS && scan.reads_typed,
            // An FFI result is @Internal by RULE, not by annotation, so a
            // callee that calls the host can store a label no annotation in
            // it mentions. S1 already floors the caller's raw loads for such
            // a callee; this is what floors its TYPED reads when the callee
            // raw-stores host bytes at an address the caller handed it.
            annotation: if scan.has_extern_call {
                scan.max_annotation.lub(TaintLabel::Internal)
            } else {
                scan.max_annotation
            },
            writes_through: scan.writes_through,
            // M6 PROVENANCE (round 9): the two return facts are raised by
            // stratum 0 below, and this flag by stratum 1 after it, once
            // every callee's return facts are final.
            writes_unregioned: false,
            returns_pointer: false,
            returns_unknown: false,
        };
        if scan.unknown_call {
            // The unnamed callee's WRITES and READS take the program-wide
            // bound. WHICH of this function's slots it can write through is
            // already the join of every pointer handed to it (the scan's
            // unknown-call arms), so that field keeps the per-site answer:
            // the bound at the level the scan can see, not `All` — which
            // would name slots the callee never received.
            let writes_through = summary.writes_through;
            summary = summary.lub(program_bound);
            summary.writes_through = writes_through;
        }
        out.insert(name.clone(), summary);
    }

    // STRATUM 0 (see above). Each function's two bits rise at most once each, and each rise queues
    // each of its callers at most once, so the visits stay within `functions + 2 × callers`.
    if visit.stratified {
        let bound = order.len().saturating_add(caller_entries.saturating_mul(2));
        let resolved = run_worklist(&callers, bound, |at| {
            order.get(at).is_some_and(|&(name, scan, _, returns)| {
                charge_steps(returns);
                raise_return_facts(name, scan, &mut out)
            })
        });
        if !resolved {
            // FAILURE DIRECTION: as when stratum 1 does not converge or the pass's total runs out
            // (below) — every function takes the program-wide bound.
            return out.into_keys().map(|k| (k, program_bound)).collect();
        }
    }

    // STRATUM 1 (see above). A summary rises at most `CALL_SUMMARY_HEIGHT` times (two more with the
    // planted return facts), and each rise queues each of its callers at most once.
    let rises = if visit.stratified {
        CALL_SUMMARY_HEIGHT
    } else {
        CALL_SUMMARY_HEIGHT + 2
    };
    let bound = order
        .len()
        .saturating_add(caller_entries.saturating_mul(rises));
    let solved = run_worklist(&callers, bound, |at| {
        let Some(&(name, scan, weight, returns)) = order.get(at) else {
            return false;
        };
        charge_steps(weight);
        let mut acc = out.get(name).copied().unwrap_or(CallSummary::CLEAN);
        for callee in &scan.calls {
            // A callee with no entry here is a name this pass cannot
            // resolve — fail closed with the program-wide bound.
            acc = acc.absorb(out.get(callee).copied().unwrap_or(program_bound));
        }
        // S5 (region side): a slot of THIS function is written through if
        // some callee writes through the slot one of its arguments fills —
        // then through that argument's own roots. `All` on the callee
        // covers every position, so every rooted argument is taken.
        for edge in &scan.call_arg_roots {
            let callee = out.get(&edge.callee).copied().unwrap_or(program_bound);
            let base = if edge.params {
                capture_slots
                    .get(edge.callee.as_str())
                    .copied()
                    .unwrap_or(0)
            } else {
                0
            };
            for (index, roots) in edge.arg_roots.iter().enumerate() {
                if callee.writes_through.covers(base + index) {
                    acc.writes_through = acc.writes_through.lub(*roots);
                    // M6 PROVENANCE (round 9): a written-through slot filled
                    // with a pointer this body cannot attribute is a write no
                    // region of this frame can name — the call site taints
                    // UNKNOWN. An edge without a provenance for the position
                    // is read the same way (fail closed).
                    if edge
                        .arg_prov
                        .get(index)
                        .is_none_or(|prov| prov.is_unregioned(&out))
                    {
                        acc.writes_unregioned = true;
                    }
                }
            }
        }
        // M6 PROVENANCE (round 9): a raw write at an address this body cannot
        // attribute — decided here because a provenance naming a callee is
        // UNKNOWN exactly when that callee's result may be an unattributed
        // pointer (`returns_unknown`), and attributed only when it may be a
        // pointer at all (`returns_pointer`), which only the summaries know.
        // `is_unregioned` reads the second NEGATED, so it needs both final:
        // they are (stratum 0), the same in every visiting order and the
        // same the walk's own `regions_of` reads at this store.
        if scan.store_prov.iter().any(|prov| prov.is_unregioned(&out)) {
            acc.writes_unregioned = true;
        }
        let mut changed = false;
        if out.get(name) != Some(&acc) {
            out.insert(name.clone(), acc);
            changed = true;
        }
        // THE PLANT (`SummaryVisit::stratified`, tests only): the return
        // facts rise here instead, after the stores they gate were read.
        if !visit.stratified {
            charge_steps(returns);
            changed |= raise_return_facts(name, scan, &mut out);
        }
        changed
    });
    if solved {
        return out;
    }
    // FAILURE DIRECTION: a worklist that did not stop inside its own bound
    // means this pass does not understand the call graph, so every function
    // takes the program-wide bound — fail closed, never cheaper. The same holds
    // for one stopped by the pass's total (IR-03 review round 5): the
    // compilation is refused (S010).
    out.into_keys().map(|k| (k, program_bound)).collect()
}

/// The T3 review (B4) — THE CANONICAL ORDER (`call_summaries_visiting`): the functions sorted by
/// the names the summaries know them by, their keys (`keyed_scans`; a lifted closure's is where its
/// literal stands, the T3 review round 2, B-1). A sort compares each key about log2(functions)
/// times: a step per comparison and per `NAME_BYTES_PER_STEP` bytes of the key compared, charged
/// key by key, and stopped at the cap (the review's third round, B2). FAILURE DIRECTION: the order
/// is left unsorted, and the caller, seeing the pass spent, keeps no summary (S010).
fn sort_by_name(order: &mut [(&String, &HeapScan, usize, usize)]) {
    if pass_exhausted() {
        return;
    }
    let comparisons = order
        .len()
        .checked_ilog2()
        .map_or(0, |log| log as usize + 1);
    for (name, ..) in order.iter() {
        charge_steps((1 + name_steps(name)).saturating_mul(comparisons));
        if pass_exhausted() {
            return;
        }
    }
    order.sort_by(|one, other| one.0.cmp(other.0));
}

/// The T3 review (B4) — for each function, by its position in `order`, the positions of the
/// functions whose scans name it, each once and in `order`'s order: the functions whose summary a
/// change to its own can change, which a worklist must visit again (`run_worklist`). Every name a
/// visit can read is taken (`summary_reads`); one a visit does not read costs a visit, never a
/// fact. A step per name looked up, and per `NAME_BYTES_PER_STEP` bytes of it; stopped at the cap
/// (the T3 review, round 3, B2). FAILURE DIRECTION: no lists, and the caller, seeing the pass spent,
/// keeps no summary (S010).
fn summary_callers(order: &[(&String, &HeapScan, usize, usize)]) -> Vec<Vec<usize>> {
    if pass_exhausted() {
        return Vec::new();
    }
    let mut position: HashMap<&str, usize> = HashMap::with_capacity(order.len());
    for (at, (name, ..)) in order.iter().enumerate() {
        charge_steps(1 + name_steps(name));
        if pass_exhausted() {
            return Vec::new();
        }
        position.insert(name.as_str(), at);
    }
    let mut callers: Vec<Vec<usize>> = vec![Vec::new(); order.len()];
    for (at, (_, scan, ..)) in order.iter().enumerate() {
        for callee in summary_reads(scan) {
            charge_steps(1 + name_steps(callee));
            if pass_exhausted() {
                return Vec::new();
            }
            // A name with no position is a callee this pass cannot name: it takes the program-wide
            // bound, which never changes, so nothing waits on it.
            if let Some(list) = position
                .get(callee.as_str())
                .and_then(|&of| callers.get_mut(of))
                && list.last() != Some(&at)
            {
                list.push(at);
            }
        }
    }
    callers
}

/// Every callee name a visit of `scan`'s function can read (`summary_callers`): the callees it
/// absorbs (`HeapScan::calls`), those its edges hand arguments to, and those its provenances name
/// (the result's, which stratum 0 resolves; each store's and each argument's, which stratum 1
/// resolves against the return facts).
fn summary_reads(scan: &HeapScan) -> impl Iterator<Item = &String> {
    let provenances = std::iter::once(&scan.return_prov)
        .chain(scan.store_prov.iter())
        .chain(
            scan.call_arg_roots
                .iter()
                .flat_map(|edge| edge.arg_prov.iter()),
        );
    scan.calls
        .iter()
        .chain(scan.call_arg_roots.iter().map(|edge| &edge.callee))
        .chain(provenances.flat_map(|prov| prov.calls.iter().chain(prov.inner.iter())))
}

/// The T3 review (B4) — one stratum's worklist (`call_summaries_visiting`): every function queued
/// once, in the visiting order; `visit` (by position) says whether it changed that function's
/// summary, and a change queues each of the function's callers not queued already, in the same
/// order (a step per caller looked at). `true` once the queue is empty: every function was visited
/// after the last change to anything its summary reads, so the summaries are a solution. `false`
/// past `bound` visits, a guard the monotone closure cannot reach, or once the pass's total is spent
/// (S010). FAILURE DIRECTION: on `false` the caller gives every function the program-wide bound.
fn run_worklist(
    callers: &[Vec<usize>],
    bound: usize,
    mut visit: impl FnMut(usize) -> bool,
) -> bool {
    let mut queue: VecDeque<usize> = (0..callers.len()).collect();
    let mut queued = vec![true; callers.len()];
    let mut visits = 0usize;
    while let Some(at) = queue.pop_front() {
        if let Some(flag) = queued.get_mut(at) {
            *flag = false;
        }
        visits = visits.saturating_add(1);
        if visits > bound || pass_exhausted() {
            return false;
        }
        if !visit(at) {
            continue;
        }
        let Some(list) = callers.get(at) else {
            continue;
        };
        charge_steps(list.len());
        for &caller in list {
            if let Some(flag) = queued.get_mut(caller)
                && !*flag
            {
                *flag = true;
                queue.push_back(caller);
            }
        }
    }
    true
}

/// STRATUM 0's step for one function (`call_summaries_visiting`): raises its `returns_pointer`
/// and `returns_unknown` from its return provenance against the summaries as they stand, and says
/// whether either rose.
fn raise_return_facts(name: &str, scan: &HeapScan, out: &mut HashMap<String, CallSummary>) -> bool {
    let current = out.get(name).copied().unwrap_or(CallSummary::CLEAN);
    // M6 PROVENANCE (round 9): what this function's result points into, for its callers'
    // `regions_of` — a pointer if any return value has a buffer leaf or the result of a
    // pointer-returning callee in it, and UNKNOWN (a pointer too) if one has an UNKNOWN leaf or
    // such a callee's unknown result.
    let unknown = scan.return_prov.resolve_unknown(out);
    let next = CallSummary {
        returns_pointer: current.returns_pointer
            || unknown
            || scan.return_prov.resolve_attributed(out),
        returns_unknown: current.returns_unknown || unknown,
        ..current
    };
    if next == current {
        return false;
    }
    out.insert(name.to_owned(), next);
    true
}

thread_local! {
    /// S5 — the call summaries of the program currently being checked, armed by
    /// `CallSummaryScope` at the two entry points. `None` means NOT armed.
    static CALL_SUMMARIES: RefCell<Option<HashMap<String, CallSummary>>> =
        const { RefCell::new(None) };
}

/// Arms `CALL_SUMMARIES` for one program and clears it on drop, so a map from
/// another program can never outlive its pass (an early return, a `?`, or a
/// panic all clear it). Nesting clears on the INNER drop: the outer pass then
/// falls back to the program-wide bound — fail closed, never cheaper. It also
/// arms the pass's step counts — each function's (`FUNCTION_STEPS`, IR-03
/// review round 4) and the pass's total (`PASS_STEPS`, round 5) — and the facts
/// it reads about the whole program (`PassFacts`, round 5), which a nested pass
/// sets aside and puts back.
struct CallSummaryScope {
    /// The step tally of a pass this one is nested in, put back when this pass ends.
    outer_steps: Option<HashMap<String, u64>>,
    /// The step total of a pass this one is nested in, put back when this pass ends.
    outer_total: Option<u64>,
    /// The outside-walk units of a pass this one is nested in, put back when this pass ends.
    outer_units: u64,
    /// The program facts of a pass this one is nested in, put back when this pass ends.
    outer_facts: Option<PassFacts>,
}

impl CallSummaryScope {
    fn arm(program: &TypedProgram) -> Self {
        // IR-03 review round 5 (the owner's compilation cap): the pass's total, armed first, so
        // the work below it, outside any walk, is counted too.
        // Zero but under `taint_pass_starting_at` (tests only).
        let preload = PASS_PRELOAD.with(Cell::get);
        let outer_total = PASS_STEPS.with(|total| total.replace(Some(preload)));
        let outer_units = OUTSIDE_UNITS.with(|units| units.replace(0));
        // IR-03 review round 4 (S1): the pass's per-function step tally, armed before S10 so its
        // rounds draw on the budgets of the handlers they walk.
        let outer_steps = FUNCTION_STEPS.with(|tally| tally.replace(Some(HashMap::new())));
        // T2 review round 5 (F2): every function is scanned once, alone, and the whole-program
        // facts and the call summaries are both built from those scans. One scan of the whole
        // program shared its locals' maps across every function, so it grew with the function
        // count squared (4,990 helpers and their callers: 4.7 GB) and could not be stopped.
        let scans = function_scans(program);
        let facts = PassFacts::of(program, &scans);
        let outer_facts = PASS_FACTS.with(|cell| cell.replace(Some(facts)));
        if HEAP_FLOOR_CALLEE_WRITES {
            let summaries = call_summaries(program, scans);
            CALL_SUMMARIES.with(|cell| *cell.borrow_mut() = Some(summaries));
        }
        // S10 runs handler bodies, whose call sites read the summaries above,
        // so it is armed second and cleared with them.
        if HEAP_FLOOR_ACTOR_DISPATCH {
            let floors = actor_dispatch_floors(program);
            ACTOR_FLOORS.with(|cell| *cell.borrow_mut() = Some(floors));
        }
        Self {
            outer_steps,
            outer_total,
            outer_units,
            outer_facts,
        }
    }
}

impl Drop for CallSummaryScope {
    fn drop(&mut self) {
        CALL_SUMMARIES.with(|cell| *cell.borrow_mut() = None);
        ACTOR_FLOORS.with(|cell| *cell.borrow_mut() = None);
        // The tally is put back, not cleared: an outer pass keeps counting its functions' walks
        // against their budgets (cleared, its later walks would each count from zero).
        let outer = self.outer_steps.take();
        FUNCTION_STEPS.with(|tally| *tally.borrow_mut() = outer);
        let total = PASS_STEPS.with(|steps| steps.replace(self.outer_total));
        let outer_units = self.outer_units;
        OUTSIDE_UNITS.with(|units| units.set(outer_units));
        TAINT_PASS_RECORDS.with(|records| {
            if let (Some(records), Some(total)) = (records.borrow_mut().as_mut(), total) {
                records.push(total);
            }
        });
        let outer_facts = self.outer_facts.take();
        PASS_FACTS.with(|cell| *cell.borrow_mut() = outer_facts);
    }
}

/// IR-03 review round 5 (the owner's compilation cap) — what a pass reads about the whole program,
/// computed once when the pass is armed. Until round 5 each visit of an indirect call, or of a
/// `grant` whose body is not a closure literal, scanned the whole program once or twice
/// (`scan_program`, through `program_has_ffi` and `CallSummary::program_bound`), and each visit of
/// a named call searched every function for its callee (`find_function`): one visit cost as much as
/// the program, so no step count bounded it. Read through `pass_facts`, which answers only for the
/// program the facts were computed from.
struct PassFacts {
    /// The program the facts describe, by address. FAILURE DIRECTION: a lookup for any other
    /// program finds no facts and computes its answer afresh, the way it did before round 5.
    program: usize,
    /// `scan_program`'s bound on every annotation in the program.
    max_annotation: TaintLabel,
    /// `program_has_ffi`'s answer.
    has_ffi: bool,
    /// Where each function the source defines sits, by name (module, function): every kind but a
    /// lifted closure, which `closures` holds. Of two such functions sharing a name the first in
    /// program order, which `find_function`'s search would have found.
    functions: HashMap<String, (usize, usize)>,
    /// Where each lifted closure sits, by the name its literal carries (NC-1, the T3 review round
    /// 2). Apart from `functions`, so a function the source names `__closure_0` is never walked as
    /// the body of the closure lifted under that name, nor that closure taken for the function a
    /// call names. Of two sharing a name the first in program order.
    closures: HashMap<String, (usize, usize)>,
    /// Where each actor handler sits, by (actor, handler), the first in program order, as
    /// `find_handler_param_taints`' search found it (T2 review round 5, F1).
    handlers: HashMap<(String, String), (usize, usize)>,
    /// Where each actor's `init` sits, by actor, the first in program order, as
    /// `find_actor_init_param_taints`' search found it (F1).
    inits: HashMap<String, (usize, usize)>,
}

impl PassFacts {
    /// The facts, the answers `program_has_ffi`, `program_bound` and the three searches gave at
    /// each visit. The annotation bound and the extern-call flag join every function's own scan
    /// (`function_scans`, one per function in program order, so a function sharing another's name
    /// counts too) with the effect operations' parameter labels: what `scan_program` gathers in
    /// one scan, whose shared maps made it quadratic (round 5, F2). The indexes pay a step per
    /// function and per chunk of the names they hold (`charge_steps`).
    fn of(program: &TypedProgram, scans: &[(&TypedFunction, HeapScan)]) -> Self {
        let mut max_annotation = TaintLabel::Public;
        let mut has_extern_call = false;
        for (_, scan) in scans {
            max_annotation = max_annotation.lub(scan.max_annotation);
            has_extern_call |= scan.has_extern_call;
        }
        for sigs in program.effect_ops.values() {
            for sig in sigs {
                for t in &sig.param_taints {
                    max_annotation = max_annotation.lub(*t);
                }
            }
        }
        let mut functions = HashMap::new();
        let mut closures = HashMap::new();
        let mut handlers = HashMap::new();
        let mut inits = HashMap::new();
        for (m, module) in program.modules.iter().enumerate() {
            for (i, function) in module.functions.iter().enumerate() {
                // NC-1: a lifted closure is indexed apart, its name at a fixed width (B-1).
                if is_lifted_closure(function) {
                    charge_steps(1 + closure_name_steps(&function.name));
                    closures.entry(function.name.clone()).or_insert((m, i));
                } else {
                    charge_steps(1 + name_steps(&function.name));
                    functions.entry(function.name.clone()).or_insert((m, i));
                }
                match &function.kind {
                    crate::typed_ast::TypedFunctionKind::ActorHandler {
                        actor, handler, ..
                    } => {
                        charge_steps(name_steps(actor).saturating_add(name_steps(handler)));
                        handlers
                            .entry((actor.clone(), handler.clone()))
                            .or_insert((m, i));
                    }
                    crate::typed_ast::TypedFunctionKind::ActorInit { actor, .. } => {
                        charge_steps(name_steps(actor));
                        inits.entry(actor.clone()).or_insert((m, i));
                    }
                    crate::typed_ast::TypedFunctionKind::ModuleInit
                    | crate::typed_ast::TypedFunctionKind::ModuleFunction
                    | crate::typed_ast::TypedFunctionKind::Closure => {}
                }
            }
        }
        let has_ffi = has_extern_call
            || program
                .modules
                .iter()
                .flat_map(|m| m.functions.iter())
                .any(|f| callee_has_ffi(f, program));
        Self {
            program: program_address(program),
            max_annotation,
            has_ffi,
            functions,
            closures,
            handlers,
            inits,
        }
    }
}

/// T2 review round 5 (F2) — every function's own scan (`scan_function`), in program order, each
/// function once. The pass's facts and its call summaries are both built from these.
fn function_scans(program: &TypedProgram) -> Vec<(&TypedFunction, HeapScan)> {
    program
        .modules
        .iter()
        .flat_map(|m| m.functions.iter())
        .map(|f| (f, scan_function(f)))
        .collect()
}

/// A program's identity for `PassFacts`: its address, alive for the whole pass.
fn program_address(program: &TypedProgram) -> usize {
    std::ptr::from_ref(program) as usize
}

/// Read the armed pass's facts about `program`; `None` outside a pass or for another program.
fn pass_facts<R>(program: &TypedProgram, read: impl FnOnce(&PassFacts) -> R) -> Option<R> {
    PASS_FACTS.with(|cell| {
        cell.borrow()
            .as_ref()
            .filter(|facts| facts.program == program_address(program))
            .map(read)
    })
}

thread_local! {
    /// IR-03 review round 5 — the armed pass's `PassFacts`; `None` outside a pass.
    static PASS_FACTS: RefCell<Option<PassFacts>> = const { RefCell::new(None) };
}

thread_local! {
    /// S10 — the dispatch floors of every actor in the program being checked,
    /// armed by `CallSummaryScope` after the call summaries. `None` = NOT armed.
    static ACTOR_FLOORS: RefCell<Option<HashMap<String, HeapFloors>>> =
        const { RefCell::new(None) };
}

/// The actor a function belongs to, if it is that actor's `init` or one of
/// its message handlers. Total over `TypedFunctionKind` (no `_` arm).
fn actor_of(function: &TypedFunction) -> Option<&str> {
    use crate::typed_ast::TypedFunctionKind;
    match &function.kind {
        TypedFunctionKind::ActorInit { actor, .. }
        | TypedFunctionKind::ActorHandler { actor, .. } => Some(actor),
        TypedFunctionKind::ModuleInit
        | TypedFunctionKind::ModuleFunction
        | TypedFunctionKind::Closure => None,
    }
}

/// S10 — the floors every `init`/handler of each actor starts at: the least
/// fixpoint of "run every one of them once more from the current floors and
/// join what they leave behind". The `while`/`for` fixpoints carry the floors
/// across ITERATIONS; the actor dispatch loop — persistent `mut` state
/// re-entered per message, in an order the checker does not track — carried
/// nothing, so a handler that wrote `buf[s & 1] = 1` under a condition and a
/// handler that read `buf[0]` first (or another handler entirely) read the
/// secret's bit back at a clean floor (round-3 review; the two-handler forms
/// `buf[s & 1] = 1` / `store8(4096, s)` then `buf[0]` / `load8(4096)` too).
/// Bodies are walked with a discarded diagnostic sink — the real diagnostics
/// are emitted by `check_function` from the converged entry — and `@Flow`
/// positions are instantiated at @Secret (fail closed: the label that
/// instantiates them is a message payload this pass does not see).
///
/// FAILURE DIRECTION: fail closed, and imprecise the same way S7 is — the
/// floors are per ACTOR, not per state cell, so one handler's secret write
/// floors every state read in every handler of that actor. The corpus cost
/// is measured (2 tool actors carry state at all). A fixpoint that does not
/// converge inside its bound means the floors are not monotone — a bug —
/// and that actor takes the top floors rather than the last iterate.
fn actor_dispatch_floors(program: &TypedProgram) -> HashMap<String, HeapFloors> {
    let mut by_actor: BTreeMap<&str, Vec<&TypedFunction>> = BTreeMap::new();
    for function in program.modules.iter().flat_map(|m| m.functions.iter()) {
        if let Some(actor) = actor_of(function) {
            by_actor.entry(actor).or_default().push(function);
        }
    }
    let entry = program_entry_floors(program);
    by_actor
        .into_iter()
        .map(|(actor, functions)| {
            let mut floors = entry;
            // Two floors, each raised at most three times (the lattice has four
            // labels): six non-converging rounds at most, so eight suffice.
            for _ in 0..8 {
                let mut next = floors;
                for function in &functions {
                    next = next.lub(function_exit_floors(function, program, floors));
                }
                if next == floors {
                    return (actor.to_owned(), floors);
                }
                floors = next;
            }
            (
                actor.to_owned(),
                HeapFloors {
                    raw_load: TaintLabel::Secret,
                    typed_read: TaintLabel::Secret,
                },
            )
        })
        .collect()
}

/// S10 — the floors one `init`/handler body leaves behind when entered at
/// `entry`: the same walk `check_function_body` makes, into a discarded sink.
fn function_exit_floors(
    function: &TypedFunction,
    program: &TypedProgram,
    entry: HeapFloors,
) -> HeapFloors {
    let mut instance = function.clone();
    for param in &mut instance.params {
        if param.flow {
            param.taint = TaintLabel::Secret;
        }
    }
    if instance.ret_flow {
        instance.ret_taint = TaintLabel::Secret;
    }
    let walk = BodyWalkScope::enter(&instance.name);
    let mut env = function_entry_env(&instance, entry);
    let mut sink = Vec::new();
    check_block(&instance.body, &mut env, &instance, program, &mut sink);
    // IR-03 — a walk past the budget stopped early, so the floors it reached are not the body's.
    // FAILURE DIRECTION: the top floors, under which every state read is refused. This cannot
    // decide whether the program compiles. If the function's budget is spent (`FUNCTION_STEPS`),
    // its diagnostic walk stops at once and refuses it (S009), and the top floors decide what else
    // is reported beside that refusal: the actor's other handlers are checked from them
    // (`an_actor_dispatch_walk_past_the_budget_takes_the_top_floors`). If the pass's total is
    // spent (round 5), no function is checked at all and the compilation is refused (S010).
    if walk.steps(&format!("S10 {}", instance.name)) > TAINT_WORK_LIMIT || pass_exhausted() {
        return HeapFloors {
            raw_load: TaintLabel::Secret,
            typed_read: TaintLabel::Secret,
        };
    }
    env.floors
}

/// S10 — the entry floors of `function`: its actor's dispatch floors if it is
/// an `init` or a handler, else the program-wide entry floors (S3). FAILURE
/// DIRECTION: an actor missing from an armed map, or a map that is not armed
/// at all, is a bug in this pass, and the function then starts at the TOP
/// floors — every state read is rejected rather than any accepted.
fn function_entry_floors(function: &TypedFunction, program: &TypedProgram) -> HeapFloors {
    let Some(actor) = actor_of(function) else {
        return program_entry_floors(program);
    };
    if !HEAP_FLOOR_ACTOR_DISPATCH {
        return program_entry_floors(program);
    }
    ACTOR_FLOORS
        .with(|cell| cell.borrow().as_ref().and_then(|m| m.get(actor).copied()))
        .unwrap_or(HeapFloors {
            raw_load: TaintLabel::Secret,
            typed_read: TaintLabel::Secret,
        })
}

/// S5 (region side) — a callee that can raw-write THROUGH a pointer it was
/// handed has written into that pointer's M6 REGION, exactly as the inline
/// `RawWrite` arm records for the caller's own stores. The floors cover every
/// READ of those bytes; this covers the pointer itself REACHING a sink unread:
/// `tool_main` returning `out << 32 | n` hands the host the buffer a callee
/// filled with a @Secret it minted (`sigil check` accepted it and `sigil forge`
/// printed the bit on main — the round-6 review's seventh channel). `written`
/// is the label the floors take: the callee's annotation bound joined with the
/// site taint (arguments, pc, and what the callee may have read). Slots are
/// numbered captures-first, so a named callee's arguments start at
/// `slot_base` = its capture count. FAILURE DIRECTION: `All` (an unnamed
/// callee, an oversized slot index, a scan that did not converge) taints EVERY
/// argument's regions — fail closed. M6 PROVENANCE (round 9): an argument's
/// regions are `regions_of`, total over the expression — a parameter of the
/// caller (`tool_main`'s own `input_ptr`, the host's buffer), a callee's
/// result, arithmetic of any kind and a pointer read out of an aggregate all
/// have them — and an argument with NO region (a bare constant, an integer)
/// filling a written-through slot, or one holding UNKNOWN, taints UNKNOWN,
/// which every regioned pointer of this frame folds. So does a callee whose
/// summary says `writes_unregioned`: a write it could not attribute may have
/// landed in any buffer the caller holds. An argument with SEVERAL candidate
/// regions (rebound on one path of a merge) taints every candidate.
fn taint_written_argument_regions(
    env: &mut TaintEnv,
    summary: CallSummary,
    slot_base: usize,
    args: &[TypedExpr],
    written: TaintLabel,
    program: &TypedProgram,
) {
    if written <= TaintLabel::Public {
        return;
    }
    if summary.writes_unregioned {
        env.taint_region(UNKNOWN_REGION, written);
    }
    for (index, arg) in args.iter().enumerate() {
        if summary.writes_through.covers(slot_base + index) {
            let mut regions = env.regions_of(arg, program);
            if regions.is_empty() {
                regions.insert(UNKNOWN_REGION);
            }
            for region in regions {
                env.taint_region(region, written);
            }
        }
    }
}

/// The S5 summary of `name`. FAILURE DIRECTION: with no map armed, or with the
/// name absent from it, the caller takes the program-wide bound — fail closed,
/// never cheaper than the computed summary.
fn call_summary(name: &str, program: &TypedProgram) -> CallSummary {
    CALL_SUMMARIES
        .with(|cell| cell.borrow().as_ref().and_then(|m| m.get(name).copied()))
        .unwrap_or_else(|| CallSummary::program_bound(program))
}

/// Whether a value of static type `ty` lives in linear memory — EXACTLY the
/// types `air::lower_type` lowers to `AirType::Ptr` (a pointer local whose
/// payload is a heap cell). Total over `Type` (no `_` arm): a new variant must
/// be classified here or this fails to compile. Check-time-only variants that
/// `lower_type` ICEs on (`Generic`, HKT, markers, `Never`) are classified as
/// heap-resident — fail closed — since an unerased one cannot be proven scalar.
fn is_heap_resident(ty: &crate::type_check::Type) -> bool {
    use crate::type_check::Type;
    match ty {
        Type::Unit
        | Type::Error
        | Type::Bool
        | Type::I32
        | Type::U32
        | Type::I64
        | Type::U64
        | Type::F64
        | Type::IntLit(_)
        | Type::Region => false,
        Type::U256
        | Type::I256
        | Type::Str
        | Type::Named(_, _)
        | Type::Cap(_, _)
        | Type::ActorRef(_)
        | Type::Generic(_)
        | Type::Array { .. }
        | Type::Tuple(_)
        | Type::Fn(_, _, _, _)
        | Type::Ref(_, _)
        | Type::Slice(_)
        | Type::Ptr(_)
        | Type::MutPtr(_)
        | Type::HktVar { .. }
        | Type::HktApp { .. }
        | Type::TypeCtor(_)
        | Type::StateMarker(_)
        | Type::Never => true,
    }
}

/// S4 — whether evaluating `expr` READS bytes of a live typed value out of
/// linear memory, i.e. bytes a raw store could have overwritten: an element /
/// field / slice / `?` projection, any intrinsic (they operate over aggregates
/// and their results are extracted from memory), a plain use of a
/// heap-resident local (the whole value is its bytes), ANY state field read
/// (S10 — a state cell is a cell of the persistent heap whatever its type: a
/// scalar `count` lives behind the state pointer, not in a wasm local, so a
/// raw store in another handler can clobber it), and — S11 — a `str` literal
/// or an f-string: its bytes are SHARED static data placed once at
/// `STATIC_DATA_BASE` and never re-initialized, so `"AAAAAAAA" ==
/// "AAABAAAA"` after a raw store into them observes the store (verified
/// end-to-end on main). Every other kind either computes on wasm locals or
/// MATERIALIZES a fresh cell, which no earlier store can have touched. Total
/// over `TypedExprKind` and over `Literal` (an `Int256` literal builds a
/// fresh 32-byte cell from immediates; only `Str` points into static data).
fn reads_typed_memory(expr: &TypedExpr) -> bool {
    match &expr.kind {
        TypedExprKind::Index(_)
        | TypedExprKind::FieldAccess(_)
        | TypedExprKind::Slice(_)
        | TypedExprKind::Try(_)
        | TypedExprKind::StateField(_) => true,
        // An intrinsic reads typed memory unless it touches no memory at all
        // (M6 ADDRESS LABEL, round 10): `alloc` moves the bump pointer and
        // reads no byte, the three CT intrinsics compute on the 64 bits they
        // are given, a width conversion rewrites a local, and a trap reads
        // nothing. Each operand of those already carries its own floor from
        // wherever it was read, so the result has nothing left to join —
        // while every other intrinsic reads THROUGH a typed receiver or is a
        // raw read (`intrinsic_memory`) and keeps the floor. Until round 10
        // every intrinsic was floored, so after a `@SecretCT` raw store a
        // fresh `alloc` was a `@SecretCT` pointer (CT006 on the next store
        // through it) and `ct_eq` over two @Public values was `@SecretCT`.
        TypedExprKind::Intrinsic(i) => !matches!(
            i.kind,
            TypedIntrinsicKind::Alloc
                | TypedIntrinsicKind::CtEq
                | TypedIntrinsicKind::CtSelect
                | TypedIntrinsicKind::CtLt
                | TypedIntrinsicKind::IntConvert { .. }
                | TypedIntrinsicKind::Trap
                | TypedIntrinsicKind::TrapIf
        ),
        TypedExprKind::Local(_) => is_heap_resident(&expr.ty),
        // S11: with the switch off, a literal is not a read — round 4's hole.
        TypedExprKind::Literal(lit) => HEAP_FLOOR_STATIC_READS && literal_reads_static(lit),
        TypedExprKind::FString(_) => HEAP_FLOOR_STATIC_READS,
        TypedExprKind::Binary(_)
        | TypedExprKind::Call(_)
        | TypedExprKind::ArrayLit(_)
        | TypedExprKind::RecordConstruct(_)
        | TypedExprKind::EnumConstruct(_)
        | TypedExprKind::ClosureConstruct(_)
        | TypedExprKind::Borrow(_)
        | TypedExprKind::Grant(_)
        | TypedExprKind::Handle(_)
        | TypedExprKind::Perform(_)
        | TypedExprKind::ClauseHandle(_)
        | TypedExprKind::Resume(_)
        | TypedExprKind::Declassify(_)
        | TypedExprKind::DeclassifyCt(_)
        | TypedExprKind::ResultCtor(_)
        | TypedExprKind::Send(_)
        | TypedExprKind::Ask(_)
        | TypedExprKind::Spawn(_)
        | TypedExprKind::CapSplit(_)
        | TypedExprKind::CapDraw(_)
        | TypedExprKind::CapRestrict(_)
        | TypedExprKind::Mint(_)
        | TypedExprKind::ExternCall(_)
        | TypedExprKind::IndirectCall(_)
        | TypedExprKind::Region(_) => false,
    }
}

/// S11 — whether a literal's VALUE lives in the shared static-data segment
/// (`wasm.rs::collect_static_data` interns exactly `AirValue::StrLit`). Total
/// over `Literal` (no `_` arm).
fn literal_reads_static(lit: &crate::ast::Literal) -> bool {
    use crate::ast::Literal;
    match lit {
        Literal::Str(_) => true,
        Literal::Int(_) | Literal::Int256(_) | Literal::Float(_) | Literal::Bool(_) => false,
    }
}

/// S11 — whether matching `pattern` reads static bytes: a `str` literal
/// pattern compares the scrutinee against the interned literal
/// (`emit_str_bytes_eq_parts` over `AirValue::StrLit`, no header). The parser
/// does not admit a `str` pattern today (P018 at the arm), so this is a
/// fail-closed fence against a parser change, not a live arm. Total over
/// `TypedPattern` (no `_` arm).
fn pattern_reads_static(pattern: &crate::type_check::TypedPattern) -> bool {
    use crate::type_check::TypedPattern;
    match pattern {
        TypedPattern::Literal(lit) => literal_reads_static(lit),
        TypedPattern::Range { lo, hi } => literal_reads_static(lo) || literal_reads_static(hi),
        TypedPattern::Wildcard
        | TypedPattern::Binding(_)
        | TypedPattern::EnumVariant { .. }
        | TypedPattern::Array { .. } => false,
    }
}

/// Syntactic facts the S3 and S5 floors are built from. `scan_program`
/// accumulates them over a whole program; `scan_function` over one function's
/// own body (S5's per-callee summary, before the call-graph closure).
struct HeapScan {
    /// The lub of every taint annotation in the program: parameters, returns,
    /// captures (actor state), `let` labels, and effect-operation contracts.
    max_annotation: TaintLabel,
    has_extern_call: bool,
    /// S5 — a write into linear memory at an EXISTING address: a raw store, a
    /// slot write, or an assignment through a PROJECTED place (`a[i] = v`,
    /// `r.f = v`, both heap cells — possibly the CALLER's, handed over as a
    /// `@Mut` parameter). Raises BOTH caller floors.
    writes_memory: bool,
    /// S5 (round 4) — a heap-resident value is BUILT here: a record, array,
    /// enum, `Result`/`Option`, tuple, `str`, `u256`, closure, cap or ref
    /// materialized into FRESH cells. The intraprocedural S2 rule notes every
    /// such value at the choke point; this is its interprocedural twin, keyed
    /// on the same `is_heap_resident` predicate. A callee that only builds
    /// `[s, 0]` and returns 0 leaves `s` in memory for the caller's next raw
    /// load (verified end-to-end on main and round 3: 42 / 7 at byte 5 of a
    /// dump). Raises the caller's RAW-load floor only — fresh cells overlap no
    /// live typed value, exactly S2's argument.
    materializes: bool,
    /// S8 — a raw memory read (`IntrinsicMemory::RawRead`) is reachable from
    /// this callee: its result may carry bytes the CALLER's floor labels.
    reads_raw: bool,
    /// S11 — a TYPED memory read (`reads_typed_memory`: a projection, an
    /// intrinsic, a heap-resident local, a state field, a `str` literal or an
    /// f-string, or a `str` match pattern) is reachable from this callee. Its
    /// result may carry bytes the CALLER's typed-read floor labels: a string
    /// literal is SHARED static data, so a raw store in the caller lands in
    /// bytes the callee's `"…".byte_at(k)` reads back (round-4 review, 2a /
    /// 07 end-to-end). Coarse by choice — any typed read, not only literals.
    reads_typed: bool,
    /// S5 — a call whose target this scan cannot name: an indirect call, an
    /// effect `perform`, an actor `send`/`ask`/`spawn`, a `grant` of a closure
    /// that is not a literal. Fail closed: a summary with this set takes the
    /// PROGRAM-WIDE bound instead of a callee's.
    unknown_call: bool,
    /// S5 — the direct callees named in this body, for the call-graph closure.
    /// A closure LITERAL is an edge to its lifted body (S9): the body runs
    /// whenever the value is invoked, which this scan cannot place, so its
    /// construct site is where the edge lives (fail closed). The scan lists a
    /// literal in `closures`; the closure joins it here under its key
    /// (`keyed_scans`).
    calls: Vec<String>,
    /// The T3 review, round 2 (B-1, NC-1) — the closure literals in this body, by the names the
    /// type checker gave them, in the order the scan meets them: where each closure's key comes
    /// from (`keyed_scans`).
    closures: Vec<String>,
    /// S5 (region side) — the slots whose pointer a raw write IN THIS BODY
    /// goes through (the join of the roots of every operand of every raw
    /// write), plus every pointer handed to a callee this scan cannot name.
    /// The call-graph closure adds what named callees write through.
    writes_through: SlotSet,
    /// S5 (region side) — every call edge with its per-argument roots.
    call_arg_roots: Vec<CallEdge>,
    /// S5 (region side) — the slots each local is rooted in: seeded with the
    /// function's captures and parameters, grown (never shrunk) by every
    /// `let` / rebind whose value MENTIONS a rooted local anywhere. Every name
    /// a `let` binds is present (at `NONE` if unrooted), so `rooted.len()`
    /// bounds the fixpoint in `scan_function`.
    rooted: BTreeMap<String, SlotSet>,
    /// S5 (region side) — the running join of the rooted locals mentioned
    /// since `scan_roots` last reset it.
    mentioned: SlotSet,
    /// M6 PROVENANCE (round 9) — each local's syntactic provenance: what
    /// `TaintEnv::regions_of` will say about a pointer bound to it, decided
    /// without an env. Seeded with the captures and parameters (regioned at
    /// entry), grown (joined, never narrowed) by every `let` / rebind and by
    /// every projected-place write into an aggregate — the fixpoint variable
    /// beside `rooted`.
    prov: BTreeMap<String, Prov>,
    /// M6 PROVENANCE (round 9) — the provenance of every raw write's ADDRESS
    /// in this body. Rebuilt each pass; `call_summaries` decides which are
    /// unregioned against the final return facts of the callees they name (its
    /// pre-pass resolves those first).
    store_prov: Vec<Prov>,
    /// M6 PROVENANCE (round 9) — the joined provenance of every `return`
    /// value: what a caller's `regions_of` must say about this function's
    /// result (`CallSummary::returns_pointer` / `returns_unknown`, resolved in
    /// the closure's pre-pass). Rebuilt each pass.
    return_prov: Prov,
}

impl HeapScan {
    /// A scan that has observed nothing. `max_annotation` @Public and every
    /// flag false is the BOTTOM of the lattice the S5 fixpoint ascends.
    fn empty() -> Self {
        Self {
            max_annotation: TaintLabel::Public,
            has_extern_call: false,
            writes_memory: false,
            materializes: false,
            reads_raw: false,
            reads_typed: false,
            unknown_call: false,
            calls: Vec::new(),
            closures: Vec::new(),
            writes_through: SlotSet::NONE,
            call_arg_roots: Vec::new(),
            rooted: BTreeMap::new(),
            mentioned: SlotSet::NONE,
            prov: BTreeMap::new(),
            store_prov: Vec::new(),
            return_prov: Prov::default(),
        }
    }

    /// T2 review round 5 (F2) — the facts of a scan stopped before it saw the whole body, each at
    /// its fail-closed end: every slot written through, a store of unknown provenance, a callee
    /// it cannot name (so its summary takes the program-wide bound), memory written and read,
    /// a host call, and an annotation at @Secret.
    fn give_up(&mut self) {
        self.writes_through = SlotSet::All;
        self.store_prov.push(Prov::unknown());
        self.unknown_call = true;
        self.writes_memory = true;
        self.materializes = true;
        self.reads_raw = true;
        self.reads_typed = true;
        self.has_extern_call = true;
        self.max_annotation = self.max_annotation.lub(TaintLabel::Secret);
    }

    /// Clear what one pass of `scan_function` rebuilds from scratch (the
    /// edges and the attributions), keeping `rooted` — the fixpoint variable —
    /// and the idempotent flags.
    fn restart_pass(&mut self) {
        self.calls.clear();
        self.closures.clear();
        self.call_arg_roots.clear();
        self.writes_through = SlotSet::NONE;
        self.mentioned = SlotSet::NONE;
        self.store_prov.clear();
        self.return_prov = Prov::default();
    }

    /// M6 PROVENANCE (round 9) — a local's provenance, as `TaintEnv::regions_of`
    /// reads a `Local` leaf: a name no `let`, rebind, parameter or capture
    /// introduced (a pattern binding the scan does not follow) is UNKNOWN —
    /// fail closed, never a pointer the scan quietly declares attributed.
    fn prov_of(&self, name: &str) -> Prov {
        let prov = self.prov.get(name).cloned().unwrap_or_else(Prov::unknown);
        charge_steps(prov.weight().saturating_add(name_steps(name)));
        prov
    }

    /// Widen a local's provenance by what a `let`, a rebind or a write into
    /// the aggregate it names can have made it point into (join, never
    /// replace — the fixpoint variable may only grow).
    fn prov_bind(&mut self, name: &str, prov: Prov) {
        charge_steps(name_steps(name));
        self.prov.entry(name.to_owned()).or_default().join(&prov);
    }

    /// The slots a local is rooted in (`NONE` for a name never rooted).
    fn roots_of(&self, name: &str) -> SlotSet {
        self.rooted.get(name).copied().unwrap_or(SlotSet::NONE)
    }

    /// Root `name` in `roots` (a `let` or a rebind). Monotone: a later rebind
    /// to a fresh `alloc` does NOT clear an earlier root — the scan is
    /// flow-insensitive by choice, so a pointer that ever derived from a slot
    /// stays attributed to it (fail closed; the M6 env is the precise one).
    fn root(&mut self, name: &str, roots: SlotSet) {
        charge_steps(name_steps(name));
        let slot = self.rooted.entry(name.to_owned()).or_insert(SlotSet::NONE);
        *slot = slot.lub(roots);
    }
}

/// M6 PROVENANCE (round 9) — where a pointer-valued expression can point, as a
/// SYNTACTIC scan can tell (the scan's twin of `TaintEnv::regions_of`, which
/// has the env): into a buffer this frame names (`attributed` — a regioned
/// local, a parameter, a capture, an `alloc`), into UNKNOWN (`unknown` — a raw
/// read, a state field, an unnamed callee, an extern call's cell, anywhere in
/// the expression), or into whatever a named callee returns — a pointer, and
/// then also what its arguments pointed into, exactly when
/// `CallSummary::returns_pointer`, which only the closure knows. `calls` are
/// the callees at the TOP of the expression (their result IS the value),
/// `inner` the callees nested inside another call's arguments (their result
/// reaches the value only through a pointer-returning call). FLAT by design:
/// a first cut nested each call's argument provenance inside it, and on the
/// u256 module's `x = f(x)` chains the scan's fixpoint deepened that nest on
/// every pass and never converged (the pass bound was reached through a stack
/// overflow). Two name sets and two flags form a finite lattice, and the
/// flattening loses precision only in the SAFE direction: an UNKNOWN leaf or
/// an unknown-returning callee inside an argument counts even when the
/// enclosing call returns no pointer, so a store through such a result is
/// read as unregioned where `regions_of` would have read it as empty — the
/// same UNKNOWN, reached by both callers of `regions_of`. The join is
/// field-wise, so a local's provenance only widens across the scan's passes.
#[derive(Debug, Clone, PartialEq, Eq, Default)]
struct Prov {
    attributed: bool,
    unknown: bool,
    calls: BTreeSet<String>,
    inner: BTreeSet<String>,
}

impl Prov {
    /// IR-03 review round 5 — the steps one copy or resolution of this provenance costs: one, and
    /// one per callee name it holds and per `NAME_BYTES_PER_STEP` bytes of each.
    fn weight(&self) -> usize {
        self.calls
            .iter()
            .chain(self.inner.iter())
            .map(|name| 1 + name_steps(name))
            .fold(1, usize::saturating_add)
    }

    fn attributed() -> Self {
        Self {
            attributed: true,
            ..Self::default()
        }
    }

    fn unknown() -> Self {
        Self {
            unknown: true,
            ..Self::default()
        }
    }

    /// Field-wise join; idempotent, so the scan's fixpoint can re-apply it.
    fn join(&mut self, other: &Self) {
        // Round 5: the call-summary pass's work is charged; a join copies `other`'s names.
        charge_steps(other.weight());
        self.attributed |= other.attributed;
        self.unknown |= other.unknown;
        self.calls.extend(other.calls.iter().cloned());
        self.inner.extend(other.inner.iter().cloned());
    }

    /// The provenance of a call's result from the joined provenance of its
    /// arguments: the callee is a top call, the arguments' callees move inside,
    /// an UNKNOWN leaf among the arguments stays UNKNOWN (safe direction, see
    /// above), and an attributed argument does NOT make the result attributed —
    /// only a pointer-returning callee does (`regions_of` mints it fresh).
    fn call(callee: &str, args: &Self) -> Self {
        charge_steps(args.weight().saturating_add(name_steps(callee)));
        let mut inner = args.calls.clone();
        inner.extend(args.inner.iter().cloned());
        Self {
            attributed: false,
            unknown: args.unknown,
            calls: BTreeSet::from([callee.to_owned()]),
            inner,
        }
    }

    /// Whether `regions_of` would find some region here: a buffer leaf, or a
    /// top callee that returns a pointer (its result is minted a fresh region,
    /// and aliases its arguments). A callee the summaries do not name takes the
    /// program-wide bound, which returns one (fail closed).
    fn resolve_attributed(&self, summaries: &HashMap<String, CallSummary>) -> bool {
        self.attributed
            || self
                .calls
                .iter()
                .any(|callee| summaries.get(callee).is_none_or(|s| s.returns_pointer))
    }

    /// Whether `regions_of` would find UNKNOWN here: an UNKNOWN leaf anywhere,
    /// or a callee — at the top or inside an argument — whose result may be a
    /// pointer it could not attribute.
    fn resolve_unknown(&self, summaries: &HashMap<String, CallSummary>) -> bool {
        self.unknown
            || self
                .calls
                .iter()
                .chain(self.inner.iter())
                .any(|callee| summaries.get(callee).is_none_or(|s| s.returns_unknown))
    }

    /// Whether `regions_of` would taint UNKNOWN for this address: it holds an
    /// UNKNOWN leaf, or no buffer leaf at all (an empty region set is read as
    /// UNKNOWN by both callers of `regions_of`).
    fn is_unregioned(&self, summaries: &HashMap<String, CallSummary>) -> bool {
        self.resolve_unknown(summaries) || !self.resolve_attributed(summaries)
    }
}

/// M6 PROVENANCE (round 9) — the scan-side twin of `TaintEnv::regions_of`,
/// arm for arm and TOTAL over `TypedExprKind` (no `_` arm), so the two cannot
/// drift apart silently: every leaf `regions_of` reads as a region is
/// `attributed` here, every leaf it reads as UNKNOWN is `unknown`, and a call
/// is deferred to the closure through `calls`. Pure: it reads `acc.prov` and
/// nothing else, so it may run beside `scan_expr` on the same expression.
fn scan_prov(expr: &TypedExpr, acc: &HeapScan) -> Prov {
    // Round 5: a node visited, like `regions_of`'s.
    charge_steps(1usize.saturating_add(node_name_steps(expr)));
    let mut prov = Prov::default();
    match &expr.kind {
        TypedExprKind::Literal(_)
        | TypedExprKind::CapRestrict(_)
        | TypedExprKind::CapSplit(_)
        | TypedExprKind::CapDraw(_)
        | TypedExprKind::Mint(_)
        | TypedExprKind::Send(_)
        | TypedExprKind::Spawn(_)
        | TypedExprKind::Region(_)
        | TypedExprKind::FString(_) => {}
        TypedExprKind::Local(name) => prov.join(&acc.prov_of(name)),
        TypedExprKind::StateField(_)
        | TypedExprKind::ExternCall(_)
        | TypedExprKind::Ask(_)
        | TypedExprKind::Perform(_)
        | TypedExprKind::Handle(_)
        | TypedExprKind::ClauseHandle(_) => prov.unknown = true,
        TypedExprKind::Call(c) => {
            let mut args = Prov::default();
            for arg in &c.args {
                args.join(&scan_prov(arg, acc));
            }
            prov.join(&Prov::call(&c.callee, &args));
        }
        TypedExprKind::IndirectCall(c) => {
            prov.join(&acc.prov_of(&c.callee_local));
            for arg in &c.args {
                prov.join(&scan_prov(arg, acc));
            }
            prov.unknown = true;
        }
        TypedExprKind::Grant(g) => {
            prov.join(&scan_prov(&g.body, acc));
            prov.unknown = true;
        }
        TypedExprKind::Intrinsic(i) => match intrinsic_memory(&i.kind) {
            IntrinsicMemory::RawRead => prov.unknown = true,
            IntrinsicMemory::RawWrite | IntrinsicMemory::CheckedWrite | IntrinsicMemory::Inert => {
                if matches!(i.kind, TypedIntrinsicKind::Alloc) {
                    prov.attributed = true;
                } else {
                    for arg in &i.args {
                        prov.join(&scan_prov(arg, acc));
                    }
                }
            }
        },
        TypedExprKind::ResultCtor(r) => prov.join(&scan_prov(&r.value, acc)),
        TypedExprKind::EnumConstruct(e) => {
            for field in &e.fields {
                prov.join(&scan_prov(field, acc));
            }
        }
        TypedExprKind::Try(t) => prov.join(&scan_prov(&t.value, acc)),
        TypedExprKind::Binary(b) => {
            prov.join(&scan_prov(&b.lhs, acc));
            prov.join(&scan_prov(&b.rhs, acc));
        }
        TypedExprKind::RecordConstruct(r) => {
            for (_, field) in &r.fields {
                prov.join(&scan_prov(field, acc));
            }
        }
        TypedExprKind::FieldAccess(f) => prov.join(&scan_prov(&f.object, acc)),
        TypedExprKind::ArrayLit(a) => {
            for element in &a.elements {
                prov.join(&scan_prov(element, acc));
            }
        }
        TypedExprKind::Index(i) => {
            prov.join(&scan_prov(&i.array, acc));
            prov.join(&scan_prov(&i.index, acc));
        }
        TypedExprKind::Slice(s) => {
            prov.join(&scan_prov(&s.array, acc));
            if let Some(start) = &s.start {
                prov.join(&scan_prov(start, acc));
            }
            if let Some(end) = &s.end {
                prov.join(&scan_prov(end, acc));
            }
        }
        TypedExprKind::ClosureConstruct(c) => {
            for cap in &c.captures {
                prov.join(&acc.prov_of(&cap.name));
            }
        }
        TypedExprKind::Borrow(b) => prov.join(&scan_prov(&b.inner, acc)),
        TypedExprKind::Resume(r) => prov.join(&scan_prov(&r.value, acc)),
        TypedExprKind::Declassify(d) => prov.join(&scan_prov(&d.value, acc)),
        TypedExprKind::DeclassifyCt(d) => prov.join(&scan_prov(&d.value, acc)),
    }
    prov
}

/// S5 (region side) — the slots the locals mentioned ANYWHERE inside `expr`
/// are rooted in: `let q = p`, `let q = p + 8`, `let q = f(p)` and
/// `store8(p + i, v)` all mention `p`. Coarse and fail closed — a mention is
/// enough; no attempt is made to decide that a derived value is not a pointer
/// into the same region. The outer running join keeps what was mentioned so
/// far, so a nested `let` inside `expr` cannot lose an outer mention.
fn scan_roots(expr: &TypedExpr, acc: &mut HeapScan) -> SlotSet {
    let outer = std::mem::replace(&mut acc.mentioned, SlotSet::NONE);
    scan_expr(expr, acc);
    let roots = acc.mentioned;
    acc.mentioned = outer.lub(roots);
    roots
}

fn scan_program(program: &TypedProgram) -> HeapScan {
    let mut acc = HeapScan::empty();
    for module in &program.modules {
        for f in &module.functions {
            for p in f.params.iter().chain(f.captures.iter()) {
                // A `@Flow` parameter's label is an instantiation placeholder,
                // not a source: the real label must originate elsewhere.
                if !p.flow {
                    acc.max_annotation = acc.max_annotation.lub(p.taint);
                }
            }
            if !f.ret_flow {
                acc.max_annotation = acc.max_annotation.lub(f.ret_taint);
            }
            scan_stmts(&f.body.statements, &mut acc);
        }
    }
    for sigs in program.effect_ops.values() {
        for sig in sigs {
            for t in &sig.param_taints {
                acc.max_annotation = acc.max_annotation.lub(*t);
            }
        }
    }
    acc
}

/// Total over `TypedStmt` (no `_` arm): a forgotten statement kind is a
/// compile error, not a silently unscanned `let` annotation.
fn scan_stmts(stmts: &[TypedStmt], acc: &mut HeapScan) {
    for stmt in stmts {
        // T2 review round 5 (F2): a scan stops once the pass's total is spent. FAILURE DIRECTION:
        // it gives up as `scan_function` does at its bound, every fact at its fail-closed end;
        // the compilation is refused (S010), so they decide nothing.
        if pass_exhausted() {
            acc.give_up();
            return;
        }
        // Round 5: a statement visited by the call-summary pass's scans.
        charge_steps(1);
        match stmt {
            TypedStmt::Let(s) => {
                if let Some(t) = s.taint {
                    acc.max_annotation = acc.max_annotation.lub(t);
                }
                // S5 (region side): the bound name is rooted wherever its value
                // mentions a rooted local (`let q = p + 8`).
                let roots = scan_roots(&s.value, acc);
                acc.root(&s.name, roots);
                // M6 PROVENANCE (round 9): and points wherever its value can.
                let prov = scan_prov(&s.value, acc);
                acc.prov_bind(&s.name, prov);
            }
            TypedStmt::Assign(s) => {
                // S5: a bare `x = v` rebinds a local (a wasm local or a scalar
                // stack slot); ANY other place — `a[i] = v`, `r.f = v`, an actor
                // state field — writes a cell in linear memory. Fail closed: the
                // default arm is the memory-writing one.
                if !matches!(s.place.kind, TypedExprKind::Local(_)) {
                    acc.writes_memory = true;
                }
                scan_expr(&s.place, acc);
                let roots = scan_roots(&s.value, acc);
                // S5 (region side): a rebind roots the local like a `let`. A
                // pointer stored INTO memory (`a[0] = p`) is not tracked by any
                // slot — the unregioned-pointer boundary the block comment
                // discloses (HF-1).
                let prov = scan_prov(&s.value, acc);
                if let TypedExprKind::Local(name) = &s.place.kind {
                    acc.root(name, roots);
                    acc.prov_bind(name, prov);
                } else if let Some(root) = place_root_local(&s.place) {
                    // M6 PROVENANCE (round 9): an aggregate holds what is
                    // stored into it — the inline arm's rule, mirrored.
                    acc.prov_bind(root, prov);
                }
            }
            TypedStmt::Expr(s) => scan_expr(&s.expr, acc),
            TypedStmt::If(s) => {
                scan_expr(&s.condition, acc);
                scan_stmts(&s.then_branch.statements, acc);
                scan_stmts(&s.else_branch.statements, acc);
            }
            TypedStmt::Match(s) => {
                scan_expr(&s.scrutinee, acc);
                for arm in &s.arms {
                    // S11: a `str` literal pattern reads the interned literal.
                    if pattern_reads_static(&arm.pattern) {
                        acc.reads_typed = true;
                    }
                    if let Some(g) = &arm.guard {
                        scan_expr(g, acc);
                    }
                    scan_stmts(&arm.body.statements, acc);
                }
            }
            TypedStmt::While(s) => {
                scan_expr(&s.condition, acc);
                scan_stmts(&s.body.statements, acc);
            }
            TypedStmt::ForIn(s) => {
                scan_expr(&s.iterable, acc);
                scan_stmts(&s.body, acc);
            }
            TypedStmt::ForRange(s) => {
                scan_expr(&s.start, acc);
                scan_expr(&s.end, acc);
                scan_stmts(&s.body, acc);
            }
            TypedStmt::Return(s) => {
                if let Some(v) = &s.value {
                    scan_expr(v, acc);
                    // M6 PROVENANCE (round 9): what the result can point into.
                    let prov = scan_prov(v, acc);
                    acc.return_prov.join(&prov);
                }
            }
            TypedStmt::Break(_) | TypedStmt::Continue(_) => {}
        }
    }
}

/// Total over `TypedExprKind` (no `_` arm), descending into every nested
/// block so a `let` annotation inside a `handle`/`region`/`grant` body and an
/// extern call anywhere are both seen. Closure BODIES are separate lifted
/// functions in `module.functions`, scanned by `scan_program` directly and
/// reached from their construct site as a call edge (S9).
fn scan_expr(expr: &TypedExpr, acc: &mut HeapScan) {
    // Round 5: a node visited, like `compute_expr_taint`'s.
    charge_steps(1usize.saturating_add(node_name_steps(expr)));
    // S11: the interprocedural twin of the S4 choke point, keyed on the same
    // predicate — a typed read here is a read of memory the CALLER's floor may
    // label (shared static data at the least), so the result carries it.
    if reads_typed_memory(expr) {
        acc.reads_typed = true;
    }
    // S5 (round 4): the interprocedural twin of the S2 choke point, keyed on
    // the same predicate — any heap-resident value that is not a plain re-read
    // of a local or state field was BUILT into fresh cells here.
    if is_heap_resident(&expr.ty)
        && !matches!(
            expr.kind,
            TypedExprKind::Local(_) | TypedExprKind::StateField(_)
        )
    {
        acc.materializes = true;
    }
    match &expr.kind {
        TypedExprKind::Literal(_)
        | TypedExprKind::StateField(_)
        | TypedExprKind::CapRestrict(_) => {}
        TypedExprKind::Local(name) => {
            // S5 (region side): a mention of a rooted local — what `scan_roots`
            // collects for the enclosing `let`, argument or store operand.
            acc.mentioned = acc.mentioned.lub(acc.roots_of(name));
        }
        TypedExprKind::ClosureConstruct(c) => {
            // S9: the lifted body is a callee this scan CAN name; it runs
            // whenever the closure is invoked (here, for a `grant`; anywhere
            // later, for a stored closure), so its writes and reads are this
            // function's. Fail closed: the edge is taken even if the closure is
            // never called. Listed by the name the type checker gave it; the
            // closure keys it (`keyed_scans`).
            acc.closures.push(c.synthesized_name.clone());
            // S5 (region side): the lifted body's CAPTURE slots (numbered first
            // in its own scan) are filled by these locals, so a write through a
            // captured pointer is a write through whatever these are rooted in.
            // The closure VALUE mentions its captures too: a local holding it
            // (`let f = fn..`, later `grant`ed or called indirectly) inherits
            // their roots.
            let roots: Vec<SlotSet> = c
                .captures
                .iter()
                .map(|cap| acc.roots_of(&cap.name))
                .collect();
            for r in &roots {
                acc.mentioned = acc.mentioned.lub(*r);
            }
            let arg_prov: Vec<Prov> = c
                .captures
                .iter()
                .map(|cap| acc.prov_of(&cap.name))
                .collect();
            acc.call_arg_roots.push(CallEdge {
                callee: c.synthesized_name.clone(),
                arg_roots: roots,
                arg_prov,
                params: false,
            });
        }
        TypedExprKind::Call(c) => {
            // S5: a named callee — the edge the call-graph closure walks, with
            // each argument's roots for the region side.
            acc.calls.push(c.callee.clone());
            let roots: Vec<SlotSet> = c.args.iter().map(|a| scan_roots(a, acc)).collect();
            let arg_prov: Vec<Prov> = c.args.iter().map(|a| scan_prov(a, acc)).collect();
            acc.call_arg_roots.push(CallEdge {
                callee: c.callee.clone(),
                arg_roots: roots,
                arg_prov,
                params: true,
            });
        }
        TypedExprKind::Intrinsic(i) => {
            // S5/S8: the ONE classification the intraprocedural arm also uses
            // (`intrinsic_memory`, total over the enum). A raw or checked write
            // raises both caller floors (`CallSummary::floors`); a raw read
            // marks the result as carrying the caller's raw-load floor.
            let operand_roots: Vec<SlotSet> = i.args.iter().map(|a| scan_roots(a, acc)).collect();
            match intrinsic_memory(&i.kind) {
                IntrinsicMemory::RawRead => acc.reads_raw = true,
                IntrinsicMemory::RawWrite => {
                    acc.writes_memory = true;
                    // M6 PROVENANCE (round 9): the write goes THROUGH its
                    // ADDRESS operand alone (`raw_write_address`) — a pointer
                    // passed as the VALUE is not written through (round 4
                    // joined every operand; with parameters regioned that would
                    // taint an integer argument for being stored). The address's
                    // provenance is recorded for the closure, which decides,
                    // once the callee summaries exist, whether the write is one
                    // no region of this frame can name. A write intrinsic the
                    // helper cannot position is recorded UNKNOWN (fail closed).
                    match raw_write_address(&i.kind)
                        .and_then(|index| i.args.get(index).map(|address| (index, address)))
                    {
                        Some((index, address)) => {
                            acc.writes_through = acc.writes_through.lub(operand_roots[index]);
                            let prov = scan_prov(address, acc);
                            acc.store_prov.push(prov);
                        }
                        None => acc.store_prov.push(Prov::unknown()),
                    }
                }
                IntrinsicMemory::CheckedWrite => acc.writes_memory = true,
                IntrinsicMemory::Inert => {}
            }
        }
        TypedExprKind::ResultCtor(r) => scan_expr(&r.value, acc),
        TypedExprKind::EnumConstruct(e) => {
            for f in &e.fields {
                scan_expr(f, acc);
            }
        }
        TypedExprKind::Try(t) => scan_expr(&t.value, acc),
        TypedExprKind::Send(s) => {
            // S5: an actor handler is not a named callee here — fail closed.
            // Region side: it may write through every pointer handed to it.
            acc.unknown_call = true;
            for a in &s.args {
                let handed = scan_roots(a, acc);
                acc.writes_through = acc.writes_through.lub(handed);
            }
        }
        TypedExprKind::Ask(a) => {
            acc.unknown_call = true;
            for x in &a.args {
                let handed = scan_roots(x, acc);
                acc.writes_through = acc.writes_through.lub(handed);
            }
            scan_expr(&a.timeout, acc);
        }
        TypedExprKind::Spawn(s) => {
            acc.unknown_call = true;
            for a in &s.args {
                let handed = scan_roots(a, acc);
                acc.writes_through = acc.writes_through.lub(handed);
            }
        }
        TypedExprKind::Binary(b) => {
            scan_expr(&b.lhs, acc);
            scan_expr(&b.rhs, acc);
        }
        TypedExprKind::RecordConstruct(r) => {
            for (_, e) in &r.fields {
                scan_expr(e, acc);
            }
        }
        TypedExprKind::FieldAccess(f) => scan_expr(&f.object, acc),
        TypedExprKind::CapSplit(s) => scan_expr(&s.amount, acc),
        TypedExprKind::CapDraw(d) => scan_expr(&d.amount, acc),
        TypedExprKind::Mint(m) => scan_expr(&m.target, acc),
        TypedExprKind::ArrayLit(a) => {
            for e in &a.elements {
                scan_expr(e, acc);
            }
        }
        TypedExprKind::Index(i) => {
            scan_expr(&i.array, acc);
            scan_expr(&i.index, acc);
        }
        TypedExprKind::Slice(s) => {
            scan_expr(&s.array, acc);
            if let Some(e) = &s.start {
                scan_expr(e, acc);
            }
            if let Some(e) = &s.end {
                scan_expr(e, acc);
            }
        }
        TypedExprKind::Borrow(b) => scan_expr(&b.inner, acc),
        TypedExprKind::Grant(g) => {
            scan_expr(&g.cap, acc);
            // S9: a closure LITERAL body is reached as a call edge by the
            // `ClosureConstruct` arm above; any other body (a local holding a
            // closure) names no target this scan can follow — fail closed.
            // Region side: that local's roots are its captures' (the construct
            // arm mentions them), and the body may write through them all.
            let handed = scan_roots(&g.body, acc);
            if !matches!(g.body.kind, TypedExprKind::ClosureConstruct(_)) {
                acc.unknown_call = true;
                acc.writes_through = acc.writes_through.lub(handed);
            }
        }
        TypedExprKind::Handle(h) => scan_stmts(&h.body.statements, acc),
        TypedExprKind::Perform(p) => {
            // S5: the handler clause that runs this operation is chosen
            // dynamically — not a named callee. Fail closed, and on the region
            // side it may write through every pointer handed to it.
            acc.unknown_call = true;
            for a in &p.args {
                let handed = scan_roots(a, acc);
                acc.writes_through = acc.writes_through.lub(handed);
            }
        }
        TypedExprKind::ClauseHandle(c) => {
            scan_expr(&c.scrutinee, acc);
            for clause in &c.clauses {
                scan_stmts(&clause.body.statements, acc);
            }
        }
        TypedExprKind::Resume(r) => scan_expr(&r.value, acc),
        TypedExprKind::Declassify(d) => {
            scan_expr(&d.value, acc);
            scan_expr(&d.cap, acc);
        }
        TypedExprKind::DeclassifyCt(d) => {
            scan_expr(&d.value, acc);
            scan_expr(&d.cap, acc);
        }
        TypedExprKind::ExternCall(e) => {
            acc.has_extern_call = true;
            for a in &e.args {
                scan_expr(a, acc);
            }
        }
        TypedExprKind::Region(r) => {
            scan_expr(&r.limit, acc);
            scan_stmts(&r.body.statements, acc);
        }
        TypedExprKind::IndirectCall(c) => {
            // S5: `Type::Fn` names no target — fail closed, exactly as S1 does
            // for the FFI question at an indirect call. Region side: the body
            // may write through every argument AND through the captures the
            // closure local is rooted in.
            acc.unknown_call = true;
            let mut handed = acc.roots_of(&c.callee_local);
            for a in &c.args {
                handed = handed.lub(scan_roots(a, acc));
            }
            acc.writes_through = acc.writes_through.lub(handed);
        }
        TypedExprKind::FString(fs) => {
            for p in &fs.parts {
                if let crate::typed_ast::TypedFStringPart::Hole(h) = p {
                    scan_expr(h, acc);
                }
            }
        }
    }
}

/// Bind every name a pattern introduces at `taint`, pointing into `regions` —
/// the scrutinee's (M6 PROVENANCE, round 9): a name bound out of a tuple, an
/// enum field or an array element reads a PART of the scrutinee, so a pointer
/// among those parts keeps its regions (and a part the scrutinee got from a raw
/// read keeps UNKNOWN). An empty set clears the name, as a `let` of a
/// non-pointer does.
fn bind_pattern_taint(
    pattern: &crate::type_check::TypedPattern,
    taint: TaintLabel,
    regions: &RegionSet,
    env: &mut TaintEnv,
) {
    use crate::type_check::TypedPattern;
    match pattern {
        TypedPattern::Binding(name) => {
            env.bind(name, taint);
            env.set_region(name, cloned_regions(regions));
        }
        TypedPattern::EnumVariant { bindings, .. } => {
            for (name, _) in bindings {
                env.bind(name, taint);
                env.set_region(name, cloned_regions(regions));
            }
        }
        // Array/slice destructuring (Phase 5): each named element and the named
        // rest slice inherit the scrutinee's taint (they are values read out of it).
        TypedPattern::Array {
            elem_binds, rest, ..
        } => {
            for (name, _) in elem_binds {
                if let Some(name) = name {
                    env.bind(name, taint);
                    env.set_region(name, cloned_regions(regions));
                }
            }
            if let Some((Some(rest_name), _)) = rest {
                env.bind(rest_name, taint);
                env.set_region(rest_name, cloned_regions(regions));
            }
        }
        TypedPattern::Literal(_) | TypedPattern::Range { .. } | TypedPattern::Wildcard => {}
    }
}

/// Compute the taint of an expression. Folds in pc_taint via lub.
/// CT enforcement (CT005–CT007, CT010, CT014, CT015, CT017) emits
/// diagnostics at the point of detection. See `docs/specs/secret-ct.md`
/// §3.2 and §10.
///
/// HEAP FLOOR choke point (BUG-2): every expression passes through
/// here exactly once, so the two type-keyed rules live here and nowhere else —
/// S4 floors the result of a typed memory read, and S2 notes a heap-resident
/// value as a memory write. The per-kind logic is in
/// `compute_expr_taint_unfloored`; keeping the floors out of it means an arm
/// with an early `return` cannot skip them.
fn compute_expr_taint(
    expr: &TypedExpr,
    env: &mut TaintEnv,
    current_fn: &TypedFunction,
    program: &TypedProgram,
    diagnostics: &mut Vec<Diagnostic>,
) -> TaintLabel {
    charge_steps(1usize.saturating_add(node_name_steps(expr)));
    if steps_exhausted() {
        return TaintLabel::Public;
    }
    let mut taint = compute_expr_taint_unfloored(expr, env, current_fn, program, diagnostics);
    // S4: the bytes this read returns may have been overwritten by an earlier
    // raw store at an address the checker never verified (fail closed).
    if reads_typed_memory(expr) {
        taint = taint.lub(env.floors.typed_read);
    }
    // S2: a heap-resident value is bytes in linear memory a later raw load can
    // reach. A plain re-read of a local/state field allocates nothing (its bytes
    // were noted when it was created, bound at entry, or assigned), so it is
    // exempt — otherwise every use of a public record under a secret branch
    // would raise the floor through the pc join for no write.
    if is_heap_resident(&expr.ty)
        && !matches!(
            expr.kind,
            TypedExprKind::Local(_) | TypedExprKind::StateField(_)
        )
    {
        env.note_memory_write(taint);
    }
    taint
}

fn compute_expr_taint_unfloored(
    expr: &TypedExpr,
    env: &mut TaintEnv,
    current_fn: &TypedFunction,
    program: &TypedProgram,
    diagnostics: &mut Vec<Diagnostic>,
) -> TaintLabel {
    let base = match &expr.kind {
        TypedExprKind::Literal(_) => TaintLabel::Public,

        TypedExprKind::Local(name) => env.lookup(name),

        // A state READ carries the field's declared taint (bound in `env` from
        // the actor captures). The anti-laundering guard is on the WRITE side:
        // an `init` assignment into a state field is taint-sink-checked against
        // the field's declared label (see the Assign handling), so a @Secret
        // value cannot be stored into a @Public state field and read back clean.
        TypedExprKind::StateField(name) => env.lookup(name),

        TypedExprKind::Binary(b) => {
            let l = compute_expr_taint(&b.lhs, env, current_fn, program, diagnostics);
            let r = if matches!(
                b.op,
                crate::ast::BinaryOp::LogicalAnd | crate::ast::BinaryOp::LogicalOr
            ) {
                if l.is_ct() {
                    diagnostics.push(Diagnostic::error(
                        codes::T020,
                        "secret-dependent short-circuit branch: left operand has taint @SecretCT (T020 / CT001)"
                            .to_string(),
                        Some(expr.span),
                    ));
                    // Refused before descent, as `if` is (CT001): the right operand is not
                    // analysed under a @SecretCT pc, which the live environment must never hold.
                    l
                } else {
                    // FG-2: the right operand runs only on the left operand's value — an `if`
                    // arm, checked by the `if` statement's join in the live environment (until
                    // FG-2 it was analysed in a clone that was dropped, with whatever its callees
                    // wrote).
                    let (rhs, ()) = check_two_way_branch(
                        env,
                        l,
                        diagnostics,
                        |e, d| compute_expr_taint(&b.rhs, e, current_fn, program, d),
                        |_, _| (),
                    );
                    rhs
                }
            } else {
                compute_expr_taint(&b.rhs, env, current_fn, program, diagnostics)
            };
            // CT007 (T026) — variable-time division. Reject if either operand
            // has taint @SecretCT (division micro-ops on most CPUs are
            // data-dependent). Only `/` is checked HERE. `%` (Mod) exists and
            // is not: a @SecretCT remainder is refused by the formal gate's
            // DivRem policy (`formal.rs`, `Div | Mod`) and surfaces as I013,
            // not T026 (pinned by
            // `ct007_rem_with_secret_ct_operand_rejected_only_by_formal_gate`).
            // `<<`/`>>` (Shl/Shr) are the CT008 arm just below (T034).
            if b.op == crate::ast::BinaryOp::Div && (l.is_ct() || r.is_ct()) {
                diagnostics.push(Diagnostic::error(
                    codes::T026,
                    "variable-time division: operand has taint @SecretCT (T026 / CT007)"
                        .to_string(),
                    Some(expr.span),
                ));
            }
            // CT008 (T034) — variable-time shift AMOUNT. A shift by a
            // data-dependent count is variable-time on cores without a barrel
            // shifter and on microcoded shift paths, so the count leaks through
            // timing. Only the RIGHT operand (the amount) is checked: the VALUE
            // being shifted is exempt because a shift by a @Public count has a
            // latency that depends on the count alone, never on the bits moved
            // — that is exactly how constant-time code masks and rotates a
            // secret, so rejecting it would ban the sound idiom. The check is
            // on the operand's LABEL, not its syntactic form, so a `let`-copied
            // or arithmetic-derived @SecretCT amount is rejected the same way.
            // Fails CLOSED: a @SecretCT amount is refused outright; there is no
            // constant-time shift-by-secret lowering to fall back to. Compound
            // `<<=`/`>>=` desugar to this same `Binary` node (parser
            // `compound_assign_op`), so they are covered here too. Before this
            // arm the program compiled with an empty diagnostic set (measured
            // 2026-09-20 on main ae026aec; closed 2026-09-30, `tests/attack/
            // KNOWN_GAPS.md` §CT008).
            if matches!(b.op, crate::ast::BinaryOp::Shl | crate::ast::BinaryOp::Shr) && r.is_ct() {
                diagnostics.push(Diagnostic::error(
                    codes::T034,
                    "variable-time shift: shift amount has taint @SecretCT (T034 / CT008)"
                        .to_string(),
                    Some(expr.span),
                ));
            }
            // CT018 (T033) — secret-dependent string content comparison.
            // `str` `==`/`!=` lowers to an early-exit byte loop
            // (`AirStmt::StrBytesEq`), so both its trip count AND the fuel it
            // burns reveal the length of the common prefix.
            //
            // This has to be caught HERE: taint runs on the typed AST, strictly
            // before `air::lower`, so by the time the loop exists the labels are
            // gone. And it has to be a rejection rather than a constant-time
            // lowering — taint results are not carried into lowering, a
            // branch-free compare still leaks `min(len_a, len_b)` through trip
            // count and fuel, and `ct_eq`/`ct_select`/`ct_lt` are integer-only
            // so there is nothing to build one from.
            //
            // KEEP THIS PREDICATE IN STEP WITH `is_str_eq` in `air.rs` — it must
            // gate exactly the expressions that take that lowering. Widening one
            // without the other silently un-guards the loop.
            if matches!(b.op, crate::ast::BinaryOp::Eq | crate::ast::BinaryOp::NotEq)
                && matches!(b.lhs.ty, crate::type_check::Type::Str)
                && matches!(b.rhs.ty, crate::type_check::Type::Str)
                && (l.is_ct() || r.is_ct())
            {
                diagnostics.push(Diagnostic::error(
                    codes::T033,
                    "secret-dependent string content comparison: `str` `==`/`!=` operand has \
                     taint @SecretCT (T033 / CT018)"
                        .to_string(),
                    Some(expr.span),
                ));
            }
            l.lub(r)
        }

        TypedExprKind::Call(c) => {
            // Return taint = lub(callee ret_taint, arg taints)
            let arg_taints: Vec<TaintLabel> = c
                .args
                .iter()
                .map(|a| compute_expr_taint(a, env, current_fn, program, diagnostics))
                .collect();
            let args_taint = arg_taints
                .iter()
                .copied()
                .fold(TaintLabel::Public, TaintLabel::lub);
            let Some(callee) = find_function(program, &c.callee) else {
                internal_taint_error(
                    format!(
                        "taint checker: typed call target `{}` was not found",
                        c.callee
                    ),
                    expr.span,
                    diagnostics,
                );
                return args_taint.lub(env.effective_pc());
            };
            // HEAP FLOOR (S1): a callee whose effect row carries `FFI` may have
            // made the host write guest memory before returning to us.
            if callee_has_ffi(callee, program) {
                env.note_ffi_boundary();
            }
            // HEAP FLOOR (S5): whatever the CALLEE wrote into linear memory is
            // reachable from HERE the moment it returns — including a @Secret it
            // minted itself and stored through a pointer we handed it, which no
            // intraprocedural rule can see. Raising the caller's floors by the
            // callee's summary is the interprocedural STORE direction (the LOAD
            // direction — a callee reading memory its caller dirtied — is S3's,
            // still off). Fail closed: an unresolved callee takes the
            // program-wide bound.
            // The callee's writes happen under THIS site's pc, so the pc joins
            // the arguments: a `@Mut` write made only under `if secret { .. }`
            // leaks the branch, exactly as the intraprocedural S2 rule says.
            // HEAP FLOOR (S8): and a callee that raw-reads memory reads it at
            // THIS site's floors — `str_from_bytes(b, 13)` in the stdlib forges
            // a view over bytes the caller's `[s, 0]` left behind — so the
            // caller's floor is an implicit argument: it joins the site taint
            // (the callee may store what it read) and the result below.
            let summary = call_summary(&c.callee, program);
            let read_floor = summary.read_floor(env.floors);
            if HEAP_FLOOR_CALLEE_WRITES {
                let site_taint = args_taint.lub(env.effective_pc()).lub(read_floor);
                env.raise_floors(summary.floors(site_taint));
                // HEAP FLOOR (S5, region side): the floors cover every READ of
                // what the callee wrote; the pointer it wrote THROUGH can reach
                // a sink unread (`return out << 32 | n` hands the host the
                // buffer). Taint that argument's M6 region as the inline store
                // arm would have.
                taint_written_argument_regions(
                    env,
                    summary,
                    callee.captures.len(),
                    &c.args,
                    summary.annotation.lub(site_taint),
                    program,
                );
            }
            check_typed_arity(
                &format!("typed call `{}`", c.callee),
                arg_taints.len(),
                callee.params.len(),
                expr.span,
                diagnostics,
            );
            if has_flow_position(callee) {
                record_flow_call(expr.span, args_taint);
            }
            for ((arg, arg_taint), param) in c.args.iter().zip(&arg_taints).zip(&callee.params) {
                // Taint polymorphism: a `@Flow` parameter has no fixed label to
                // check against — it accepts any of `FLOW_INSTANTIATIONS`, and
                // the callee's body has been verified at each of them. The
                // argument's label is not discarded: it joins into `args_taint`
                // below, so the result carries it forward. `@SecretCT` is the
                // one label a `@Flow` body was NOT checked at (its CT discipline
                // constrains the code itself), so it is rejected here.
                if param.flow {
                    if arg_taint.is_ct() {
                        diagnostics.push(Diagnostic::error(
                            codes::T030,
                            format!(
                                "cannot pass @SecretCT value to taint-polymorphic function `{}` \
                                 parameter `{}`: `@Flow` does not quantify over @SecretCT, whose \
                                 constant-time discipline constrains the callee's body (T030)",
                                c.callee,
                                name_excerpt(&param.name)
                            ),
                            Some(arg.span),
                        ));
                    }
                    continue;
                }
                check_argument_taint(
                    *arg_taint,
                    param.taint,
                    || {
                        format!(
                            "function `{}` parameter `{}`",
                            c.callee,
                            name_excerpt(&param.name)
                        )
                    },
                    arg.span,
                    diagnostics,
                );
            }
            // AGG2b-4 (HOLE-TAINT): a `push` into a `mut Vec<scalar>` actor-state
            // field routes to a `$state`-suffixed monomorph instance (AGG2b-2). The
            // pushed element lands in the field's PERSISTENT heap and is read back at
            // the field's DECLARED taint, so a higher-taint value pushed in launders
            // to @Public on read-back (the Vec sibling of the F007 message-boundary
            // and the projected-place state-write sinks). The `$state` suffix —
            // reserved from user paths (T271) — marks EXACTLY this store; `args[0]`
            // is the receiver (rooted at the state field), `args[1..]` the pushed
            // value(s). Sink-check each pushed value against the rooted field's
            // declared taint, mirroring the `Assign`-into-`StateField` sink. A bare
            // `v.push(@Secret);` (an `Expr` statement whose value taint is otherwise
            // discarded) is now caught, not just the `let n = v.push(@Secret)` form.
            if c.callee.ends_with(crate::air::STATE_VEC_MONO_SUFFIX)
                && let Some(root) = c.args.first().and_then(place_root_statefield)
            {
                let declared = env.lookup(root);
                for stored in arg_taints.iter().skip(1) {
                    if !stored.can_flow_to(declared) {
                        diagnostics.push(Diagnostic::error(
                            codes::T001,
                            format!(
                                "cannot push @{stored:?} value into actor state Vec `{root}` \
                                 declared @{declared:?} without declassification (T001)"
                            ),
                            Some(expr.span),
                        ));
                    }
                }
            }
            // `-> T @Flow`: the result's label is the one that flowed in. The
            // join over ALL arguments (not just the `@Flow` ones) is the same
            // conservative rule the non-polymorphic path uses — a value the
            // callee could have derived its result from cannot be dropped.
            // S8: nor can the memory it read (`read_floor`, @Public unless the
            // callee raw-reads).
            if callee.ret_flow {
                args_taint.lub(read_floor)
            } else {
                callee.ret_taint.lub(args_taint).lub(read_floor)
            }
        }

        TypedExprKind::Intrinsic(intrinsic) => {
            // Compute per-arg taints once so CT checks and the join share work.
            let arg_taints: Vec<TaintLabel> = intrinsic
                .args
                .iter()
                .map(|arg| compute_expr_taint(arg, env, current_fn, program, diagnostics))
                .collect();
            let args_taint = arg_taints
                .iter()
                .copied()
                .fold(TaintLabel::Public, TaintLabel::lub);
            // The per-kind arms below carry the CT rules only; the heap-floor
            // behavior is applied ONCE after the match, from the total
            // `intrinsic_memory` classification, so no arm can forget it.
            let base = match &intrinsic.kind {
                TypedIntrinsicKind::Alloc => {
                    // CT015 (T029) — allocation size must not depend on
                    // @SecretCT data (heap layout is observable).
                    if let Some(size_taint) = arg_taints.first()
                        && size_taint.is_ct()
                    {
                        diagnostics.push(Diagnostic::error(
                            codes::T029,
                            "secret-dependent allocation size: alloc(n) with n @SecretCT (T029 / CT015)"
                                .to_string(),
                            Some(expr.span),
                        ));
                    }
                    args_taint
                }
                TypedIntrinsicKind::Load8 | TypedIntrinsicKind::Store8 => {
                    // CT006 (T025) — secret-dependent address. First arg is
                    // the pointer; cache state leaks the access pattern. The
                    // pattern is the pointer's BITS (`address_label`, M6
                    // ADDRESS LABEL), not the contents its buffer holds: a
                    // `@SecretCT` byte stored through `out` leaves `out`'s
                    // bits public and the next `store8(out + 1, ..)` through
                    // it constant-time. A pointer shape whose bits cannot be
                    // read off falls back to the conflated label (fail closed).
                    if let Some((ptr, ptr_taint)) = intrinsic.args.iter().zip(&arg_taints).next()
                        && env.value_bits(ptr, *ptr_taint).is_ct()
                    {
                        diagnostics.push(Diagnostic::error(
                            codes::T025,
                            "secret-dependent memory address: load8/store8 with ptr @SecretCT (T025 / CT006)"
                                .to_string(),
                            Some(expr.span),
                        ));
                    }
                    args_taint
                }
                // Slot intrinsics inherit lub of inputs, identical to other
                // intrinsics. Future PRs can refine to propagate per-slot
                // stored taint if the use case arises.
                TypedIntrinsicKind::SlotNew { .. } => args_taint,
                TypedIntrinsicKind::SlotPut | TypedIntrinsicKind::SlotTake => args_taint,
                // CT006 (T025) — `vec_load`/`vec_store` are indexed memory
                // access, so a secret-dependent element ADDRESS leaks the
                // access pattern (which slot is touched is cache-observable),
                // exactly like load8/store8. The address is `base` (arg 0) +
                // `index` (arg 1); the bound and the stored value do not affect
                // it. The result inherits the conservative lub of inputs (heap
                // contents are not precisely taint-tracked — same limitation as
                // a load8 from a buffer a secret was stored into).
                TypedIntrinsicKind::VecStore { .. } | TypedIntrinsicKind::VecLoad { .. } => {
                    // Base and index on their BITS (`address_label`), exactly
                    // as `load8`/`store8` read the pointer.
                    if intrinsic
                        .args
                        .iter()
                        .zip(&arg_taints)
                        .take(2)
                        .any(|(operand, taint)| env.value_bits(operand, *taint).is_ct())
                    {
                        diagnostics.push(Diagnostic::error(
                            codes::T025,
                            "secret-dependent memory address: vec_load/vec_store with a @SecretCT base or index (T025 / CT006)"
                                .to_string(),
                            Some(expr.span),
                        ));
                    }
                    args_taint
                }
                // PR AF / N20-AF: array/slice length and is_empty
                // results inherit the receiver's taint via the lub
                // of args. A `.len()` on a `@Secret` array yields a
                // `@Secret` u32. (`.is_empty()` similarly.) This is
                // the conservative join; future PR can downgrade if
                // a `pub fn` boundary needs to declassify.
                TypedIntrinsicKind::ArrayLen { .. }
                | TypedIntrinsicKind::SliceLen
                | TypedIntrinsicKind::ArrayIsEmpty { .. }
                | TypedIntrinsicKind::SliceIsEmpty
                // Phase-1 completion: `.contains(x)` (bool result) and slice
                // `.first()`/`.last()` (`Option<T>`) inherit the receiver's
                // (and needle's) taint via the lub — a `.contains` over a
                // `@Secret` array, or an element pulled from one, is `@Secret`.
                // Same conservative-join policy as `.len()`/`.is_empty()`.
                | TypedIntrinsicKind::ArrayContains { .. }
                | TypedIntrinsicKind::SliceContains { .. }
                | TypedIntrinsicKind::SliceFirst { .. }
                | TypedIntrinsicKind::SliceLast { .. } => args_taint,
                // PR S1 / N20-S1 inheritance: Str intrinsics inherit
                // the receiver's taint via lub. `.len()` /
                // `.is_empty()` / `.byte_at(i)` on a `@Secret` Str
                // yields a `@Secret` U32. Identical policy to
                // Array/Slice intrinsics; PR S2 may declassify at
                // `pub fn` boundaries.
                TypedIntrinsicKind::StrLen
                // N-LEX: `as_output()` packs the header to an i64; the result
                // inherits the receiver's taint, identical policy to `len`.
                | TypedIntrinsicKind::StrAsOutput
                | TypedIntrinsicKind::StrIsEmpty
                | TypedIntrinsicKind::StrByteAt { .. }
                // Phase-3 integer width conversion (`.as_i32()`/etc.) inherits
                // the receiver's taint via lub — narrowing/widening an
                // `@Secret` int keeps it `@Secret`.
                | TypedIntrinsicKind::IntConvert { .. }
                // A substring inherits the receiver's taint (a view of a
                // `@Secret` Str is `@Secret`), identical policy to `byte_at`.
                | TypedIntrinsicKind::StrSubstr { .. }
                // Owned-strings PR-1: `str_from_raw(ptr, len)` taint = lub(ptr,
                // len). The header carries no BYTE taint; owned-string secrecy is
                // preserved at the OUTER builder-call boundary (a call's result
                // taint is lub(callee_ret, args) — taint_check call rule), so
                // `str_concat(@SecretCT a, _)` stays `@SecretCT` regardless.
                | TypedIntrinsicKind::StrFromRaw { .. }
                // u256 PR-U0/U1: u256 intrinsics inherit the lub of their inputs
                // (a u256/limb built from `@Secret` data is `@Secret`). Same
                // conservative-join policy as the other constructors/readers.
                | TypedIntrinsicKind::U256FromI64 { .. }
                | TypedIntrinsicKind::U256Make
                | TypedIntrinsicKind::U256Limb { .. }
                | TypedIntrinsicKind::TrapIf
                | TypedIntrinsicKind::Trap => args_taint,
                // Phase 2H §3.5: CT intrinsics are branch-free constant-time
                // primitives — the output taint is the lub of inputs (standard
                // flow). No CT-rejection rule applies because these are
                // exactly the constructs CT discipline PERMITS over @SecretCT.
                TypedIntrinsicKind::CtEq
                | TypedIntrinsicKind::CtSelect
                | TypedIntrinsicKind::CtLt => args_taint,
            };
            match intrinsic_memory(&intrinsic.kind) {
                // HEAP FLOOR: a raw read returns WHATEVER is at the address —
                // host-written bytes, a secret stored through another pointer,
                // or (for a forged `str` view) whatever every later `byte_at`
                // through it will find — so the result is floored (fail closed).
                IntrinsicMemory::RawRead => base.lub(env.floors.raw_load),
                // HEAP FLOOR (S2/S4/S6): the stored bytes are now in memory at an
                // UNCHECKED address any later raw load — or a typed read of
                // whatever aggregate the address landed in — can reach. The
                // floor takes `args_taint`, the join over EVERY operand: the
                // address (`store8(a + (s & 1), 9)` writes a @Public byte but
                // leaves `s`'s low bit in WHICH cell changed — S6, verified
                // end-to-end), the value, and for `vec_store` the caller-claimed
                // bound that decides whether the write happened at all. Joining,
                // not indexing, keeps this total over the operand list.
                IntrinsicMemory::RawWrite => {
                    env.note_raw_store(args_taint);
                    // M6 — the store taints the REGION of the pointer it goes
                    // through, so a pointer that reaches a sink UNREAD (`return
                    // out << 32 | n`: the host reads the buffer) carries what
                    // was written into it. Total over the write intrinsics: the
                    // label is the join of EVERY operand (value, address, bound)
                    // and the pc — a @Public byte at a @Secret-derived address
                    // changes WHICH cell the host sees (S6, `0900` / `0009`
                    // end-to-end on main), and `vec_store` is a raw write like
                    // `store8` (`00` / `01` on main). M6 PROVENANCE (round 9):
                    // the write goes THROUGH its ADDRESS operand alone — a
                    // pointer passed as the stored VALUE is not written
                    // through, and what a reload of it can reach is UNKNOWN's
                    // — and every region the address may point into is tainted
                    // (several candidates after a merge: all of them). An
                    // address with NO region — a bare constant, an integer — or
                    // one holding UNKNOWN taints UNKNOWN, which every regioned
                    // pointer folds (address-blind, fail closed); so does a
                    // write intrinsic `raw_write_address` cannot position.
                    let written = args_taint.lub(env.effective_pc());
                    if written > TaintLabel::Public {
                        let mut regions = match raw_write_address(&intrinsic.kind)
                            .and_then(|index| intrinsic.args.get(index))
                        {
                            Some(address) => env.regions_of(address, program),
                            None => RegionSet::new(),
                        };
                        if regions.is_empty() {
                            regions.insert(UNKNOWN_REGION);
                        }
                        for region in regions {
                            env.taint_region(region, written);
                        }
                    }
                    base
                }
                // HEAP FLOOR (S7): a slot write lands at a CHECKED address, but
                // which slot changed — and under which pc — is an observation a
                // typed read of the slot recovers, exactly like `a[i] = v`.
                IntrinsicMemory::CheckedWrite => {
                    env.note_typed_place_write(args_taint);
                    base
                }
                IntrinsicMemory::Inert => base,
            }
        }

        TypedExprKind::FieldAccess(f) => {
            // Try per-field tracking if object is a local
            if let TypedExprKind::Local(name) = &f.object.kind {
                env.lookup_field(name, &f.field)
            } else {
                compute_expr_taint(&f.object, env, current_fn, program, diagnostics)
            }
        }

        TypedExprKind::Index(i) => {
            let arr = compute_expr_taint(&i.array, env, current_fn, program, diagnostics);
            let idx = compute_expr_taint(&i.index, env, current_fn, program, diagnostics);
            // CT005 (T024) — secret-dependent index. The loaded address is
            // observable via cache state; reject any @SecretCT-tainted index.
            if idx.is_ct() {
                diagnostics.push(Diagnostic::error(
                    codes::T024,
                    "secret-dependent index: arr[i] with i @SecretCT (T024 / CT005)".to_string(),
                    Some(expr.span),
                ));
            }
            arr.lub(idx)
        }

        // PR AF / N20-AF: slice taint is the lub of the receiver's
        // taint and the bound expressions' taints (`start`, `end`).
        // Public bounds against a `@Secret` array → result is
        // `@Secret`. Verified at commit #6 by fixture
        // `af_secret_array_slice_stays_secret`.
        TypedExprKind::Slice(s) => {
            let arr = compute_expr_taint(&s.array, env, current_fn, program, diagnostics);
            let start = s
                .start
                .as_ref()
                .map(|e| compute_expr_taint(e, env, current_fn, program, diagnostics))
                .unwrap_or(TaintLabel::Public);
            let end = s
                .end
                .as_ref()
                .map(|e| compute_expr_taint(e, env, current_fn, program, diagnostics))
                .unwrap_or(TaintLabel::Public);
            // CT005 (T024) — a slice BOUND is an index: `&a[lo..hi]` puts the
            // element at `lo` at the slice's base, so a `@SecretCT` bound is a
            // secret-dependent address exactly as `a[lo]` is (M6 ADDRESS
            // LABEL, round 10). Until round 10 nothing here refused it — an
            // unannotated `let` happened to reject the slice's own label
            // (T001), and the formal kernel refused the first access through
            // it on the slice base's label (I013 detail 25), the selection
            // round 10 withdraws for aggregate bases (`formal.rs`) — so the
            // bound is checked where it is computed. The kernel still refuses
            // the shape on its own: the bounds checks branch on the bound.
            if start.is_ct() || end.is_ct() {
                diagnostics.push(Diagnostic::error(
                    codes::T024,
                    "secret-dependent index: slice bound is @SecretCT (T024 / CT005)".to_string(),
                    Some(expr.span),
                ));
            }
            arr.lub(start).lub(end)
        }

        // (HEAP FLOOR S2 for every materialized aggregate — record / array /
        // enum / f-string / `str` — is applied by TYPE at the `compute_expr_taint`
        // choke point, not per arm here.)
        TypedExprKind::ArrayLit(a) => a
            .elements
            .iter()
            .map(|e| compute_expr_taint(e, env, current_fn, program, diagnostics))
            .fold(TaintLabel::Public, TaintLabel::lub),

        // PR-E3: an f-string's taint is the lub of its hole taints (chunks Public).
        TypedExprKind::FString(fs) => fs
            .parts
            .iter()
            .filter_map(|p| match p {
                crate::typed_ast::TypedFStringPart::Hole(h) => {
                    Some(compute_expr_taint(h, env, current_fn, program, diagnostics))
                }
                crate::typed_ast::TypedFStringPart::Literal(_) => None,
            })
            .fold(TaintLabel::Public, TaintLabel::lub),

        TypedExprKind::RecordConstruct(r) => {
            // Per-field taints are tracked at let-binding time.
            // When used as an expression value, collapse to lub.
            r.fields
                .iter()
                .map(|(_, e)| compute_expr_taint(e, env, current_fn, program, diagnostics))
                .fold(TaintLabel::Public, TaintLabel::lub)
        }

        TypedExprKind::EnumConstruct(e) => e
            .fields
            .iter()
            .map(|f| compute_expr_taint(f, env, current_fn, program, diagnostics))
            .fold(TaintLabel::Public, TaintLabel::lub),

        TypedExprKind::ClosureConstruct(c) => {
            // E4 / §3.7 — Closure capture CT propagation. Look up each
            // capture's source taint from the enclosing TaintEnv and
            // type-check the synthesized closure body under that env.
            // Non-optional: omitting the propagation silently disables CT
            // for closure-using code, which crypto code routinely is.
            let capture_taints: Vec<TaintLabel> =
                c.captures.iter().map(|cap| env.lookup(&cap.name)).collect();

            // Find the lambda-lifted function by synthesized_name: the pass's index, where this
            // searched every function at every construct (T2 review round 5, F1), among the
            // lifted closures only (NC-1: a function the source names `__closure_0` is not this
            // closure's body).
            let closure_fn = find_closure(program, &c.synthesized_name);

            // A missing synthesized function must reject, but malformed or
            // recovered input must not abort the compiler process. I013 keeps
            // this CT boundary fail-closed while preserving diagnostics.
            let Some(closure_fn) = closure_fn else {
                internal_taint_error(
                    format!(
                        "CT closure propagation: synthesized closure `{}` not found in TypedProgram",
                        c.synthesized_name
                    ),
                    expr.span,
                    diagnostics,
                );
                return capture_taints
                    .into_iter()
                    .fold(TaintLabel::Public, TaintLabel::lub)
                    .lub(env.effective_pc());
            };

            // Build a fresh TaintEnv: lifted params bound at their own
            // declared taint; captures bound at the source taints from the
            // enclosing scope.
            let mut closure_env = TaintEnv::new();
            // HEAP FLOOR: the body runs no earlier than its construct site, so
            // everything reachable in memory HERE is reachable there. (It may
            // run later still, after more FFI/stores — the interprocedural
            // boundary S3 closes; S1/S2/S4 alone leave that gap, documented.)
            closure_env.floors = env.floors;
            // M6 (closure side): a captured POINTER keeps its region inside the
            // body, so a store through it there taints the same region the
            // enclosing scope reads at its sinks — `let c = fn(x) { let s
            // @Secret = 1; store8(out, s & 1); return x; }` then `return out
            // << 32 | n` printed the bit on main (the closure VALUE carries only
            // its captures' labels, and `out` is @Public). Only the captures'
            // regions are copied — a closure parameter that shadows an outer
            // pointer name must start unregioned — and `next_region` carries
            // forward so a fresh `alloc` in the body cannot collide with one
            // minted later in the enclosing scope.
            for cap in &closure_fn.captures {
                if let Some(regions) = env.region_of.get(&cap.name) {
                    closure_env
                        .region_of
                        .insert(cap.name.clone(), regions.clone());
                }
            }
            charge_env(env);
            closure_env.region_taint = env.region_taint.clone();
            closure_env.next_region = env.next_region;
            // The T3 review (B1): every visit of the construct binds each parameter and mints it a
            // region, and binds each capture: a step for each (`bind` and `set_region` charge the
            // names' bytes). Uncharged, a 4,000-parameter closure in a depth-12 guard nest took
            // 1.25 M steps and 22.9 s on the debug build, where its one-parameter twin took 0.65 s.
            charge_steps(
                closure_fn
                    .params
                    .len()
                    .saturating_mul(2)
                    .saturating_add(closure_fn.captures.len()),
            );
            for p in &closure_fn.params {
                closure_env.bind(&p.name, p.taint);
                // M6 PROVENANCE (round 9): a closure parameter is a pointer its
                // caller holds, regioned like a function's (`function_entry_env`).
                let region = closure_env.fresh_region();
                closure_env.set_region(&p.name, RegionSet::from([region]));
            }
            check_typed_arity(
                &format!("closure `{}` capture list", c.synthesized_name),
                capture_taints.len(),
                closure_fn.captures.len(),
                expr.span,
                diagnostics,
            );
            for (cap, taint) in closure_fn.captures.iter().zip(capture_taints.iter()) {
                closure_env.bind(&cap.name, *taint);
            }

            // Type-check the closure body with propagated taints. Any CT
            // violation inside the body (CT001-CT017) is emitted with the
            // violating statement's span.
            check_block(
                &closure_fn.body,
                &mut closure_env,
                closure_fn,
                program,
                diagnostics,
            );
            // HEAP FLOOR (S9): whatever the body writes — a projected secret
            // write into a captured aggregate inside a `grant`, say — is in
            // memory once the closure runs, and it runs no EARLIER than here.
            // Raising the construct site's floors floors every later read in
            // this function, a superset of the reads after the invocation
            // (fail closed even for a closure that never runs). Without this
            // the body's floors died with `closure_env` and `grant(&f, fn(c)
            // { a[0] = s; })` then `a[0]` was accepted (round-3 review).
            if HEAP_FLOOR_CLOSURE_FLOWS_BACK {
                env.raise_floors(closure_env.floors);
            }
            // M6 (closure side): what the body stored through a captured
            // pointer is in that pointer's region from here on — the body runs
            // no earlier than its construct site (fail closed even for a
            // closure that never runs, exactly as S9 treats the floors).
            for (region, taint) in &closure_env.region_taint {
                env.taint_region(*region, *taint);
            }
            env.next_region = closure_env.next_region;

            // The closure expression's own taint = lub of capture taints
            // (the closure is an opaque fat pointer carrying those values).
            capture_taints
                .into_iter()
                .fold(TaintLabel::Public, TaintLabel::lub)
        }

        TypedExprKind::Borrow(b) => {
            compute_expr_taint(&b.inner, env, current_fn, program, diagnostics)
        }

        TypedExprKind::Grant(g) => {
            // M4: a grant does not cross the ring boundary (its closure runs
            // in the caller's ring); its result carries the body's and the
            // borrowed capability's taint.
            let body_taint = compute_expr_taint(&g.body, env, current_fn, program, diagnostics);
            // Note: actual sink check is done at the return-statement level
            // inside the closure body, not here. Here we just propagate.
            let cap_taint = compute_expr_taint(&g.cap, env, current_fn, program, diagnostics);
            // HEAP FLOOR (S9): a `grant` INVOKES its body right here. A closure
            // LITERAL was just checked by the `ClosureConstruct` arm, which
            // flowed its floors back; any other body (a local holding a
            // closure) is a callee this pass cannot name, so — like an indirect
            // call — it takes the program-wide bound for what it wrote and
            // read (fail closed).
            let read_floor = if HEAP_FLOOR_CLOSURE_FLOWS_BACK
                && !matches!(g.body.kind, TypedExprKind::ClosureConstruct(_))
            {
                let bound = CallSummary::program_bound(program);
                let read_floor = bound.read_floor(env.floors);
                let site_taint = body_taint
                    .lub(cap_taint)
                    .lub(env.effective_pc())
                    .lub(read_floor);
                env.raise_floors(bound.floors(site_taint));
                read_floor
            } else {
                TaintLabel::Public
            };
            body_taint.lub(cap_taint).lub(read_floor)
        }

        TypedExprKind::Handle(h) => {
            // A handler body is an ordinary lexical block: every statement
            // participates in taint checking and the expression result, when
            // present, determines the handle expression's value taint.
            check_block(&h.body, env, current_fn, program, diagnostics)
                .unwrap_or(TaintLabel::Public)
        }

        // Effect Handlers (EH3, C-VIS): operation parameters are taint boundaries,
        // just like ordinary function parameters. A perform result conservatively
        // carries every argument's taint; clause binders retain their operation
        // parameter contracts, and resume/abort values flow into the handle result.
        TypedExprKind::Perform(p) => {
            let arg_taints: Vec<TaintLabel> = p
                .args
                .iter()
                .map(|arg| compute_expr_taint(arg, env, current_fn, program, diagnostics))
                .collect();
            let result = arg_taints
                .iter()
                .copied()
                .fold(TaintLabel::Public, TaintLabel::lub);
            let Some(op) = find_effect_op(program, &p.effect, &p.op) else {
                internal_taint_error(
                    format!(
                        "taint checker: typed effect operation `{}.{}` was not found",
                        p.effect, p.op
                    ),
                    expr.span,
                    diagnostics,
                );
                return result.lub(env.effective_pc());
            };
            check_typed_arity(
                &format!("typed perform `{}.{}`", p.effect, p.op),
                p.args.len(),
                op.param_taints.len(),
                expr.span,
                diagnostics,
            );
            for (index, ((arg, arg_taint), declared)) in p
                .args
                .iter()
                .zip(&arg_taints)
                .zip(&op.param_taints)
                .enumerate()
            {
                check_argument_taint(
                    *arg_taint,
                    *declared,
                    || format!("effect operation `{}.{}` argument {index}", p.effect, p.op),
                    arg.span,
                    diagnostics,
                );
            }
            result
        }
        TypedExprKind::ClauseHandle(c) => {
            let mut result =
                compute_expr_taint(&c.scrutinee, env, current_fn, program, diagnostics);
            for clause in &c.clauses {
                let declared_taints =
                    if let Some(op) = find_effect_op(program, &clause.effect, &clause.op) {
                        check_typed_arity(
                            &format!("typed clause `{}.{}`", clause.effect, clause.op),
                            clause.binders.len(),
                            op.param_taints.len(),
                            expr.span,
                            diagnostics,
                        );
                        op.param_taints.clone()
                    } else {
                        internal_taint_error(
                            format!(
                                "taint checker: typed effect operation `{}.{}` was not found",
                                clause.effect, clause.op
                            ),
                            expr.span,
                            diagnostics,
                        );
                        // Continue the rejected body's analysis at top taint so
                        // recovery never creates an under-tainted traversal.
                        vec![TaintLabel::Secret; clause.binders.len()]
                    };
                let mut clause_env = env.child_scope();
                // The T3 review (B1): every visit binds each binder, from the operation's declared
                // taints copied above, a step for each (`bind` charges the names' bytes) — the
                // same class as a closure's parameters.
                charge_steps(clause.binders.len().saturating_mul(2));
                for (binder, taint) in clause.binders.iter().zip(&declared_taints) {
                    clause_env.bind(binder, *taint);
                }
                if let Some(clause_taint) = check_block(
                    &clause.body,
                    &mut clause_env,
                    current_fn,
                    program,
                    diagnostics,
                ) {
                    result = result.lub(clause_taint);
                }
                // HEAP FLOOR: a clause body that did FFI or stored a secret
                // raised ITS scope's floors; the code after the handle reads
                // the same memory, so the raise flows back out (fail closed).
                env.raise_floors(clause_env.floors);
            }
            result
        }
        TypedExprKind::Resume(r) => {
            compute_expr_taint(&r.value, env, current_fn, program, diagnostics)
        }

        TypedExprKind::Declassify(d) => {
            // CT017 (T031) — declassify input contract (E2): the existing
            // `declassify` accepts only @Public/@Internal/@Secret. @SecretCT
            // inputs require `declassify_ct` first (two-step ladder).
            let value_taint = compute_expr_taint(&d.value, env, current_fn, program, diagnostics);
            // Also evaluate the cap expression for side-effect taint tracking.
            let _ = compute_expr_taint(&d.cap, env, current_fn, program, diagnostics);
            if value_taint.is_ct() {
                diagnostics.push(Diagnostic::error(
                    codes::T031,
                    "cannot declassify a @SecretCT value directly; use `declassify_ct(value, ct_cap)` first (T031 / CT017)"
                        .to_string(),
                    Some(expr.span),
                ));
            }
            // Declassification lowers taint to the target level (default: Public)
            // The actual target is stored on the AST DeclassifyExpr, but in the
            // typed AST we default to Public since that's the common case.
            TaintLabel::Public
        }

        TypedExprKind::DeclassifyCt(d) => {
            // declassify_ct lowers @SecretCT → @Secret. Per spec §3.4.1, the
            // input MUST be @SecretCT; @Public/@Internal/@Secret inputs are a
            // user error (they don't need a CT capability to begin with).
            let value_taint = compute_expr_taint(&d.value, env, current_fn, program, diagnostics);
            let _ = compute_expr_taint(&d.cap, env, current_fn, program, diagnostics);
            if !value_taint.is_ct() {
                diagnostics.push(Diagnostic::error(
                    codes::T032,
                    format!(
                        "declassify_ct input must be @SecretCT, found @{:?}; use `declassify(value, cap)` for non-CT data (T032)",
                        value_taint
                    ),
                    Some(expr.span),
                ));
            }
            // Lower @SecretCT → @Secret. Caller still needs `declassify` to
            // reach @Public (two-step chain).
            TaintLabel::Secret
        }

        TypedExprKind::ResultCtor(r) => {
            compute_expr_taint(&r.value, env, current_fn, program, diagnostics)
        }
        TypedExprKind::Try(t) => {
            let operand = compute_expr_taint(&t.value, env, current_fn, program, diagnostics);
            // FG-1: the conditional return `?` stands for — the sink, then the continuation.
            check_try_early_return(operand, expr.span, env, current_fn, diagnostics);
            operand
        }

        TypedExprKind::Send(s) => {
            let arg_taints: Vec<TaintLabel> = s
                .args
                .iter()
                .map(|a| compute_expr_taint(a, env, current_fn, program, diagnostics))
                .collect();
            let payload_taint = arg_taints
                .iter()
                .copied()
                .fold(TaintLabel::Public, TaintLabel::lub);
            // CT014 (T028) — @SecretCT payload across actor boundary.
            // Inter-actor CT analysis is anti-goal §9.9; first-cut reject.
            if payload_taint.is_ct() {
                diagnostics.push(Diagnostic::error(
                    codes::T028,
                    "cannot send @SecretCT payload across actor boundary (T028 / CT014)"
                        .to_string(),
                    Some(expr.span),
                ));
            }
            // F007 (T001) — plain @Secret/@Internal data-flow across the actor
            // boundary. The receiving handler binds each param at its DECLARED
            // taint (default @Public), so a tainted payload sent to a lower-taint
            // param is silently laundered. Check each arg against the handler's
            // declared param taint, mirroring the assignment/return sink checks.
            check_message_payload_taint(
                &s.actor,
                &s.handler,
                &arg_taints,
                program,
                expr.span,
                diagnostics,
            );
            payload_taint
        }

        TypedExprKind::Ask(a) => {
            let arg_taints: Vec<TaintLabel> = a
                .args
                .iter()
                .map(|arg| compute_expr_taint(arg, env, current_fn, program, diagnostics))
                .collect();
            let args_taint = arg_taints
                .iter()
                .copied()
                .fold(TaintLabel::Public, TaintLabel::lub);
            let timeout_taint =
                compute_expr_taint(&a.timeout, env, current_fn, program, diagnostics);
            // CT014 (T028) — @SecretCT payload across actor boundary.
            if args_taint.is_ct() || timeout_taint.is_ct() {
                diagnostics.push(Diagnostic::error(
                    codes::T028,
                    "cannot ask with @SecretCT payload or timeout across actor boundary (T028 / CT014)"
                        .to_string(),
                    Some(expr.span),
                ));
            }
            // F007 (T001) — same payload-launder check as `send` on the request
            // path. `ask` delivers `args` to the handler's params identically;
            // the reply flows back through the handler's `ret_taint` (already
            // enforced by the M4 return sink in the handler body), so only the
            // request payload needs a boundary check here.
            check_message_payload_taint(
                &a.actor,
                &a.handler,
                &arg_taints,
                program,
                expr.span,
                diagnostics,
            );
            args_taint.lub(timeout_taint)
        }

        TypedExprKind::Spawn(s) => {
            let arg_taints: Vec<TaintLabel> = s
                .args
                .iter()
                .map(|arg| compute_expr_taint(arg, env, current_fn, program, diagnostics))
                .collect();
            let payload_taint = arg_taints
                .iter()
                .copied()
                .fold(TaintLabel::Public, TaintLabel::lub);
            // Spawn is the third actor message boundary alongside send/ask. SecretCT values cannot
            // cross it because the child executes independently of the parent's CT discipline.
            if payload_taint.is_ct() {
                diagnostics.push(Diagnostic::error(
                    codes::T028,
                    "cannot spawn actor with @SecretCT init payload (T028 / CT014)".to_string(),
                    Some(expr.span),
                ));
            }
            // Plain taint must be preserved by the child init signature. Without this sink check a
            // Secret arg delivered to a default-Public init param is rebound as Public in the child.
            check_actor_init_payload_taint(&s.actor, &arg_taints, program, expr.span, diagnostics);
            // The ActorRef itself carries authority, not the data used to initialize the actor.
            TaintLabel::Public
        }

        TypedExprKind::CapSplit(split) => {
            let amount = compute_expr_taint(&split.amount, env, current_fn, program, diagnostics);
            if amount.is_ct() {
                diagnostics.push(Diagnostic::error(
                    codes::T027,
                    "cannot use @SecretCT data as a capability split amount; the host call, trap, and child fuel are observable (T027 / CT010)"
                        .to_string(),
                    Some(split.amount.span),
                ));
            } else if amount != TaintLabel::Public {
                diagnostics.push(Diagnostic::error(
                    codes::T001,
                    format!(
                        "capability split amount must be @Public, found @{amount:?}; the host call, trap, and child fuel are observable (T001)"
                    ),
                    Some(split.amount.span),
                ));
            }
            TaintLabel::Public
        }

        TypedExprKind::CapDraw(draw) => {
            let amount = compute_expr_taint(&draw.amount, env, current_fn, program, diagnostics);
            if amount.is_ct() {
                diagnostics.push(Diagnostic::error(
                    codes::T027,
                    "cannot use @SecretCT data as a capability draw amount; the host call, trap, and child fuel are observable (T027 / CT010)"
                        .to_string(),
                    Some(draw.amount.span),
                ));
            } else if amount != TaintLabel::Public {
                diagnostics.push(Diagnostic::error(
                    codes::T001,
                    format!(
                        "capability draw amount must be @Public, found @{amount:?}; the host call, trap, and child fuel are observable (T001)"
                    ),
                    Some(draw.amount.span),
                ));
            }
            TaintLabel::Public
        }

        TypedExprKind::CapRestrict(_) | TypedExprKind::Mint(_) => {
            // Capabilities-as-values: a minted capability is authority, not
            // data — always @Public-clean (the resource it authorizes is named
            // by `for <target>`, not embedded in the cap value).
            TaintLabel::Public
        }

        TypedExprKind::ExternCall(e) => {
            // CT010 (T027) — @SecretCT passed to FFI. Sigil cannot verify
            // the C side's timing properties; any @SecretCT arg crossing the
            // boundary is rejected. The value boundary itself is @Internal,
            // so ordinary @Secret arguments are rejected with T001 as well.
            let arg_taints: Vec<TaintLabel> = e
                .args
                .iter()
                .map(|arg| compute_expr_taint(arg, env, current_fn, program, diagnostics))
                .collect();
            if arg_taints.iter().any(|taint| taint.is_ct()) {
                diagnostics.push(Diagnostic::error(
                    codes::T027,
                    format!(
                        "cannot pass @SecretCT value to extern fn `{}` (T027 / CT010)",
                        e.extern_name
                    ),
                    Some(expr.span),
                ));
            }
            for (arg, taint) in e.args.iter().zip(&arg_taints) {
                if !taint.is_ct() {
                    check_argument_taint(
                        *taint,
                        TaintLabel::Internal,
                        || format!("extern function `{}` argument", e.extern_name),
                        arg.span,
                        diagnostics,
                    );
                }
            }
            // HEAP FLOOR (S1): the host wrote its result at the guest's bump
            // pointer. The RETURNED packed pointer is @Internal already; the
            // bytes it points at are reachable through any other pointer too.
            env.note_ffi_boundary();
            TaintLabel::Internal
        }

        // HOF / N19-HOF: general closure-call dispatch propagates
        // taint as lub(callee_local taint, args taints). The
        // closure body's ret_taint is opaque from the call site
        // (closures don't carry per-fn return-taint annotations
        // at the type level), so we conservatively use the local's
        // taint as a proxy for whatever the closure body returns.
        // Per N9-HOF this arm is explicit (no wildcard).
        TypedExprKind::IndirectCall(call) => {
            let callee_taint = env.lookup(&call.callee_local);
            // HEAP FLOOR (S1): `Type::Fn` carries no effect row, so the closure
            // behind this local cannot be proven FFI-free. Fail closed: if the
            // program has ANY `FFI` function, assume the closure reached one.
            if program_has_ffi(program) {
                env.note_ffi_boundary();
            }
            let arg_taints: Vec<TaintLabel> = call
                .args
                .iter()
                .map(|a| compute_expr_taint(a, env, current_fn, program, diagnostics))
                .collect();
            // `Type::Fn` carries machine types but no taint labels. Until that
            // contract is represented, accepting a non-public argument would let
            // the closure body relabel it through a public parameter. Fail closed.
            for (arg, taint) in call.args.iter().zip(&arg_taints) {
                check_argument_taint(
                    *taint,
                    TaintLabel::Public,
                    || {
                        format!(
                            "indirect-call parameter of closure `{}` (function types do not carry taint contracts)",
                            call.callee_local
                        )
                    },
                    arg.span,
                    diagnostics,
                );
            }
            let args_taint = arg_taints
                .into_iter()
                .fold(TaintLabel::Public, TaintLabel::lub);
            // HEAP FLOOR (S5/S8): the closure behind this local is not a name
            // this pass can summarize, so it takes the program-wide bound — the
            // same fail-closed treatment S1 gives the FFI question here. The
            // bound READS everything too: a closure built before a secret
            // write and invoked after it returns the caller's floored bytes
            // (`let f = fn(x) { return a[0]; }; a[0] = s; f(0)` — 42 / 7 bytes
            // end-to-end on main and round 3), so the result carries both of
            // this site's floors.
            let bound = CallSummary::program_bound(program);
            let read_floor = bound.read_floor(env.floors);
            if HEAP_FLOOR_CALLEE_WRITES {
                let site_taint = args_taint.lub(env.effective_pc()).lub(read_floor);
                env.raise_floors(bound.floors(site_taint));
                // HEAP FLOOR (S5, region side): the bound writes through EVERY
                // pointer handed over (`All`), so each argument with a region is
                // tainted — fail closed.
                taint_written_argument_regions(
                    env,
                    bound,
                    0,
                    &call.args,
                    bound.annotation.lub(site_taint),
                    program,
                );
            }
            callee_taint.lub(args_taint).lub(read_floor)
        }

        TypedExprKind::Region(r) => {
            // CT015 (T029) — region(n) { ... } with n @SecretCT. Allocation
            // size is observable via heap layout; reject.
            let limit_taint = compute_expr_taint(&r.limit, env, current_fn, program, diagnostics);
            if limit_taint.is_ct() {
                diagnostics.push(Diagnostic::error(
                    codes::T029,
                    "secret-dependent region size: region(n) with n @SecretCT (T029 / CT015)"
                        .to_string(),
                    Some(expr.span),
                ));
            }
            check_block(&r.body, env, current_fn, program, diagnostics)
                .unwrap_or(TaintLabel::Public)
        }
    };

    // Fold in lexical pc-taint and any control dependence that survives an early exit.
    base.lub(env.effective_pc())
}

/// The function a named call names: among the functions the source defines, never a lifted
/// closure sharing the name (NC-1, the T3 review round 2).
fn find_function<'a>(program: &'a TypedProgram, name: &str) -> Option<&'a TypedFunction> {
    // IR-03 review round 5: the armed pass's index, a lookup where this was a search of every
    // function at every call (`PassFacts`).
    if let Some(at) = pass_facts(program, |facts| facts.functions.get(name).copied()) {
        return at.and_then(|(m, i)| program.modules.get(m)?.functions.get(i));
    }
    search_functions(program, |f| !is_lifted_closure(f) && f.name == name)
}

/// The lifted body of the closure literal named `name`: among the lifted closures only, so a
/// function the source names like a closure is never walked as its body (NC-1, the T3 review
/// round 2).
fn find_closure<'a>(program: &'a TypedProgram, name: &str) -> Option<&'a TypedFunction> {
    if let Some(at) = pass_facts(program, |facts| facts.closures.get(name).copied()) {
        return at.and_then(|(m, i)| program.modules.get(m)?.functions.get(i));
    }
    search_functions(program, |f| is_lifted_closure(f) && f.name == name)
}

/// Outside a pass, or for a program its facts do not describe: the search behind `find_function`
/// and `find_closure`, the first function in program order `wanted` accepts, a step per function
/// compared (T2 review round 5, F1), so inside a pass it cannot cost what no step counts.
fn search_functions(
    program: &TypedProgram,
    mut wanted: impl FnMut(&TypedFunction) -> bool,
) -> Option<&TypedFunction> {
    let mut compared = 0usize;
    let found = program
        .modules
        .iter()
        .flat_map(|m| m.functions.iter())
        .find(|f| {
            compared += 1;
            wanted(f)
        });
    charge_steps(compared);
    found
}

/// Whether `function` is a lifted closure: its body runs where a literal builds its value
/// (`find_closure`, `keyed_scans`), and no named call reaches it.
fn is_lifted_closure(function: &TypedFunction) -> bool {
    matches!(function.kind, crate::typed_ast::TypedFunctionKind::Closure)
}

fn find_effect_op<'a>(
    program: &'a TypedProgram,
    effect: &str,
    op: &str,
) -> Option<&'a crate::typed_ast::EffectOpSig> {
    program.effect_ops.get(effect).and_then(|ops| {
        let found = ops.iter().position(|candidate| candidate.name == op);
        // IR-03 review round 5: a search of the effect's operations, a step for each one compared
        // and for each `NAME_BYTES_PER_STEP` bytes of the name compared with it.
        let compared = found.map_or(ops.len(), |at| at + 1);
        charge_steps(compared.saturating_mul(1 + name_steps(op)));
        found.and_then(|at| ops.get(at))
    })
}

/// Reject a malformed typed-AST invariant without aborting the compiler.
/// Source-owned arity diagnostics (T070/E007/T094/T115) should have stopped
/// production first; reaching this helper is therefore an integrity failure.
fn internal_taint_error(
    message: String,
    span: crate::span::Span,
    diagnostics: &mut Vec<Diagnostic>,
) {
    diagnostics.push(Diagnostic::error(codes::I013, message, Some(span)));
}

fn check_typed_arity(
    boundary: &str,
    actual: usize,
    expected: usize,
    span: crate::span::Span,
    diagnostics: &mut Vec<Diagnostic>,
) {
    if actual != expected {
        internal_taint_error(
            format!(
                "taint checker: {boundary} has {actual} values but target has {expected} parameters"
            ),
            span,
            diagnostics,
        );
    }
}

/// `boundary` names the sink for a diagnostic, and is formatted only when one is reported (T2 review
/// round 5, F1): formatted for every argument, a callee's parameter name of a megabyte cost 11 µs a
/// step.
fn check_argument_taint(
    source: TaintLabel,
    declared: TaintLabel,
    boundary: impl Fn() -> String,
    span: crate::span::Span,
    diagnostics: &mut Vec<Diagnostic>,
) {
    if declared.is_ct() && matches!(source, TaintLabel::Internal | TaintLabel::Secret) {
        let boundary = boundary();
        diagnostics.push(Diagnostic::error(
            codes::T030,
            format!(
                "cannot pass @{source:?} value to @SecretCT {boundary}; source must be @Public or @SecretCT (T030 / CT016)"
            ),
            Some(span),
        ));
    }
    if !source.can_flow_to(declared) {
        let boundary = boundary();
        diagnostics.push(Diagnostic::error(
            codes::T001,
            format!(
                "cannot pass @{source:?} value to {boundary} declared @{declared:?} without declassification (T001)"
            ),
            Some(span),
        ));
    }
}

/// Resolve the declared parameter taints of an actor handler `(actor, handler)`.
///
/// Handlers are lowered to `TypedFunction`s tagged
/// `TypedFunctionKind::ActorHandler`, whose `params` are exactly the message
/// payload parameters (in declaration order), each carrying its source-declared
/// taint (default @Public). A missing match after type checking is an internal
/// pipeline inconsistency; callers fail closed rather than skipping the boundary.
fn find_handler_param_taints<'a>(
    program: &'a TypedProgram,
    actor: &str,
    handler: &str,
) -> Option<&'a [crate::typed_ast::TypedParam]> {
    // T2 review round 5 (F1): the pass's index, where this searched every function at every
    // `send` and `ask`.
    if let Some(at) = pass_facts(program, |facts| {
        facts
            .handlers
            .get(&(actor.to_owned(), handler.to_owned()))
            .copied()
    }) {
        return at
            .and_then(|(m, i)| program.modules.get(m)?.functions.get(i))
            .map(|f| f.params.as_slice());
    }
    // The search, a step per function compared, as `find_function`'s.
    let mut compared = 0usize;
    let found = program
        .modules
        .iter()
        .flat_map(|m| m.functions.iter())
        .find(|f| {
            compared += 1;
            matches!(
                &f.kind,
                crate::typed_ast::TypedFunctionKind::ActorHandler { actor: a, handler: h, .. }
                    if a == actor && h == handler
            )
        });
    charge_steps(compared);
    found.map(|f| f.params.as_slice())
}

/// Resolve the declared parameter taints of an actor's init block. A spawn with arguments has
/// already been checked against that init signature by type checking, so a miss here is an internal
/// pipeline inconsistency and must not silently bypass the taint boundary.
fn find_actor_init_param_taints<'a>(
    program: &'a TypedProgram,
    actor: &str,
) -> Option<&'a [crate::typed_ast::TypedParam]> {
    // T2 review round 5 (F1): the pass's index, where this searched every function at every
    // `spawn`.
    if let Some(at) = pass_facts(program, |facts| facts.inits.get(actor).copied()) {
        return at
            .and_then(|(m, i)| program.modules.get(m)?.functions.get(i))
            .map(|f| f.params.as_slice());
    }
    // The search, a step per function compared, as `find_function`'s.
    let mut compared = 0usize;
    let found = program
        .modules
        .iter()
        .flat_map(|m| m.functions.iter())
        .find(|f| {
            compared += 1;
            matches!(
                &f.kind,
                crate::typed_ast::TypedFunctionKind::ActorInit { actor: a, .. } if a == actor
            )
        });
    charge_steps(compared);
    found.map(|f| f.params.as_slice())
}

fn check_actor_init_payload_taint(
    actor: &str,
    arg_taints: &[TaintLabel],
    program: &TypedProgram,
    span: crate::span::Span,
    diagnostics: &mut Vec<Diagnostic>,
) {
    let Some(params) = find_actor_init_param_taints(program, actor) else {
        // Actors without an explicit init legitimately accept no arguments.
        if arg_taints.is_empty() {
            return;
        }
        internal_taint_error(
            format!(
                "taint checker: spawn target `{actor}` has arguments but no typed actor-init function"
            ),
            span,
            diagnostics,
        );
        return;
    };
    check_typed_arity(
        &format!("spawn target `{actor}` argument list"),
        arg_taints.len(),
        params.len(),
        span,
        diagnostics,
    );
    for (arg_taint, param) in arg_taints.iter().zip(params.iter()) {
        // SecretCT is rejected by T028 at the boundary; avoid a redundant T001 at the same site.
        if arg_taint.is_ct() {
            continue;
        }
        if !arg_taint.can_flow_to(param.taint) {
            diagnostics.push(Diagnostic::error(
                codes::T001,
                format!(
                    "cannot spawn @{arg_taint:?} value into actor `{actor}` init parameter `{}` declared @{:?} without declassification (T001)",
                    name_excerpt(&param.name),
                    param.taint
                ),
                Some(span),
            ));
        }
    }
}

/// F007 sink: reject a message payload arg whose computed taint cannot flow to
/// the receiving handler's declared parameter taint.
///
/// Without this check a `@Secret` value sent to a handler with the default
/// `@Public` param is silently laundered to `@Public` inside the receiver
/// (the handler binds params at their declared taint), defeating every
/// downstream taint sink. This mirrors the assignment/return `can_flow_to`
/// checks at the actor message boundary.
fn check_message_payload_taint(
    actor: &str,
    handler: &str,
    arg_taints: &[TaintLabel],
    program: &TypedProgram,
    span: crate::span::Span,
    diagnostics: &mut Vec<Diagnostic>,
) {
    let Some(params) = find_handler_param_taints(program, actor, handler) else {
        internal_taint_error(
            format!("taint checker: typed actor handler `{actor}::{handler}` was not found"),
            span,
            diagnostics,
        );
        return;
    };
    check_typed_arity(
        &format!("message target `{actor}::{handler}` argument list"),
        arg_taints.len(),
        params.len(),
        span,
        diagnostics,
    );
    for (arg_taint, param) in arg_taints.iter().zip(params.iter()) {
        // @SecretCT payloads are already rejected wholesale by the T028 check
        // above (inter-actor CT is anti-goal §9.9); skip them here so a CT arg
        // yields a single T028 diagnostic rather than a redundant T001 too.
        if arg_taint.is_ct() {
            continue;
        }
        if !arg_taint.can_flow_to(param.taint) {
            diagnostics.push(Diagnostic::error(
                codes::T001,
                format!(
                    "cannot send @{:?} value to actor handler `{}::{}` parameter `{}` declared @{:?} without declassification (T001)",
                    arg_taint,
                    actor,
                    handler,
                    name_excerpt(&param.name),
                    param.taint
                ),
                Some(span),
            ));
        }
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    fn base_env() -> TaintEnv {
        let mut env = TaintEnv::new();
        env.bind("x", TaintLabel::Internal);
        env.set_region("p", RegionSet::from([0]));
        env.region_taint.insert(0, TaintLabel::Internal);
        env.next_region = 1;
        env.floors = HeapFloors {
            raw_load: TaintLabel::Internal,
            typed_read: TaintLabel::Internal,
        };
        env
    }

    fn start_with(change: impl FnOnce(&mut TaintEnv)) -> LoopStart {
        let mut env = base_env();
        change(&mut env);
        LoopStart::of(&env, TaintLabel::Internal, TaintLabel::Internal)
    }

    /// R2 (T2 review, round 2): the warm start's premise is checked by `at_or_below`, and its
    /// refusals are what turn a broken premise into a cold start rather than an unsound one. Every
    /// component a fixpoint's passes read is lowered once against a base start (refused), and all
    /// are raised together (accepted, and not the other way round). It returns `Result` instead of
    /// asserting: this file carries no abort primitive, tests included
    /// (`taint_checker_source_has_no_release_abort_primitives`).
    #[test]
    fn a_warm_head_is_reused_only_from_a_start_at_or_below_the_new_one() -> Result<(), String> {
        let base = start_with(|_| {});
        if !base.at_or_below(&base) {
            return Err("a start lies at or below itself".to_owned());
        }
        let raised = {
            let mut env = base_env();
            env.bind("x", TaintLabel::Secret);
            env.set_region("p", RegionSet::from([0, 7]));
            env.region_taint.insert(0, TaintLabel::Secret);
            env.region_taint.insert(7, TaintLabel::Secret);
            env.floors = HeapFloors {
                raw_load: TaintLabel::Secret,
                typed_read: TaintLabel::Secret,
            };
            LoopStart::of(&env, TaintLabel::Secret, TaintLabel::Secret)
        };
        if !base.at_or_below(&raised) {
            return Err("every component raised: the warm head must be reused".to_owned());
        }
        if raised.at_or_below(&base) {
            return Err("every component lowered: the warm head must not be reused".to_owned());
        }
        let lowered = [
            (
                "a binding",
                start_with(|env| env.bind("x", TaintLabel::Public)),
            ),
            (
                "a name",
                start_with(|env| {
                    env.bindings.remove("x");
                }),
            ),
            (
                "a binding of another kind",
                start_with(|env| {
                    env.bind_record("x", HashMap::from([("f".to_owned(), TaintLabel::Secret)]))
                }),
            ),
            (
                "a region set",
                start_with(|env| env.set_region("p", RegionSet::from([7]))),
            ),
            (
                "a region's taint",
                start_with(|env| {
                    env.region_taint.insert(0, TaintLabel::Public);
                }),
            ),
            (
                "the floors",
                start_with(|env| env.floors = HeapFloors::CLEAN),
            ),
            ("the region ids", start_with(|env| env.next_region = 2)),
            (
                "the pc",
                LoopStart::of(&base_env(), TaintLabel::Public, TaintLabel::Internal),
            ),
            (
                "the continuation",
                LoopStart::of(&base_env(), TaintLabel::Internal, TaintLabel::Public),
            ),
        ];
        for (component, other) in lowered {
            if base.at_or_below(&other) {
                return Err(format!(
                    "{component} below the base start's: the warm head must not be reused"
                ));
            }
        }
        Ok(())
    }

    /// The typed program for `source`, through the front end's own passes: this file's tests
    /// cannot use `sigil_test_utils`, whose pipeline links a second copy of this crate.
    fn typed_program(source: &str) -> Result<TypedProgram, String> {
        let file = crate::source::SourceFile::new("nd1.sigil", source);
        let (ast, parsed) = crate::parser::parse(&file);
        if let Some(error) = parsed
            .iter()
            .find(|d| d.severity() == crate::diagnostics::Severity::Error)
        {
            return Err(format!("parse: {}", error.message()));
        }
        let resolved = crate::name_resolution::resolve(&ast)
            .map_err(|errors| format!("name resolution: {errors:?}"))?;
        crate::type_check::check(&resolved)
            .map(|(program, _)| program)
            .map_err(|errors| format!("type check: {errors:?}"))
    }

    /// Every order of `items`.
    fn every_order<'a>(items: &[(&'a str, &'a str)]) -> Vec<Vec<(&'a str, &'a str)>> {
        if items.len() <= 1 {
            return vec![items.to_vec()];
        }
        let mut orders = Vec::new();
        for (i, first) in items.iter().enumerate() {
            let mut rest = items.to_vec();
            rest.remove(i);
            for mut order in every_order(&rest) {
                order.insert(0, *first);
                orders.push(order);
            }
        }
        orders
    }

    /// The first function, by name, whose summaries differ, or `None`.
    fn first_difference(
        one: &HashMap<String, CallSummary>,
        other: &HashMap<String, CallSummary>,
    ) -> Option<String> {
        let names: BTreeSet<&String> = one.keys().chain(other.keys()).collect();
        names.into_iter().find_map(|name| {
            (one.get(name) != other.get(name))
                .then(|| format!("`{name}`: {:?} vs {:?}", one.get(name), other.get(name)))
        })
    }

    /// T2 ND-1 — the call summaries do not depend on the order `call_summaries_visiting` visits
    /// the functions. Every program of the ND-1 groups (described with
    /// `the_taint_verdict_does_not_depend_on_definition_order` in `tests/taint_join_soundness.rs`),
    /// its functions defined in every order, gets the same summaries visited forward and in
    /// reverse. THE PLANT (`stratified: false`, the closure before the strata): the same comparison
    /// finds the two visits differ on every order of the helper group, so it does detect an
    /// order-dependent fact. On every program the planted summaries lie at or above the
    /// stratified ones, so the strata only remove facts, and carry the same two return facts, so
    /// the strata leave those as they were. It returns `Result` instead of asserting: this file
    /// carries no abort primitive, tests included.
    #[test]
    fn call_summaries_are_the_same_visited_forward_and_in_reverse() -> Result<(), String> {
        const TOP: &str = "fn top(s: i64 @Secret) -> i64 { let buf = alloc(8); \
                           let other = alloc(8); let r: i64 @Secret = a(buf, s); return other; }";
        const TOP_N: &str = "fn top(s: i64 @Secret, k: i64) -> i64 { let buf = alloc(8); \
                             let other = alloc(8); let r: i64 @Secret = a(buf, s, k); \
                             return other; }";
        const RETURNS_P: &str = "fn g(p: i64) -> i64 { return p; }";
        const STORES_THROUGH_G: &str =
            "fn a(p: i64, s: i64 @Secret) -> i64 @Secret { store8(g(p), s); return 0; }";
        let groups = [
            (
                "helper",
                vec![("g", RETURNS_P), ("a", STORES_THROUGH_G), ("top", TOP)],
            ),
            (
                "chain",
                vec![
                    ("h", "fn h(p: i64) -> i64 { return p; }"),
                    ("g", "fn g(p: i64) -> i64 { return h(p); }"),
                    ("a", STORES_THROUGH_G),
                    ("top", TOP),
                ],
            ),
            (
                "edge",
                vec![
                    ("g", RETURNS_P),
                    (
                        "w",
                        "fn w(q: i64, s: i64 @Secret) -> i64 @Secret { store8(q, s); return 0; }",
                    ),
                    (
                        "a",
                        "fn a(p: i64, s: i64 @Secret) -> i64 @Secret { \
                         let r: i64 @Secret = w(g(p), s); return 0; }",
                    ),
                    ("top", TOP),
                ],
            ),
            (
                "mutual",
                vec![
                    (
                        "a",
                        "fn a(p: i64, s: i64 @Secret, n: i64) -> i64 { if n == 0 { return p; } \
                         store8(g(p, s, n), s); return 0; }",
                    ),
                    (
                        "g",
                        "fn g(p: i64, s: i64 @Secret, n: i64) -> i64 { return a(p, s, n - 1); }",
                    ),
                    ("top", TOP_N),
                ],
            ),
            (
                "selfrec",
                vec![
                    (
                        "a",
                        "fn a(p: i64, s: i64 @Secret, n: i64) -> i64 @Secret { \
                         if n == 0 { return p; } store8(a(p, s, n - 1), s); return p; }",
                    ),
                    ("top", TOP_N),
                ],
            ),
            (
                "selfrec control",
                vec![
                    (
                        "a",
                        "fn a(p: i64, s: i64 @Secret, n: i64) -> i64 @Secret { \
                         if n == 0 { return p; } store8(p + n - n, s); return p; }",
                    ),
                    ("top", TOP_N),
                ],
            ),
        ];
        for (group, functions) in &groups {
            for order in every_order(functions) {
                let names: Vec<&str> = order.iter().map(|(name, _)| *name).collect();
                let texts: Vec<&str> = order.iter().map(|(_, text)| *text).collect();
                let source = format!("module tool;\n{}\n", texts.join("\n"));
                let program = typed_program(&source).map_err(|e| format!("{group}: {e}"))?;
                let visit = |reverse, stratified| {
                    call_summaries_visiting(
                        &program,
                        function_scans(&program),
                        SummaryVisit {
                            reverse,
                            stratified,
                            canonical: true,
                        },
                    )
                };
                let forward = visit(false, true);
                let reverse = visit(true, true);
                if let Some(difference) = first_difference(&forward, &reverse) {
                    return Err(format!(
                        "{group}, defined as {names:?}: forward and reverse differ at {difference}"
                    ));
                }
                let planted = [visit(false, false), visit(true, false)];
                for (direction, summaries) in ["forward", "reverse"].iter().zip(&planted) {
                    for (name, stratified) in &forward {
                        let raised = summaries.get(name).copied().ok_or_else(|| {
                            format!("{group} {names:?}: the planted closure lost `{name}`")
                        })?;
                        if raised.lub(*stratified) != raised {
                            return Err(format!(
                                "{group}, defined as {names:?}, planted {direction}: `{name}` \
                                 is below the strata's {stratified:?} at {raised:?}"
                            ));
                        }
                        if (raised.returns_pointer, raised.returns_unknown)
                            != (stratified.returns_pointer, stratified.returns_unknown)
                        {
                            return Err(format!(
                                "{group}, defined as {names:?}, planted {direction}: `{name}`'s \
                                 return facts differ from the strata's: {raised:?} vs \
                                 {stratified:?}"
                            ));
                        }
                    }
                }
                if *group == "helper" && first_difference(&planted[0], &planted[1]).is_none() {
                    return Err(format!(
                        "helper, defined as {names:?}: the planted closure gives the same \
                         summaries both ways, so the comparison cannot see an order-dependent fact"
                    ));
                }
            }
        }
        Ok(())
    }

    /// Run `run` with the pass's step counters armed from zero, and return what it charged in
    /// units of the work outside a walk (`OUTSIDE_WORK_PER_STEP` of them to a step); the counters
    /// it found are put back after.
    fn charged_units(run: impl FnOnce()) -> u64 {
        let outer_steps = PASS_STEPS.with(|steps| steps.replace(Some(0)));
        let outer_units = OUTSIDE_UNITS.with(|units| units.replace(0));
        run();
        let steps = PASS_STEPS
            .with(|steps| steps.replace(outer_steps))
            .unwrap_or(0);
        let units = OUTSIDE_UNITS.with(|units| units.replace(outer_units));
        steps
            .saturating_mul(OUTSIDE_WORK_PER_STEP)
            .saturating_add(units)
    }

    /// The T3 review (B4) — the call summaries' WORK does not depend on the order the functions are
    /// defined in, so neither does the compilation budget's verdict, which reads the pass's total.
    /// Each program below, its functions defined in every order, charges the same units to the
    /// closure as `call_summaries` runs it: a chain carrying a write fact and a return fact up four
    /// functions to a caller storing through its result, the ND-1 review's mutual recursion, and a
    /// ring of four with a store in it. THE PLANT (`canonical: false`, the closure visiting in
    /// program order as before the review): the same comparison finds the chain's work differing
    /// between its orders, so it does detect order-dependent work. It returns `Result` instead of
    /// asserting: this file carries no abort primitive, tests included.
    #[test]
    fn call_summary_work_is_the_same_in_every_definition_order() -> Result<(), String> {
        let groups = [
            (
                "chain",
                vec![
                    ("f0", "fn f0(p: i64) -> i64 { store8(p, 1); return p; }"),
                    ("f1", "fn f1(p: i64) -> i64 { return f0(p); }"),
                    ("f2", "fn f2(p: i64) -> i64 { return f1(p); }"),
                    ("f3", "fn f3(p: i64) -> i64 { return f2(p); }"),
                    (
                        "a",
                        "fn a(p: i64, s: i64 @Secret) -> i64 @Secret { \
                         let q: i64 = f3(p); store8(q, s); return 0; }",
                    ),
                ],
            ),
            (
                "mutual",
                vec![
                    (
                        "a",
                        "fn a(p: i64, s: i64 @Secret, n: i64) -> i64 { if n == 0 { return p; } \
                         store8(g(p, s, n), s); return 0; }",
                    ),
                    (
                        "g",
                        "fn g(p: i64, s: i64 @Secret, n: i64) -> i64 { return a(p, s, n - 1); }",
                    ),
                    (
                        "top",
                        "fn top(s: i64 @Secret, k: i64) -> i64 { let buf = alloc(8); \
                         let other = alloc(8); let r: i64 @Secret = a(buf, s, k); return other; }",
                    ),
                ],
            ),
            (
                "ring",
                vec![
                    ("r0", "fn r0(p: i64, n: i64) -> i64 { return r1(p, n); }"),
                    ("r1", "fn r1(p: i64, n: i64) -> i64 { return r2(p, n); }"),
                    (
                        "r2",
                        "fn r2(p: i64, n: i64) -> i64 { store8(p, 1); return r3(p, n); }",
                    ),
                    (
                        "r3",
                        "fn r3(p: i64, n: i64) -> i64 { if n == 0 { return p; } \
                         return r0(p, n - 1); }",
                    ),
                ],
            ),
        ];
        let mut planted_differs = false;
        for (group, functions) in &groups {
            let mut canonical: Option<(Vec<&str>, u64)> = None;
            let mut planted = BTreeSet::new();
            for order in every_order(functions) {
                let names: Vec<&str> = order.iter().map(|(name, _)| *name).collect();
                let texts: Vec<&str> = order.iter().map(|(_, text)| *text).collect();
                let source = format!("module tool;\n{}\n", texts.join("\n"));
                let program = typed_program(&source).map_err(|e| format!("{group}: {e}"))?;
                let work = |visit| {
                    let scans = function_scans(&program);
                    charged_units(|| {
                        call_summaries_visiting(&program, scans, visit);
                    })
                };
                let units = work(SummaryVisit::CANONICAL);
                match &canonical {
                    None => canonical = Some((names.clone(), units)),
                    Some((first, expected)) if *expected != units => {
                        return Err(format!(
                            "{group}: defined as {first:?} the closure charged {expected} units, \
                             defined as {names:?} {units}"
                        ));
                    }
                    Some(_) => {}
                }
                planted.insert(work(SummaryVisit {
                    reverse: false,
                    stratified: true,
                    canonical: false,
                }));
            }
            if *group == "chain" {
                planted_differs = planted.len() > 1;
            }
        }
        if !planted_differs {
            return Err(
                "chain: the planted closure, visiting in program order, charged the same \
                        in every order, so the comparison cannot see order-dependent work"
                    .to_owned(),
            );
        }
        Ok(())
    }

    /// The T3 review (B4, S2) — the call-summary closure's bookkeeping is charged, exactly: its
    /// canonical order a unit per name for each of the about log2(functions) comparisons a sort
    /// makes of it (`sort_by_name`), its callers lists a unit per function and per name a visit can
    /// read, each looked up (`summary_callers`, `summary_reads`), and a worklist a unit per caller
    /// it looks at after a visit changes something (`run_worklist`). Each pin goes red if its
    /// charge is dropped. Returns `Result` (this file carries no abort primitive).
    #[test]
    fn the_call_summary_bookkeeping_is_charged() -> Result<(), String> {
        let program = typed_program(
            "module tool;\nfn a(p: i64) -> i64 { return b(p) + c(p); }\n\
             fn b(p: i64) -> i64 { return c(p); }\nfn c(p: i64) -> i64 { store8(p, 1); return p; }\n",
        )?;
        let scans = function_scans(&program);
        let mut order: Vec<(&String, &HeapScan, usize, usize)> = scans
            .iter()
            .map(|(f, scan)| (&f.name, scan, 0, 0))
            .collect();
        // Three short names, two comparisons each.
        let sorted = charged_units(|| sort_by_name(&mut order));
        if sorted != 6 {
            return Err(format!(
                "the sort of three names charged {sorted} units, not 6"
            ));
        }
        let reads = order
            .iter()
            .map(|(name, scan, ..)| {
                summary_reads(scan)
                    .chain(std::iter::once(*name))
                    .map(|read| 1 + name_steps(read) as u64)
                    .sum::<u64>()
            })
            .sum::<u64>();
        let listed = charged_units(|| {
            summary_callers(&order);
        });
        if reads < 3 || listed != reads {
            return Err(format!(
                "the callers lists charged {listed} units for {reads} names looked up"
            ));
        }
        // A chain of three: 0's callers are [1], 1's [2]; each visit changes its function the
        // first time only, so 0 and 1 each look at one caller and 2 at none.
        let callers = vec![vec![1], vec![2], Vec::new()];
        let mut seen = [false; 3];
        let looked = charged_units(|| {
            run_worklist(&callers, 10, |at| {
                seen.get_mut(at)
                    .is_some_and(|first| !std::mem::replace(first, true))
            });
        });
        if looked != 2 {
            return Err(format!(
                "the worklist charged {looked} units for 2 callers looked at"
            ));
        }
        Ok(())
    }

    /// The T3 review, round 2 (B-1, NC-1) — a lifted closure's key names where its literal stands:
    /// the function the source defines that holds it, and its ordinal in a preorder walk of that
    /// function's closures (`keyed_scans`, `closure_keys`), the function named by its rank among
    /// the sorted names of the functions the source defines (the review's third round, B2). Two
    /// functions, `f` building a closure with a closure inside it and then a third, and `g` building
    /// one, defined in both orders: the type checker numbers the closures differently in each, and
    /// each literal, told apart by its parameter's name, keeps one key in both. The bookkeeping is
    /// charged, exactly, each name looked up a unit and its bytes at a fixed width (a closure's name
    /// four steps, its key two, the short names of `f` and `g` none), and each key copied its bytes:
    /// 20 to index the four closures, 8 to sort, deduplicate and map the two names (two comparisons
    /// each, and two units more), 2 to look up the two ranks, 28 to visit the literals, 28 to find
    /// and copy each closure's key, and 28 each to key and copy the literals the scans list and
    /// their edges, 142 units; and the pass's index of the functions charges a closure's name at
    /// that width too (`PassFacts::of`: a unit for each of the two functions and five for each
    /// closure, 22 units). Each pin goes red if its charge is dropped or its width changed. Returns
    /// `Result` (this file carries no abort primitive).
    #[test]
    fn the_closure_keys_name_where_each_literal_stands() -> Result<(), String> {
        let f = "fn f(c: bool) -> i64 { let a = fn(ya: i64) -> i64 { \
                 let b = fn(zb: i64) -> i64 { return zb; }; return ya; }; \
                 let d = fn(yd: i64) -> i64 { return yd; }; return 0; }";
        let g = "fn g(c: bool) -> i64 { let e = fn(ye: i64) -> i64 { return ye; }; return 0; }";
        let expected: BTreeMap<&str, &str> = BTreeMap::from([
            ("ya", "#00000000#00000000"),
            ("zb", "#00000000#00000001"),
            ("yd", "#00000000#00000002"),
            ("ye", "#00000001#00000000"),
        ]);
        for defs in [[f, g], [g, f]] {
            let program = typed_program(&format!("module tool;\n{}\n", defs.join("\n")))?;
            let scans = function_scans(&program);
            let keys = closure_keys(&scans);
            let mut found = BTreeMap::new();
            for function in program.modules.iter().flat_map(|m| m.functions.iter()) {
                if !is_lifted_closure(function) {
                    continue;
                }
                let param = function
                    .params
                    .iter()
                    .map(|p| p.name.as_str())
                    .find(|name| *name != "__env")
                    .unwrap_or_default();
                let key = keys.get(&function.name).map(|(key, _)| key.as_str());
                found.insert(param, key.unwrap_or_default());
            }
            if found != expected {
                return Err(format!(
                    "defined as {:?}: keys {found:?}, not {expected:?}",
                    defs.map(|d| d.get(3..4).unwrap_or_default())
                ));
            }
            let indexed = charged_units(|| {
                let _facts = PassFacts::of(&program, &scans);
            });
            if indexed != 22 {
                return Err(format!(
                    "indexing two functions and four closures charged {indexed} units, not 22"
                ));
            }
            let charged = charged_units(|| {
                keyed_scans(scans);
            });
            if charged != 142 {
                return Err(format!(
                    "keying four closures charged {charged} units, not 142"
                ));
            }
        }
        Ok(())
    }

    /// The T3 review, round 2 (B-1, NC-1) — the rules the type checker's programs do not reach, on
    /// programs built from one it writes. A literal two functions hold (`f`, and a copy of it named
    /// `g`) takes the least of its keys, `f`'s, whichever is defined first; a closure no literal
    /// builds (its builder's body emptied) has no key and no scan in the summaries; and with the
    /// hub's `coll_a` closure filed before the function named like it, the pass's index still gives
    /// a named call the function and a construct the closure. Returns `Result` (this file carries
    /// no abort primitive).
    #[test]
    fn a_shared_literal_takes_its_least_key_and_an_unbuilt_closure_none() -> Result<(), String> {
        let program = typed_program(
            "module tool;\nfn f(c: bool) -> i64 { let a = fn(y: i64) -> i64 { return y; }; \
             return 0; }\n",
        )?;
        let f = program
            .modules
            .iter()
            .flat_map(|m| m.functions.iter())
            .find(|function| function.name == "tool::f")
            .ok_or("no `f`")?;
        for g_first in [false, true] {
            let mut shared = program.clone();
            let mut g = f.clone();
            g.name = "tool::g".to_owned();
            let functions = &mut shared.modules.first_mut().ok_or("no module")?.functions;
            functions.insert(usize::from(!g_first), g);
            let scans = function_scans(&shared);
            let keys = closure_keys(&scans);
            let key = keys.get("tool::__closure_0").map(|(key, _)| key.as_str());
            if key != Some("#00000000#00000000") {
                return Err(format!(
                    "the literal `f` and `g` hold, `g` first: {g_first}, took {key:?}"
                ));
            }
        }
        let mut unbuilt = program.clone();
        for function in unbuilt
            .modules
            .iter_mut()
            .flat_map(|m| m.functions.iter_mut())
        {
            if function.name == "tool::f" {
                function.body.statements.clear();
            }
        }
        let keyed = keyed_scans(function_scans(&unbuilt));
        if let Some((key, _)) = keyed.iter().find(|(key, _)| key.contains("__closure_")) {
            return Err(format!("a closure no literal builds was keyed `{key}`"));
        }
        let mut moved = typed_program(
            "module tool;\nfn __closure_0(p: i64, s: i64 @Secret) -> i64 @Secret { \
             store8(p, s); return 0; }\nfn top(s: i64 @Secret) -> i64 { let buf = alloc(8); \
             let k = fn(y: i64) -> i64 { return y; }; \
             let r: i64 @Secret = __closure_0(buf, s); return buf; }\n",
        )?;
        let functions = &mut moved.modules.first_mut().ok_or("no module")?.functions;
        let at = functions
            .iter()
            .position(is_lifted_closure)
            .ok_or("no closure")?;
        let closure = functions.remove(at);
        functions.insert(0, closure);
        let _pass = CallSummaryScope::arm(&moved);
        let named = find_function(&moved, "tool::__closure_0").map(is_lifted_closure);
        let built = find_closure(&moved, "tool::__closure_0").map(is_lifted_closure);
        if named != Some(false) || built != Some(true) {
            return Err(format!(
                "with the closure filed first, a call found a closure: {named:?}; a construct, a \
                 closure: {built:?}"
            ));
        }
        Ok(())
    }

    /// The T3 review, round 3 (B2) — the call summaries charge the bytes of a function's name at
    /// every copy and lookup they make of it. A function alone, its name 800 bytes, costs the
    /// summaries nine times the name's hundred steps more than one whose name is seven: once each to
    /// key it, to count its key, to look the count up, to keep it, to sort it, to place it among the
    /// callers, to file its summary, and at its visit in each stratum. Returns `Result` (this file
    /// carries no abort primitive).
    #[test]
    fn the_summaries_charge_every_copy_of_a_name() -> Result<(), String> {
        let cost = |name: &str| -> Result<u64, String> {
            let program = typed_program(&format!(
                "module tool;\nfn {name}(x: i64) -> i64 {{ return x; }}\n"
            ))?;
            let scans = function_scans(&program);
            Ok(charged_units(|| {
                call_summaries_visiting(&program, scans, SummaryVisit::CANONICAL);
            }))
        };
        let long = "f".repeat(800 - "tool::".len());
        let extra = cost(&long)?.saturating_sub(cost("f")?);
        let name = (800 / NAME_BYTES_PER_STEP) as u64;
        if extra != 9 * name {
            return Err(format!(
                "an 800-byte name cost the summaries {extra} units more than a 7-byte one, not \
                 nine copies of {name}"
            ));
        }
        Ok(())
    }

    /// Run `run` with the pass's total armed at `start` steps (`PASS_STEPS`), and return its result
    /// and the steps the total stood at after it; the counters it found are put back.
    fn steps_after<T>(start: u64, run: impl FnOnce() -> T) -> (T, u64) {
        let outer_steps = PASS_STEPS.with(|steps| steps.replace(Some(start)));
        let outer_units = OUTSIDE_UNITS.with(|units| units.replace(0));
        let result = run();
        let steps = PASS_STEPS
            .with(|steps| steps.replace(outer_steps))
            .unwrap_or(0);
        OUTSIDE_UNITS.with(|units| units.set(outer_units));
        (result, steps)
    }

    /// The T3 review, round 3 (B2) — the bookkeeping after the keys stops at the cap like every
    /// walk. Forty functions in a chain, each building a closure: started anywhere from at the cap
    /// to past its whole cost, none of `keyed_scans` (with `closure_keys`), `sort_by_name` and
    /// `summary_callers` runs more than eight steps past the cap (its last charge and the unit
    /// carried), where each costs from about a hundred to over four hundred steps in all; one
    /// function building sixty closures stops inside its literals the same way; and entered with
    /// the pass spent, none charges at all and each gives up: no scan, the order as it was, no
    /// lists. Returns `Result` (this file carries no abort primitive).
    #[test]
    fn the_bookkeeping_after_the_keys_stops_at_the_cap() -> Result<(), String> {
        let defs: String = (0..40)
            .map(|i| {
                let next = if i == 39 {
                    "0".to_owned()
                } else {
                    format!("f{:02}(c)", i + 1)
                };
                format!(
                    "fn f{i:02}(c: bool) -> i64 {{ let k = fn(y: i64) -> i64 {{ return y; }}; \
                     return {next}; }}\n"
                )
            })
            .collect();
        let program = typed_program(&format!("module tool;\n{defs}"))?;
        let limit = TAINT_COMPILATION_WORK_LIMIT;
        let keyed = keyed_scans(function_scans(&program));
        let descending = || {
            let mut order: Vec<(&String, &HeapScan, usize, usize)> =
                keyed.iter().map(|(key, scan)| (key, scan, 0, 0)).collect();
            order.sort_by(|one, other| other.0.cmp(one.0));
            order
        };
        let scans = function_scans(&program);
        let costs = [
            steps_after(0, || keyed_scans(scans)).1,
            steps_after(0, || sort_by_name(&mut descending())).1,
            steps_after(0, || summary_callers(&descending())).1,
        ];
        if costs.iter().any(|&cost| cost < 100) {
            return Err(format!("too little work to see a stop: {costs:?}"));
        }
        let past = |after: u64| after.saturating_sub(limit);
        for back in (0..=costs.iter().copied().max().unwrap_or(0) + 4).step_by(3) {
            let start = limit - back;
            let scans = function_scans(&program);
            let ran = [
                past(steps_after(start, || keyed_scans(scans)).1),
                past(steps_after(start, || sort_by_name(&mut descending())).1),
                past(steps_after(start, || summary_callers(&descending())).1),
            ];
            if ran.iter().any(|&over| over > 8) {
                return Err(format!(
                    "started {back} steps short of the cap, keyed_scans, sort_by_name and \
                     summary_callers ran {ran:?} steps past it"
                ));
            }
        }
        let builds: String = (0..60)
            .map(|i| format!("let k{i} = fn(y: i64) -> i64 {{ return y; }}; "))
            .collect();
        let wide = typed_program(&format!(
            "module tool;\nfn f(c: bool) -> i64 {{ {builds}return 0; }}\n"
        ))?;
        let scans = function_scans(&wide);
        let cost = steps_after(0, || keyed_scans(scans)).1;
        if cost < 100 {
            return Err(format!("sixty closures cost keyed_scans only {cost} steps"));
        }
        for back in (0..=cost + 4).step_by(2) {
            let scans = function_scans(&wide);
            let over = past(steps_after(limit - back, || keyed_scans(scans)).1);
            if over > 8 {
                return Err(format!(
                    "started {back} steps short of the cap, keyed_scans over sixty closures ran \
                     {over} steps past it"
                ));
            }
        }
        let scans = function_scans(&program);
        let (kept, after) = steps_after(limit + 1, || keyed_scans(scans));
        if after != limit + 1 || !kept.is_empty() {
            return Err(format!(
                "entered spent, keyed_scans kept {} scans",
                kept.len()
            ));
        }
        let mut order = descending();
        let before: Vec<String> = order.iter().map(|(key, ..)| (*key).clone()).collect();
        let (_, after) = steps_after(limit + 1, || sort_by_name(&mut order));
        let left: Vec<String> = order.iter().map(|(key, ..)| (*key).clone()).collect();
        if after != limit + 1 || left != before {
            return Err("entered spent, sort_by_name charged or sorted".to_owned());
        }
        let (lists, after) = steps_after(limit + 1, || summary_callers(&descending()));
        if after != limit + 1 || !lists.is_empty() {
            return Err("entered spent, summary_callers charged or listed".to_owned());
        }
        Ok(())
    }
}
