# `@SecretCT` Constant-Time Information Flow

**Status:** Implemented for the algorithmic source and Wasm surface described
below.

`@SecretCT` is the top of SIGIL's information-flow lattice:

```text
@Public < @Internal < @Secret < @SecretCT
```

Ordinary taint tracking prevents confidential values from reaching lower
sinks. `@SecretCT` adds an opt-in operational rule: accepted source must not
let CT-labeled data select supported control flow, memory addresses,
variable-time arithmetic, or observable boundaries.

The authoritative security boundary is
[`../SECURITY_MODEL.md`](../SECURITY_MODEL.md). This document defines the
constant-time subset in detail.

## 1. Guarantee

For supported SIGIL constructs, the compiler rejects an operation when an
`@SecretCT` value controls:

- branch or dispatch selection;
- loop trip count;
- a memory index or address;
- division;
- foreign, actor, or allocation boundaries whose behavior is opaque or
  externally observable.

The guarantee is algorithmic. It concerns source-level operation classes and
the direct Wasm emitted for SIGIL's CT intrinsics. It is not a claim about
microarchitectural or environmental constant time.

`@SecretCT` is a separate label instead of making all `@Secret` values CT.
That keeps the existing confidentiality policy compatible while allowing
cryptographic and timing-sensitive code to request the stricter discipline.

## 2. Sources and flow

The ordinary lattice permits upward flow, but an additional source check
controls construction of `@SecretCT` values:

- `@Public -> @SecretCT` is allowed for public constants, masks, and inputs
  that carry no secret provenance.
- `@SecretCT -> @SecretCT` is allowed.
- `@Internal -> @SecretCT` and `@Secret -> @SecretCT` are rejected with
  `T030` (`CT016`).

The source rule applies at annotated bindings, returns, and direct-call
arguments. It prevents data produced outside the CT discipline from being
relabelled as if its prior computation had been constant time.

The program-counter taint stack still handles ordinary implicit flow. CT
control violations are rejected before descending into the selected body, so
the stack never uses `SecretCT` as a substitute for rejecting the timing
channel.

Function parameters, actor handler parameters, and closure captures preserve
their declared or source taint. A closure body is checked in an environment
seeded from the taints of its actual captures.

Generic instantiations do not: a monomorphized instance declares every
parameter `@Public` (the declared label is dropped when the instance's
parameters are rebuilt, `type_check/expressions/calls.rs`), so a labelled
argument is rejected at the call boundary with `T001` before the instance body
is checked. The direction is closed — no generic function can accept
`@SecretCT` data at all — and the result of a generic call still carries the
argument's label, so a forbidden operation in the caller fires its CT code.
Measured 2026-09-20 and pinned by
`ct013_generic_concrete_secret_ct_param_label_is_dropped_at_monomorphization`.

## 3. Rejection inventory

Spec IDs are stable attack-surface names. User-facing diagnostics use the
T-code in the third column.

| ID | Rejected operation | Diagnostic |
|---|---|---|
| CT001 | `if` condition is `@SecretCT` | `T020` |
| CT002 | `while` condition, including a loop-carried update, is `@SecretCT` | `T021` |
| CT003 | `for` iterable or range bound is `@SecretCT` | `T022` |
| CT004 | `match` scrutinee or guard is `@SecretCT` | `T023` |
| CT005 | Array index, or a slice bound (`&a[lo..hi]`), is `@SecretCT` | `T024`. The slice bound since 2026-10-29: the element at `lo` is the slice's base, so the bound is an address (`ct005_slice_with_secret_ct_start_rejected`, `ct005_slice_with_secret_ct_end_rejected`; public bounds accepted). Oracle-only: the shadow has no slice-bound rule |
| CT006 | `load8`/`store8` pointer, or `vec_load`/`vec_store` base or index, has `@SecretCT` BITS | `T025`. The label of the pointer's bits (`address_label`), not of the contents its buffer holds: a `@Public` pointer stays a public address after a `@SecretCT` store through it (§3.1). Until 2026-10-29 the buffer's region taint folded into the address and the second store into a `@SecretCT` buffer was `T025` |
| CT007 | Either division operand is `@SecretCT` | `T026` for `/`. `%` with a `@SecretCT` operand is refused by the formal gate's DivRem policy and surfaces as `I013`, not `T026` (measured 2026-09-20) |
| CT008 | Variable shift by a `@SecretCT` AMOUNT | `T034`. Only the right operand of `<<` / `>>` (the shift count) is checked, on its label — so `let`-copied and arithmetic-derived amounts and the compound `<<=` / `>>=` forms are rejected too. A machine-width (`i32`/`u32`/`i64`/`u64`) `@SecretCT` VALUE shifted by a `@Public` amount is accepted: that latency depends on the public count alone, and it is how constant-time code masks and rotates a secret. `u256` is outside the exemption: a `u256` `@SecretCT` value shifted by a `@Public` amount passes this rule but is then refused by the formal gate (`I013`) on the `u256_shl`/`u256_shr` lowering (measured 2026-09-30: `{I013}` on `ae026aec` and on this branch); a `u256` `@SecretCT` amount is `{T034}` like any other width. Unenforced until 2026-09-30 (measured 2026-09-20 on main `ae026aec`; closed entry in `tests/attack/KNOWN_GAPS.md` §CT008). Oracle-only: the selfhost shadow has no shift rule |
| CT009 | Short-circuit Boolean control by `@SecretCT` | `T020` (CT001's rule): a `@SecretCT` left operand of `&&` / `\|\|` is a secret-dependent branch. A `@SecretCT` right operand only labels the result |
| CT010 | Any extern-call argument is `@SecretCT` | `T027` |
| CT011 | A `DeclassifyCT` capability is consumed more than once | `O001` |
| CT012 | A closure capture carries `@SecretCT` into a forbidden operation | The applicable `T020`-`T031` code |
| CT013 | Generic monomorphization carries `@SecretCT` into a forbidden operation | `T001` at the call boundary (see §2: the instance's parameters are `@Public`, so the label never reaches the body); the caller's own forbidden operation on the call's result fires its `T020`-`T031` code |
| CT014 | `send`, `ask`, or `spawn` carries an `@SecretCT` payload or timeout | `T028` |
| CT015 | `alloc` or `region` size is `@SecretCT` | `T029` |
| CT016 | `@Internal` or `@Secret` is assigned, returned, or passed as `@SecretCT` | `T030` |
| CT017 | Plain `declassify` receives `@SecretCT` | `T031` |
| CT018 | Either `str` `==` / `!=` operand is `@SecretCT` | `T033` |

`declassify_ct` also requires an actual `@SecretCT` input. Other labels are
rejected with `T032`.

CT018 is a rejection, not a constant-time lowering, and the reason is worth
stating: `str` equality compares content with an early-exit byte loop, so it
leaks the common-prefix length through **two** channels — the trip count, and
the fuel consumed, which the runtime reports back to the caller. A branch-free
fold would still leak `min(len_a, len_b)` through both. There is also nothing to
build one from: `ct_eq` / `ct_select` / `ct_lt` are integer-only, and taint
results are not carried into AIR lowering, so a CT-vs-fast lowering could not be
selected on a label even if one existed. Integer `==` on `@SecretCT` remains
legal — a single instruction with no data-dependent control flow.

As with every rule here, CT018 catches operands the lattice still labels
`@SecretCT`. A value whose secrecy the lattice has already lost is not caught;
that is a property of the label propagation, not of this rule.

### 3.1 Buffers

`@SecretCT` labels a buffer in two forms, with different reach.

**A raw pointer (`i64` with `load8`/`store8`, `vec_load`/`vec_store`) labels its
buffer within one function.** The taint checker keeps two labels for a pointer
local: its BITS (the binding) and its CONTENTS (the M6 region taint, raised by
every store through it). `lookup` is the join of both and every consumer reads
it — a sink, a call argument, an operator — because each may dereference what
it is handed. Two questions are about the bits alone and read them
(`address_label`, since 2026-10-29): WHICH cell a raw access touches (CT006),
and what a `let` or an assignment declares the pointer's own label to be. So a
`@Public` pointer stays a public address after a `@SecretCT` store through it;
a copy of it (`let q: i64 @Public = out + 1`) is a public pointer whose regions
still carry the contents; a fresh `alloc` after the store is a public pointer
(the memory-free intrinsics — `alloc`, `ct_eq`, `ct_select`, `ct_lt`, a width
conversion, a trap — are not typed reads and take no floor); and the byte
comes back `@SecretCT` through the region fold and the raw-load floor. A
pointer whose bits are `@SecretCT` is `T025`: a secret-derived address
(`out + (s & 1)`), a `@SecretCT`-declared pointer, a pointer chosen by a
`@SecretCT` `ct_select` (constant-time code swaps CONTENTS by mask, never
pointers), a `@SecretCT` pointer parameter dereferenced. The call boundary
reads the conflated label: a buffer holding a `@SecretCT` byte cannot be passed
to a `@Public` pointer parameter (`T001`), and a `@SecretCT` parameter's bits
are `@SecretCT` (the formal kernel labels a parameter the same way), so a raw
`@SecretCT` buffer does not cross a function. Before 2026-10-29 the contents
folded into the address: the second store into such a buffer was `T025`, the
copy `T001`, and every `alloc` after a secret store a `@SecretCT` pointer.

**A typed array (`[i64; N] @SecretCT`) labels its buffer across functions.**
The label is the payload's, as a record's is, on both sides: the taint checker
treats the array value as its contents (CT005 on the index alone), and the
formal projection keeps the dynamic-access T025 class on an empty selection
window for an aggregate base (`AirDynamicBase::Aggregate`), with the T024
class on the index — a `vec_load`/`vec_store` base is a raw pointer and stays
selected. Arrays cross call boundaries; loops carry `@SecretCT` locals (their
phis carry the CT-source class, as every producer of a `@SecretCT`-contracted
value does, and a plain `@Secret` source merging in is the kernel's CT016);
a `@SecretCT` slice bound is CT005. Before 2026-10-29 the kernel refused
`a[1]` on a `@SecretCT` array (its base was selected for the address class)
and every `@SecretCT` local reassigned in a loop as a malformed record. The
index bounds check reads a `[T; N]`'s length as the constant `N` (round 11,
2026-10-29; `lower_slice_expr` always emitted it for a whole-array borrow, and
the array header still holds it for the for-in loop and `.len()`), so a
variable index into a `@SecretCT` array is a public branch: a constant-time
loop over limbs indexes the array (`while i < 4 { acc = acc + a[i]; i += 1; }`)
and no longer has to be unrolled; a constant index proven in bounds elides the
check as before; a `@SecretCT` INDEX is CT005 and a for-in OVER a `@SecretCT`
array is CT003 (`T022`), both at the taint pass. The self-hosted emitter
mirrors the constant (`CLAIMS.md` claim 54, with a seed succession). STILL
OPEN: any index into a `@SecretCT` slice is refused by the kernel (`I013`): a
slice's length is dynamic, loaded from its fat-pointer header at the payload
label, and the check traps on it; a per-field label on the slice header, or a
public length witness, is a kernel-model question. `Vec<T> @SecretCT` is
refused by the kernel as a raw base is: its element buffer is reached through
an integer pointer. Pinned by the M6 ADDRESS LABEL section of
[`taint_heap_floor.rs`](../../crates/sigil-compiler/tests/taint_heap_floor.rs),
the CT005 slice tests in
[`taint_constant_time.rs`](../../crates/sigil-compiler/tests/taint_constant_time.rs),
and the round's section of
[`formal_security.rs`](../../crates/sigil-compiler/tests/formal_security.rs);
disclosed in `CLAIMS.md` claim 55 and `tests/attack/KNOWN_GAPS.md`.

The committed [`../../ATTACK-MATRIX.md`](../../ATTACK-MATRIX.md) maps this
inventory to executable defenses. The generated diagnostic pages under
`docs/errors/` own user-facing remediation text.

## 4. Declassification

Declassification is explicit, capability-gated, and two-stage:

```sigil
let intermediate: i64 @Secret = declassify_ct(value, ct_cap);
let public: i64 @Public = declassify(intermediate, public_cap);
```

`declassify_ct` consumes a linear `Cap<DeclassifyCT>` and lowers
`@SecretCT -> @Secret`. Plain `declassify` consumes a separate linear
`Cap<Declassify>` and lowers `@Secret -> @Public`.

Plain `declassify` cannot skip the first stage: an `@SecretCT` argument emits
`T031`. Reusing either capability emits `O001` through the ownership pass.

In a forge tool the two capabilities are parameters of `tool_main` after its
two inputs (the Entry Point section of `lang-ref.md`), and the host grants them
with `sigil forge --grant-cap DeclassifyCT --grant-cap Declassify`, one flag per
capability type, gated in both directions (`R822`). `sigil check --json` lists
the types an entry takes under `entry_caps`, so the declassifications a tool can
make are read off its signature and agreed to by whoever runs it. Until
2026-10-29 the entry was selected by name alone and the runtime filled every
parameter past the first with the input length, so a tool declaring the two
capabilities declassified with handles nobody granted
(`tests/attack/KNOWN_GAPS.md`, "A forge tool's entry took capabilities nobody
granted").

The type-check implementation lives in
[`capability_tc.rs`](../../crates/sigil-compiler/src/type_check/capability_tc.rs),
and the taint transitions are enforced in
[`taint_check.rs`](../../crates/sigil-compiler/src/taint_check.rs).

## 5. CT intrinsics

SIGIL provides three typed, branch-free intrinsics:

```text
ct_eq(a: i64 | u64, b: i64 | u64) -> bool
ct_select(cond: bool, then_value: i64 | u64, else_value: i64 | u64) -> i64
ct_lt(a: i64, b: i64) -> bool    // signed order
ct_lt(a: u64, b: u64) -> bool    // unsigned order
```

Their result taint is the least upper bound of their inputs. Arity and operand
types are checked like other intrinsics. An operand must be 8 bytes wide, or an
integer literal no larger than `i64::MAX` (a larger one is a `u256`): the
sequences below are i64 sequences, so a 4-byte `i32` or `u32` operand is
rejected with `T075` rather than emitted into a module that does not validate.
Widen it first with `.as_i64()` or `.as_u64()`: both sign-extend an `i32` and
zero-extend a `u32`. A `u32` keeps its order under `ct_lt` either way, and an
`i32` only as an `i64`: `.as_u64()` makes it a `u64`, which `ct_lt` compares
unsigned, so a negative `i32` widened that way orders above every non-negative
one (`ct_lt_orders_an_i32_widened_to_u64_by_its_unsigned_bits`). The `T075`
hint says so, and that `ct_lt` needs two operands of one signedness.

`ct_eq` and `ct_select` act on the 64 bits as given. `ct_lt` compares two `i64`
as signed values and two `u64` as unsigned values, on all 64 bits. Its two
operands must have one signedness: one `i64` and one `u64` have no single
order, so that pair is rejected with `T075`; convert one operand with
`.as_i64()` or `.as_u64()` to choose the order. An integer literal beside a
`u64` is checked as a `u64`, as the type checker checks it beside `<`, so a
negative literal there (`-1` is one) is rejected with `T075`
(`ct_lt_refuses_a_negative_literal_beside_a_u64`). A binding of an un-annotated
literal (`let n = 5;`) is checked the same way, and `ct_lt` gives it that
order. `<` on such a binding does not yet: its emission takes the order from
the binding's `i64` local (the open literal-binding entry in
[`../../tests/attack/KNOWN_GAPS.md`](../../tests/attack/KNOWN_GAPS.md)). The
order is pinned at both ends of each type and on each side of its sign boundary by
`ct_lt_orders_every_i64_pair_at_the_extremes` and
`ct_lt_orders_every_u64_pair_at_the_extremes`
([`int_convert.rs`](../../crates/sigil-runtime/tests/int_convert.rs)). Until
2026-10-04 `ct_lt` returned the sign bit of the wrapping `a - b`, which
misordered a pair whose difference did not fit in an i64 and read a `u64` as
signed (the closed entry in
[`../../tests/attack/KNOWN_GAPS.md`](../../tests/attack/KNOWN_GAPS.md)).

The direct Wasm emitter uses fixed instruction sequences:

- `ct_eq`: XOR followed by zero test.
- `ct_select`: mask construction and bitwise selection, without Wasm
  `select` or conditional control flow.
- `ct_lt`: the sign bit, by a constant shift, of an overflow-safe word built
  with subtraction and bitwise operations (Hacker's Delight §2-12):
  `(a - b) ^ ((a ^ b) & ((a - b) ^ a))` for two `i64`, and
  `(!a & b) | ((!a | b) & (a - b))` for two `u64`.

The implementation is in
[`wasm.rs`](../../crates/sigil-compiler/src/wasm.rs). The byte-level regression
test in
[`taint_ct_audit.rs`](../../crates/sigil-compiler/tests/taint_ct_audit.rs)
compiles a fixture using all three intrinsics, `ct_lt` in both orders, and rejects conditional-control,
select, division, and remainder opcodes in the emitted function bodies. A
separate detector test proves that the audit notices division.

The byte audit is a regression fence for current direct emission. It is not a
proof about a downstream engine's machine-code lowering.

## 6. Enforcement ownership

| Concern | Authority |
|---|---|
| Lattice and source/sink checks | `crates/sigil-compiler/src/taint_check.rs` |
| Intrinsic typing | `crates/sigil-compiler/src/type_check/expressions/intrinsics.rs` |
| Declassification capability typing | `crates/sigil-compiler/src/type_check/capability_tc.rs` |
| Linear capability consumption | `crates/sigil-compiler/src/ownership.rs` |
| Direct Wasm sequences | `crates/sigil-compiler/src/wasm.rs` |
| Security claim boundary | `docs/SECURITY_MODEL.md` and `docs/SOUNDNESS_MATRIX.md` |
| Attack census | `ATTACK-MATRIX.md` |

Primary executable evidence:

- `taint_constant_time.rs`: rejection inventory, control flow, closure, actor,
  and source-rule coverage.
- `taint_constant_time_phase_b.rs`: declassification and CT intrinsic typing.
- `taint_ct_audit.rs`: emitted-Wasm opcode audit.
- `taint_heap_floor.rs` (the M6 ADDRESS LABEL section): a pointer's bits
  against its buffer's contents at CT006 and at a `let`/assignment.
- `formal_security.rs` (the rounds' section): `@SecretCT` arrays at proven
  and at variable indices, loop-carried `@SecretCT` locals, the open slice
  bounds-trap pin.
- `region_secret_compose.rs`: region and declassification composition.
- `sh-security-checkers.md` and its differential tests: declared self-host parity subset.

## 7. Explicit exclusions

The current guarantee does not cover:

- caches, predictors, speculation, page faults, shared execution units,
  scheduling, DVFS, power, EM, acoustic, or other physical channels;
- host import timing or arbitrary foreign code;
- timing introduced by Wasm engines, JITs, native compilers, or later
  optimization passes;
- trap timing, fuel exhaustion timing, or termination as an observable low
  output;
- historical runtime state such as mailbox, allocator, log, or scheduler
  effects from prior invocations;
- a transitive whole-program timing proof over helper state and environment;
- authenticity of compiler binaries or unsigned certificates.

Deployments requiring stronger side-channel resistance must pin the complete
toolchain and runtime and add platform-specific measurement and mitigation.

## 8. Maintenance contract

A language or codegen change that adds a control-flow construct, memory access,
variable-time operation, allocator, foreign boundary, actor boundary, or CT
intrinsic must classify its `@SecretCT` behavior in the same change.

The change must update, as applicable:

1. the taint checker and exact diagnostic inventory;
2. the attack matrix and generated diagnostic material;
3. negative and positive compiler fixtures;
4. the Wasm opcode audit for newly admitted CT codegen;
5. `SECURITY_MODEL.md`, `SOUNDNESS_MATRIX.md`, and residual-risk boundaries;
6. the self-host parity declaration, without widening unsupported claims.

Unsupported or ambiguous cases reject. A new construct must not inherit a
constant-time classification by omission.
