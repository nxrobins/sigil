# Sigil Diagnostic Codes

This is the canonical reference for every diagnostic code emitted by the Sigil
compiler. Each code is a stable identifier — once published, codes are never
renamed or repurposed (only deprecated). Agent-driven tooling can act on these
codes mechanically; the human-readable `title` and `hint` come from the central
registry at [`crates/sigil-compiler/src/diagnostics/registry.rs`](../crates/sigil-compiler/src/diagnostics/registry.rs).

## Code namespace

| Prefix | Category | Range |
|--------|----------|-------|
| `L` | Lexer | L001–L099 |
| `P` | Parser | P001–P099 |
| `N` | Name resolution | N001–N099 |
| `T` | Type checking (incl. monomorphization) | T001–T299 |
| `O` | Ownership / borrow | O001–O099 |
| `E` | Effect / taint | E001–E099 |
| `R` | Ring / structural capability / runtime | R001–R899 |
| `C` | Z3 capability proofs | C001–C099 |
| `F` | FFI / foreign types | F001–F099 |
| `S` | Source-limit / forge gates | S001–S099 |
| `Y` | Codegen: constructs lowering or Wasm emission refuses | Y001–Y099 |
| `I` | Internal compiler error | I001–I099 |

**Range policy**: 001–799 are compiler-emitted; 800–899 are reserved for
runtime feedback re-emitted as compile-style diagnostics; 900–999 are unstable
codes (tagged `(unstable)` in JSON and may be renamed before 1.0).

**JSON wire format**: see [`crates/sigil-compiler/src/diagnostics/json.rs`](../crates/sigil-compiler/src/diagnostics/json.rs)
for the schema. Every diagnostic carries `severity`, `code`, `title`,
`message`, `hint`, `doc_url`, and an optional `location { file, span, line, column }`.
`doc_url` uses the scheme `sigil://errors/<code>` so tooling can substitute a
real base URL later without a schema bump.

---

## Lexer (L)

### L001 — Invalid integer literal

Integer literals must fit in `i64`. Check for typos, oversized values, or accidental non-digit characters.

### L002 — Invalid float literal

Float literals must parse as `f64`. Use the form `1.5` or `1.5e3`; check for stray characters.

### L003 — Unterminated string literal

String literal opened with `"` but never closed. Add the closing `"` (escape inner quotes as `\"`).

### L004 — Unexpected character

This character has no meaning at this position. Remove it, or if it was meant to be part of a string, wrap the surrounding text in quotes.

---

## Parser (P)

### P001 — Expected token

The parser expected a specific token at this position. The message indicates what was expected; insert or correct the token. (This code covers all generic `expect_<token>()` helper failures.)

### P002 — Expected `module` declaration

Sigil source files start with `module <name>;`. Add the module declaration at the top of the file.

### P003 — Unknown ring annotation

`#[ring(...)]` accepts only `inner` or `outer`. Choose one of the two values.

### P004 — Expected `}` to close module body

The module body opened with `{` must be closed with `}`. Add the missing brace, or check for an unbalanced item declaration above.

### P005 — Expected `;` or `{` after module name

Use `module name;` for a top-level module, or `module name { ... }` for a scoped module.

### P006 — Expected item declaration

Inside a module body, declare items with `fn`, `actor`, `record`, `enum`, `cap type`, `effect`, `const`, `use`, `impl`, or `extern`.

### P007 — Expected ABI string after `extern`

Write `extern "C" fn ...;` — the ABI string identifies the calling convention.

### P008 — Expected `fn` after extern ABI

After the ABI string, the next token must be `fn` to declare an extern function.

### P009 — Duplicate `state` block in actor

An actor may have at most one `state { ... }` block. Merge the fields into a single block.

### P010 — Duplicate `init` block in actor

An actor may have at most one `init(...) { ... }` block. Merge the bodies, or move logic to a helper handler.

### P011 — Expected `state`, `init`, or `on` inside actor body

Actor bodies contain only `state { ... }`, `init(...) { ... }`, and `on Message(...) { ... }` items.

### P012 — Expected `fn` inside `impl` block

`impl <Type> { ... }` blocks contain only function definitions.

### P013 — Expected `,`, `;`, or `}` after field declaration

Field declarations are separated by `,` and the block is closed with `}`. Check for a missing comma.

### P014 — Expected literal value

This position expects a literal: integer, float, boolean (`true`/`false`), or string.

### P015 — Expected statement

Block bodies contain `let`, assignment, expression, `if`, `match`, `while`, `for`, or `return` statements.

### P017 — Expected `in` after `for` loop variable

`for` syntax is `for x in <iterable> { ... }` — add the missing `in`.

### P018 — Expected `,`, `;`, or `}` after match arm

`match` arms are separated by `,` and the block is closed with `}`. Check for a missing comma.

### P019 — Expected pattern

`match` patterns are: a literal (`1`, `"x"`, `true`), a binding (`x`), `_`, or an enum variant (`Some(x)`).

### P020 — Expected expression

This position expects an expression. Check for a missing operand or a stray operator.

### P021 — Unknown taint label

Taint labels are `@Public`, `@Internal`, or `@Secret`. Check the spelling and capitalization.

### P022 — Expected `Stop` or `Restart(n)` after `supervision:`

`supervision:` accepts `Stop` (terminate on failure) or `Restart(<n>)` (restart up to n times).

### P023 — Expected `actor` keyword

An `entry` modifier must precede an `actor` declaration: `entry actor Main { ... }`.

---

## Name resolution (N)

### N001 — Duplicate module

Two `module` declarations share a name. Rename one or merge their contents.

### N002 — Duplicate item definition

Two top-level items in the module share a name. Rename one or remove the duplicate.

### N003 — Duplicate actor handler

Two `on Message(...)` handlers within the same actor share a message name. Rename one or merge their bodies.

### N004 — Duplicate actor state field

Two fields within the actor's `state { ... }` block share a name. Rename one or remove the duplicate.

### N005 — Duplicate parameter name

Two parameters within the same function, init, or handler share a name. Rename one.

### N006 — Parameter shadows actor state field

An init or handler parameter has the same name as an actor state field. Rename the parameter to keep state references unambiguous.

---

## Type checking (T)

### T001 — Taint downgrade without declassification

Use `declassify(value, cap)` with a consumed Declassify capability, or accept a higher-or-equal taint level on the binding/return.

Scope note — heap floors. T001 is also the code the heap-content floors in `taint_check.rs` report under (BUG-2; `docs/CLAIMS.md` claim 53). Taint labels ride on values, not on heap contents, so a raw load (`load8`, `vec_load`, a `str_from_raw` view) or a typed memory read (`a[i]`, `r.f`, a state field, a `str` literal or f-string) is joined with a per-function floor raised by FFI and by every non-@Public memory write that can have reached its bytes first — including writes made by callees, closures and other actor handlers, and writes whose ADDRESS is secret. Reading such bytes into a @Public sink is reported as T001 at the sink the read flows into, not at the write that raised the floor. No separate code exists for this class. The floors are address-blind by design (a counted false positive: a callee reading its own fresh aggregate after the caller's secret raw store is rejected) and their open channels are recorded in `docs/RESIDUAL_RISKS.md` (SR-022 to SR-027) and `docs/CLAIMS.md` §C.

### T034 — Secret-dependent shift amount (CT008)

`<<` / `>>` by a `@SecretCT` AMOUNT is rejected: a shift by a data-dependent count is variable-time on cores without a barrel shifter and on microcoded shift paths, so the count leaks through timing. Only the right operand is checked — shifting a machine-width (`i32`/`u32`/`i64`/`u64`) `@SecretCT` VALUE by a `@Public` amount stays legal, because that latency depends on the public count alone (it is how constant-time code masks and rotates a secret). The exemption does not extend to `u256`: a `u256` `@SecretCT` value shifted by a `@Public` amount passes this rule (the taint pass runs first) but is then refused by the formal gate as `I013` on the `u256_shl`/`u256_shr` lowering — `{I013}` on `ae026aec` and on this branch, measured 2026-09-30 — so no `u256` shift involving `@SecretCT` compiles at all (a `u256` `@SecretCT` AMOUNT is `{T034}` like any other width). The check is on the taint label, so a `let`-copied or arithmetic-derived `@SecretCT` amount and the compound `<<=` / `>>=` forms are rejected the same way. Before this rule the shape compiled with an empty diagnostic set (measured 2026-09-20 on `ae026aec`; closed 2026-09-30, `tests/attack/KNOWN_GAPS.md` §CT008).

Make the shift count public data — a literal, a loop index over a `@Public` bound, or a `@Public` parameter — and express a secret-dependent selection with `ct_select` over the constant-count shifts; or step the amount down with `declassify_ct` first if its secrecy is no longer required.

### T040 — Constant value type mismatch

The constant's value type does not match its declared annotation. Either change the annotation or cast the value to the expected type.

### T041 — Let binding type mismatch

The let binding's value does not match its declared type annotation. Drop the annotation to let the type be inferred, or fix one side to match.

### T042 — Cannot assign to immutable variable

Declare the binding with `let mut name = ...` to allow reassignment.

### T043 — Reassignment forbidden — value owns a linear or scope-tied resource

Reassignment via `let mut x: T = ...; x = ...;` is permitted for primitives, `ActorRef`, arrays, and any user-defined record / enum whose fields are themselves reassignable. It is rejected when the value transitively owns a capability (which would break linear-move discipline) or a borrow (which would leave the borrow tracker holding a dangling source). For cap-bearing values, consume the cap rather than store it. For borrow-bearing values, drop the borrow before reassigning. The message names which category fired so the fix is unambiguous.

### T044 — Missing return value

The function declares a non-unit return type but no `return <value>` statement reaches the end. Add a return value on every control-flow path.

### T045 — Assignment value type mismatch

The assigned value's type does not match the variable's declared type. Convert the value or change the variable type.

### T046 — Unsupported let binding annotation

Let bindings only accept built-in primitive type annotations today. Drop the annotation to let inference run, or use a built-in type.

### T047 — `return` requires a value

The function returns a non-unit type but this `return` has no value. Add the value: `return <expr>;`.

### T048 — Unit-returning function cannot return a value

This function returns `()` (no return type or `-> ()`). Change to `return;` or remove the return.

### T049 — Return value type mismatch

The returned value's type does not match the function's declared return type.

### T050 — `if` condition must be `bool`

`if` requires a boolean condition. Compare your value (e.g., `x == 0`) instead of using it directly.

### T051 — `while` condition must be `bool`

`while` requires a boolean condition. Compare your value (e.g., `i < n`) instead of using it directly.

### T052 — `for-in` requires an array

`for x in ...` only iterates arrays today. Materialize a `[...]` literal or pass an array variable.

### T053 — `match` arm guard must be `bool`

Guards (`if <expr>`) must evaluate to `bool`. Compare your value rather than using it directly.

### T054 — Numeric operator requires matching operands

Arithmetic operators (`+`, `-`, `*`, `/`) require both operands to be the same numeric type (`i32`, `u32`, `i64`, `u64`, or `f64`). Bit operators (`<<`, `>>`, `&`, `|`) additionally require integer operands — floats and bools are rejected. Cast one side or change the literal type to match.

### T055 — Comparison operator requires comparable operands

Comparison operators (`<`, `<=`, etc.) require operands of compatible types. Cast or normalize the types before comparing.

`==` and `!=` compare scalars, `str`, and a fieldless enum (by variant) with a value of the same enum. They refuse a record, a tuple, an array, an enum with a payload variant (`Option` and `Result` included), a reference, a slice and a closure, which have no value equality (SD-1, audit of 2026-11-10): compare the parts one by one, or `match` an enum's variants. Raw pointers, `ActorRef`, capability values, `Region` and `Slot` compare by identity, unless a raw pointer's target or a `Slot`'s type argument is or holds a `u256` or `i256` (`Slot<u256>`, a pointer to a `u256` or to a record with a `u256` field): that comparison is refused, as is any operand holding a wide integer that is not itself a bare `u256`.

### T060 — Undefined local

This name is not in scope. Declare it with `let`, add it as a parameter, or check the spelling.

### T062 — Undefined function

No function with this name is in scope. Declare it, import it via `use`, or check the spelling.

### T064 — Unknown actor

No actor with this name has been declared. Add an `actor X { ... }` definition or check the spelling.

### T065 — Actor has no such handler

The actor does not declare a handler for this message. Add `on Message(...) { ... }` to the actor body, or check the message name.

### T066 — Unknown type

No type with this name is in scope. Declare a `record`, `enum`, or `cap type`, import via `use`, or check the spelling.

### T067 — Unknown actor in `ActorRef<T>`

The named actor does not exist. Declare `actor X { ... }` with that name, or correct the spelling.

### T069 — Unknown effect in `handle` block

Declare the effect with `effect X;` somewhere in scope, or check the spelling. `Unsafe`, `FFI`, `NetIO`, `FsIO`, `Alloc` are well-known names.

### T070 — Function call arity mismatch

Pass the exact number of arguments the function declares.

### T071 — Function argument type mismatch

Each call argument must match the declared parameter type. Convert or cast the offending argument.

### T072 — Enum variant constructed with wrong arity

Provide exactly the number of fields declared by the enum variant.

### T073 — Function returning `()` used as a value

This function does not return a value. Call it as a statement, or change the function to return a value.

### T074 — Intrinsic call arity mismatch

`alloc` takes 1 argument; `load8` takes 1; `store8` takes 2. Check your call site.

### T075 — Intrinsic argument type mismatch

Intrinsic arguments must be integer types: `alloc(size: i64)`, `load8(ptr: i64)`, `store8(ptr: i64, val: i64)`.

### T080 — Match arm after catch-all is unreachable

The `_` arm matches everything; arms after it are dead. Move them above the `_` arm or remove them.

### T081 — Match pattern type does not match scrutinee

Each pattern must match the type of the matched expression. Use a literal of the same type or restructure the match.

### T082 — Duplicate match pattern

The same literal appears as the head of two arms — only the first can match. Remove the duplicate.

### T083 — Duplicate `_` match arm

A `match` may have at most one catch-all `_` arm. Remove the duplicate.

### T084 — Variant pattern against non-enum scrutinee

Enum variant patterns (`Some(x)`, `Err(e)`) only match enum-typed scrutinees. Match a different shape, or change the scrutinee.

### T085 — Enum variant pattern arity mismatch

The pattern must bind exactly as many fields as the enum variant declares.

### T086 — Enum has no such variant

The named variant is not declared on this enum. Add it to the enum definition, or use an existing variant name.

### T087 — Non-exhaustive match (missing variants)

Add an arm for every missing enum variant, or add a `_` catch-all.

### T088 — Non-exhaustive match (add `_` arm)

Add `_ => { ... }` as the final arm to cover remaining cases.

### T089 — Cannot infer type of empty array literal

Annotate the binding (e.g., `let xs: [i64] = [];`) so the element type is known.

### T090 — Entry actor must be named `Main`

An `entry actor` must be declared as `entry actor Main { ... }` — rename the actor or move `entry` to a different one.

### T091 — Multiple entry actors

Only one actor across the program may carry the `entry` keyword. Drop `entry` from all but one.

### T092 — Actor capability state must be in `init`

Capability state fields cannot be implicitly created — they must be passed via an `init(<name>: <CapType>)` parameter.

### T093 — `ask` timeout must be `i64`

`ask(msg, timeout: <i64>)` — the timeout is a number of milliseconds (i64).

### T094 — Spawn init argument arity mismatch

Pass exactly the init arguments declared by the spawned actor's `init` block.

### T095 — Spawn init argument type mismatch

Each spawn argument must match the declared `init` parameter type.

### T096 — Spawn supports cap-typed init args only

Today `spawn::<Actor>(...)` accepts only capability-typed init arguments. Restructure the actor to receive non-cap state via messages.

### T097 — Message target must be `ActorRef<T>`

`x.send(...)` and `x.ask(...)` require `x: ActorRef<T>`. Pass an actor reference, not a primitive.

### T098 — `ask` requires handler to return a value

`ask` is request/response — the handler must declare `-> <T>`. Use `send` for fire-and-forget, or add a return type.

### T099 — `ask` return type must be `Send`

Return types crossing the actor boundary must implement `Send`. Use bool, i64, ActorRef<T>, or a cap type.

### T100 — `.restrict()` requires a capability

`x.restrict(<authority>)` requires `x` to be a capability. Pass an owned cap type rather than a primitive.

### T101 — Unknown authority on `.restrict()`

The authority name does not match any declared by `cap type X { authority1, authority2, ... }`. Add the authority or fix the spelling.

### T102 — `.split()` requires a capability

`x.split(<amount>)` requires `x` to be a capability. Pass a cap-typed value (typically `Fuel`).

### T103 — `.split()` amount must be `i64`

The split amount is `i64`. Use a literal or cast.

### T104 — `grant` requires `&cap T`, not a slice

`grant(&cap_value, ...)` — pass a single borrowed capability, not a slice or array.

### T105 — `grant` requires `&cap T`

Borrow a capability with `&cap_value` (or `&self.cap`) for the first argument of `grant`.

### T106 — `grant` closure parameter type mismatch

The closure's parameter type must equal `&CapType` of the borrowed capability.

### T107 — `grant` closure parameter arity

The `grant` closure takes exactly one parameter — the cap reference.

### T108 — `grant` body must be a closure

Pass a closure as the second argument: `grant(&cap, fn(c: &CapType) -> T { ... })`.

### T109 — Cross-ring return error must be `ErrorCode`

Functions returning `Result` across ring boundaries must use `ErrorCode` (a `u32`). Use rich error types only within a single ring.

### T110 — `declassify` requires `Cap<Declassify>`

Pass an owned `Declassify` capability as the second argument: `declassify(value, declass_cap)`.

### T111 — `region` size limit must be numeric

Pass an integer literal or expression as the size argument: `region buf(1024) { ... }`.

### T112 — `ask` return type currently restricted

`ask` return values are limited to bool, i64, ActorRef<T>, and cap types in the current runtime ABI.

### T113 — Message constructor required

`send` and `ask` expect a constructor call like `MessageName(arg1, arg2)`, not a free expression.

### T114 — Message constructor must be a simple call

Use `Name(...)` — no chained calls, methods, or paths in the message constructor position.

### T115 — Send/ask handler arity mismatch

Pass exactly the number of arguments the handler's `on Message(...)` signature declares.

### T116 — Send/ask handler argument type mismatch

Each message argument must match the handler's declared parameter type.

### T117 — Send/ask argument is not `Send`

Message arguments crossing the actor boundary must implement `Send`. Use bool, i64, ActorRef<T>, or a cap type.

### T118 — Send/ask argument type currently restricted

Today the runtime ABI accepts bool, i64, ActorRef<T>, and cap-typed message arguments only.

### T120 — Type has no such field

The named field is not declared on the record. Check the spelling or add the field to the `record` definition.

### T121 — Type is not a record

Field access is only valid on `record` types. Use a different operation appropriate for this type.

### T122 — Cannot access field on non-record value

Field access (`.x`) is only valid on values of `record` types. Restructure to project from a record.

### T130 — Cannot call method on this type

The receiver type does not support method calls in this position. Use a free function or restructure the expression.

### T131 — Method call arity mismatch

Pass exactly the number of arguments the method declares.

### T132 — No such method on type

The receiver type has no method with this name. Check the spelling, or use a free function.

### T133 — Cannot borrow primitive type

Only heap-allocated types (records, arrays, capabilities) can be borrowed. Pass primitives by value.

### T140 — Array element type mismatch

All elements of an array literal must share the same type. Cast or normalize the offending element.

### T141 — Cannot index non-array value

Indexing (`arr[i]`) requires an array type. Use a different operation appropriate for this type.

### T142 — Array index must be integer

Array indices must be integer types (`i32`/`u32`/`i64`/`u64`). Cast or change the index expression.

### T150 — Could not infer type parameter

Use turbofish syntax to specify the type parameter explicitly: `f::<i64>(x)`.

### T151 — Type expansion limit exceeded

Generic specialization or type-alias expansion exceeded the compiler's work bound. Break the recursion, simplify the type chain, or add concrete annotations.

### T160 — Extern function must declare `FFI` effect

Add `! { FFI, Unsafe }` to the extern signature: `extern "C" fn x() -> i32 ! { FFI, Unsafe };`.

### T161 — Extern function must declare `Unsafe` effect

Add `Unsafe` to the extern's effect row: `extern "C" fn x() -> i32 ! { FFI, Unsafe };`.

### T170 — Supervision `max_restarts` out of range

`supervision: Restart(n)` accepts n in 1..=255. Choose a value within range.

### T171 — Supervision `max_restarts` must be integer literal

Pass a literal: `supervision: Restart(3)`. Variables and expressions are not supported here yet.

### T172 — Supervision `max_restarts` must be compile-time literal

The `max_restarts` argument must be a compile-time integer literal so the supervision strategy is known statically.

### T180 — `?` error type mismatch

The `?` operator's error type must match the enclosing function's `Result` error type. Convert via `.map_err(...)` or change one side.

### T181 — `?` requires `Result` return type

`?` only works inside functions returning `Result<_, E>`. Change the function's return type or restructure to handle the error inline.

### T182 — `?` requires a `Result` value

`?` can only be applied to `Result<T, E>` values. Wrap the value or restructure the call.

### T190 — Range pattern: lower bound greater than upper bound

Inclusive range patterns (`lo..=hi`) require `lo <= hi`. A range like `57..=48` is unsatisfiable — the arm can never fire — so the type-checker rejects it rather than leaving a dead arm at runtime. Swap the bounds to `48..=57`.

### T191 — `Slot<T>` requires T to be a capability type

`Slot<T>` is the built-in linear container designed for capability accumulation. Instantiate with a `cap type` (e.g., `Slot<Fuel>`), not a primitive or record. Using non-cap T would bypass the Z3 authority propagation that makes Slot safe.

### T192 — `slot_new` requires a type argument

Slot's element type can't be inferred from the empty argument list. Specify it explicitly at the call site: `slot_new::<Fuel>()`.

### T193 — Type name `Slot` is reserved

`Slot` names the built-in linear container; user records, enums, and cap types cannot reuse the name. Rename your type (e.g., `SlotState`, `MySlot`) — a user `enum Slot<T>` would otherwise shadow the built-in and re-introduce the aggregate-smuggling vector T184 closes for user enums.

<!-- T194 (multi-put-to-same-slot rejection) was retired in Wall 1 Step 4.
     The Z3 source rule now folds every SlotPut's authority into a
     conservative meet at each SlotTake, so multi-branch puts are sound
     without a structural rejection. -->

### T195 — Deadline-typed capability subtype mismatch

The source capability's declared deadline is earlier than the target site requires. Wall 2 Stage 1 added covariant subtyping for parametric (deadline-typed) caps: `Approval(D_a) <: Approval(D_b)` iff `D_a >= D_b`. A longer-lived cap is acceptable wherever a shorter-lived one is required, but the reverse fails. T195 also fires when a parametric form meets a non-parametric form at the same name — those are distinct types. Widen the target's expected deadline to be ≤ the source's, or narrow the source via `restrict_deadline(...)` once that primitive ships in Stage 2/3 of the deadline-typed cap rollout.

### T196 — Parametric capability requires a deadline literal at this position

The capability type was declared as parametric (`cap type <Name>(<param>: i64) {}`); every reference must supply a bound `i64` deadline literal — e.g., `Approval(2030_06_01)`. Add the literal at this site, or, if the cap should be non-parametric, change the declaration to `cap type <Name> {}`.

### T197 — Non-parametric capability cannot accept a deadline literal

The capability type was declared as non-parametric (`cap type <Name> {}`); references must not supply a `(...)` argument. Remove the literal at this site, or, if the cap should be parametric, change the declaration to `cap type <Name>(<param>: i64) {}` (Stage 1 supports a single `i64` parameter).

### T198 — Invalid parametric capability declaration

Parametric capability types are declared as `cap type <Name>(<param>: i64) {}`. Empty parentheses, missing parameter type, and non-`i64` parameter types are not supported in Stage 1. Use the canonical form, or omit the parentheses entirely for a non-parametric cap.

### T199 — Parametric capability literal is past the build-time deadline

The cap-type literal declares a deadline earlier than the value supplied via `--build-deadline`, OR a `restrict_deadline(D')` argument narrows past the build deadline. The compiler refuses to build a program whose caps would be stale at compile time. Either widen the literal to a value `>=` the build deadline, raise the build deadline (or drop the flag), or remove the narrowing if it's intentional staleness for testing. Wall 2 Stages 2-3.

### T200 — `restrict_deadline` cannot extend, run on non-parametric, or narrow a multi-parameter cap

`cap.restrict_deadline(D')` produces a cap with `min(D_orig, D')` — it can only narrow a SINGLE-parameter cap. Three variants fire T200: (a) extension (`D' > D_orig`), (b) call on a non-parametric cap (no deadline to narrow), (c) call on a multi-parameter cap (Wall 3 Stage 1 doesn't support multi-parameter narrowing — split into separate single-parameter cap types). Wall 2 Stage 2 + Wall 3 Stage 1.

### T201 — Parametric capability used with wrong number of values

`cap type Limited(deadline_ms: i64, max_uses: i64) {}` declares arity 2; usages must supply exactly 2 `i64` literals (e.g., `Limited(2030, 5)`). Arity mismatch (M != N, both > 0) fires T201. The arity-0 cases are still T196 (parametric used without values) and T197 (non-parametric used with values). Supply exactly the declared number of values at the usage site, matching the declared parameter order. Wall 3 Stage 1.

---

## Ownership / borrow (O)

### O001 — Use after move (or duplicate linear use)

A linear value (capability, message payload) cannot be used after it has been moved. Restructure to avoid the second use, or split the capability via `cap_split` first.

### O006 — Compatibility alias for T254 region escape

Retained for diagnostic-code compatibility; not emitted. Region escape is enforced as T254.

### O007 — Move while borrowed

Cannot move a value while a borrow (or active grant) is outstanding. Drop the borrow first, or restructure to avoid the move.

---

## Effect / taint (E)

### E001 — Undeclared effect required by callee

Add the missing effect to this function's `! { ... }` row, or wrap the call site in a `handle <Effect> { ... }` block if you have authority for it.

**Scope — E001 is raised by TWO PASSES.** The effect checker (`effect_check.rs`, four sites) and
the type checker's generic call path (`bind_and_check_effect_rows`,
`type_check/expressions/calls.rs`, one site) both raise it. They have different scoping rules and
only the effect checker is ring-aware, so no single "E001 fires in ring X" sentence is true of the
code. (E002, by contrast, has exactly one emitter, in the effect checker — see its entry.) All
three paragraphs below are pinned as exact code sets: the non-generic and Emitter-2 paragraphs by
`crates/sigil-compiler/tests/effect_ring_scope.rs`, the generic paragraph by
`crates/sigil-compiler/tests/effect_ring_routing.rs`.

**Emitter 1 (effect checker), non-generic code:** fires in `#[ring(outer)]` modules only. The
effect checker skips inner-ring modules wholesale, and inner is the default ring when no `#[ring]`
attribute is written — so an undeclared-effect call, an `alloc` under an empty row, or a closure
defined and applied inside one inner-ring function under an empty row compiles clean there, and an
outer-ring function placed after an inner-ring module still fires E001. That exemption is bounded
by the host boundary, not by the absence of effects: `alloc` is an inner-ring primitive and it
does perform the registered `Alloc` effect — it is simply not charged to a row there. What
inner-ring code cannot do is reach the host, and two fences carry that: R003 rejects an inner-ring
`extern` call and R004 rejects every call across the ring boundary, one made inside a `grant` body
included (a `grant` closure runs in its caller's ring). E003 is a weaker, row-hygiene fence, not a
host-boundary one (see its entry below).

**Emitter 1 (effect checker), generic code:** a monomorphized generic instance — and any closure
lambda-lifted while its body is checked — is walked unless the module that DEFINES the generic is
inner-ring (`docs/specs/lexical-generics.md`, LG-4). Its body is checked in the definer's scope
(LG-2/LG-3), so the definer is the only module whose names it can reach and the only module whose
ring and trust it answers to: an inner-ring generic is exempt exactly as its non-generic twin is,
an outer-ring generic is walked, and neither module order nor the instantiating module matters.
(On `main` at `ae026aec` the instance was checked under the program's FIRST module's ring instead,
and BUG-5b's governing meet then took every module whose scope the body had reached — see
`docs/SOUNDNESS_MATRIX.md` SND-EFFECT-001 and SR-019.) The instance is also EMITTED in its
definer's ring (LG-5), so a program this check accepts is not refused at emission for it (R007 is
a backstop; see R007). The type checker's generic call-site row check also raises E001 and
consults no module at all — Emitter 2 below.

**Emitter 2 (type checker, generic callees) — RING-BLIND, and not the routing gap above.** When
the callee is a GENERIC function, `bind_and_check_effect_rows` enforces row contravariance on each
of its `Fn`-typed formals — `actual_row ⊆ concrete(formal) ∪ binding(row variable)` — because the
generic call path has no `type_compatible` argument loop to do it. It runs in the type-check pass,
which is given no ring at all, and it consults no module ordering. Measured: passing an effectful
closure to a generic callee's concrete `! { }` formal gives exactly `{E001}` under the default
(inner) ring, under an explicit `#[ring(inner)]`, and under `#[ring(outer)]` — identical source,
identical code set — and it is still exactly `{E001}` when every module in the program is
inner-ring, where the monomorph routing above would end in the wholesale skip. A `handle` around
the call site does not silence it (this checks the argument against the formal's declared row, not
the available-effect set). Two boundaries keep it from being a general rule: with a row-VARIABLE
formal (`! { e }`) the variable binds the argument's row and the program is clean, and the
non-generic twin never reaches this code at all — `type_compatible` reports that shape as `{T071}`,
a type error, in both rings.

### E002 — `handle Unsafe` requires a `#[trusted]` module

Move this code into a `#[ring(outer)] #[trusted]` module, or remove the `handle Unsafe { ... }` block if it isn't actually needed.

**Scope, non-generic code:** fires in `#[ring(outer)]` modules only. Unlike E001, E002 has exactly
one emitter and it is the ring-aware one, so the effect checker's ring skip accounts for this
code's whole scope — the only question left is which ring that skip sees, which is the generic
paragraph below. The skip covers inner-ring (default-ring) modules, so a `handle Unsafe` block in
a non-generic inner-ring function compiles clean. What it grants there is nothing reachable: a
`handle Unsafe` block only widens the available effect set, and the call it would authorize — an
`extern` — is still rejected by R003, while a direct call to an outer-ring wrapper is rejected by
R004. Note that E003 does not cover this case at all: the function declares no row, so there is
no `Unsafe` in a row for E003 to reject. Pinned by
`crates/sigil-compiler/tests/effect_ring_scope.rs`.

**Scope, generic code:** a `handle Unsafe` inside a generic function — bare or inside a closure
written in it — holds the `#[trusted]` authority iff the module that DEFINES the generic is
trusted (`docs/specs/lexical-generics.md`, LG-4). The body is checked in the definer's scope, so
only the definer's code can run under the handle: it is rejected in an untrusted module's generic
whoever calls it, and accepted in a trusted module's generic whoever instantiates it, in any module
order — exactly the non-generic twin's verdicts. (BUG-5b's meet rejected the trusted generic from
an untrusted caller because the body then resolved names in the caller's scope; SR-019.)

### E003 — Inner-ring function declares a privilege effect

Inner-ring functions cannot declare `Unsafe` or `FFI` in their effect row — those are outer-ring privileges. Other effects (`Alloc`, user-declared domain effects) are fine to declare in inner ring. Either move the function to a `#[ring(outer)] #[trusted]` module if it genuinely needs the privilege effects, or drop just `Unsafe`/`FFI` from the row.

**Scope:** this is row hygiene, not a host-boundary fence — it rejects the NAME appearing in a
declared row and nothing else. A row-less inner-ring function may still write `handle Unsafe`,
and the validator walks free `FnDef` items only, so an inner-ring impl method may declare
`Unsafe` in its row with no diagnostic. Both limits are recorded in
`tests/attack/KNOWN_GAPS.md`; the fences that actually stop inner-ring code from reaching the
host are R003 and R004.

---

## Ring / structural capability / runtime (R)

### R001 — Outer-ring code cannot own capabilities

Outer-ring code cannot own a capability, as a parameter, a return value, or a local. Keep the code
that owns and uses the capability in an inner-ring module. Outer-ring code may take a borrowed
`&Cap` parameter, but no call crosses the ring boundary, a call made inside a `grant` body
included (see R004), so an inner-ring capability cannot be handed to outer-ring code.

**Scope, generic code (R001 and R002):** a monomorphized generic instance is held to the
outer-ring cap rules iff the module that DEFINES the generic is outer-ring
(`docs/specs/lexical-generics.md`, LG-4), whatever module sorts first and whoever instantiates it:
an outer-ring generic that owns a cap is R001 (and one returning a cap-reference type is R002)
even with an inner-ring module first, and an inner-ring generic is judged exactly as its
non-generic twin. An outer-ring module reaches an inner-ring generic only through `use`, and that
call is R004 at the call site (LG-1). The instance is emitted in its definer's ring (LG-5), so a
generic this check accepts is not refused at emission (see R007).

### R002 — Capability reference returned from an outer-ring function

An outer-ring function may not return a type containing a `&cap T` reference. The check is
structural, through tuples, arrays, closure parameters and returns, and generic arguments. Return
owned data instead. This is a return-type test only: it does not track a reference's lifetime
against its `grant(...)` scope, which the ownership pass confines separately (O007).

### R003 — Inner-ring code cannot call `extern` functions

Inner-ring code cannot reach FFI, directly or through another module: a call into an outer-ring
wrapper is a cross-ring call (R004), a call made inside a `grant` body included. If the calling
module is FFI surface code, declare it `#[ring(outer)] #[trusted]`; outer-ring code cannot own
capabilities (R001) or call inner-ring modules (R004). Otherwise keep the FFI call out of
inner-ring code.

**Scope, generic code:** a monomorphized generic instance is held to R003 iff the module that
DEFINES the generic is inner-ring (`docs/specs/lexical-generics.md`, LG-4), whatever module sorts
first. An extern call in an inner-ring generic is R003 wherever it is instantiated. An outer-ring
generic cannot reach an inner-ring caller's `extern` at all: its body resolves names in its own
module (LG-2), where that extern is not in scope (T062 bare, T155 qualified), and the inner
caller's call into the outer generic is R004 (LG-1).

### R004 — Call across the ring boundary

No call crosses the ring boundary, in either direction. `grant` is not a way across: it lends a
borrowed capability to a closure that runs in the caller's own ring, so a cross-ring call made
inside a `grant` body is rejected like any other. Declare the calling module
`#[ring(outer)] #[trusted]` if it needs FFI-backed code, or call only modules in its own ring.

The message names the fix for the direction. An inner-ring caller is told to add
`#[ring(outer)] #[trusted]`. An outer-ring caller is already in the outer ring, and `#[trusted]`
would not change its ring, so it is told to remove `#[ring(outer)]`, and `#[trusted]` if present,
when the module does not need FFI, or else to call only outer-ring modules. (`#[trusted]` alone
does not parse, so leaving it behind is not an option.)

**Scope:** the type checker raises R004 at the source call site, for a call to a GENERIC free
function exactly as for a non-generic one (`docs/specs/lexical-generics.md`, LG-1): a generic
resolves through the caller's own module, its `use` imports or a qualified path, and a `use`'d
generic in the other ring is R004 at the call. Calls INSIDE a generic function's body are judged
against the ring of the module that DEFINES the generic (LG-2), whoever instantiates it, so such an
R004 names the definer's own cross-ring call and its fix applies to the definer. (Until LG the
generic resolved program-wide by bare name, bypassing this rule, and its body was judged against
the instantiating module's ring — `tests/attack/KNOWN_GAPS.md`, closed.) Generic methods were never
split this way, because a method call resolves only within the caller's ring.

### R005 — Compatibility alias for T109 ring-error sanitization

Retained for diagnostic-code compatibility; not emitted. Cross-ring rich errors are rejected as
T109; use `ErrorCode` (`u32`).

### R007 — A lowered call crosses the ring boundary

After lowering, this call's callee is emitted in the other ring's module, which has no index for
it. No call written in source reaches here: a cross-ring source call is R004, and a monomorphized
generic instance is emitted in its definer's ring (`docs/specs/lexical-generics.md`, LG-5), beside
every caller R004 admits. The call was inserted by lowering — an f-string with a hole in an
`#[ring(outer)]` module lowers to the inner-ring stdlib string helpers (`str_concat`, `str_itoa`),
which the outer ring cannot call (issue #772). Build the string without an f-string hole in
outer-ring code, or move the formatting into an inner-ring module.

The gate (`ring_check::check_air_ring_placement`) runs over the exact AIR the emitter receives,
after the ring and effect checks, and the emitter's narrated ICE is its backstop. History: until
LG-5 an instance was filed in the FIRST module of the compilation unit and took that module's
ring, so in a two-ring program a generic defined and called inside one ring landed in the other
ring and was refused here (SR-018's bound, #768); the hint then told users to reorder modules.
That filing is gone, and so is the refusal.

### R008 — Outer-ring `extern` requires `#[trusted]`

Declaring an `extern` binds a host function, and only a `#[trusted]` module may do that. Add
`#[trusted]` after the module's `#[ring(outer)]`, or call the host function through a trusted
module's wrapper instead, such as the stdlib `fs` module; calling such a wrapper needs only the
outer ring. Generic code resolves names in the module that defines it, so a generic may call only
its own module's `extern`, and only when that module is `#[trusted]`.

**Scope:** the check is on the declaration, so it fires even when nothing calls the extern. It
covers outer-ring modules only. An inner-ring module cannot be `#[trusted]` at all (R006), and any
call it makes to an `extern` is already R003.

The call half repeats the verdict at the call inside generic code. A generic body resolves names
in its DEFINER's scope (`docs/specs/lexical-generics.md`, LG-2/LG-3) and an `extern` is private to
its module, so the only extern a generic can call is its own module's, which the declaration half
already holds to that module's trust; the call half names the definer at the call, the same rule
`handle Unsafe` follows (E002). A call counts as an extern call only when it resolves to an extern
declaration; a local function that shares an extern's name stays an ordinary call. (Until LG-2 the
body resolved names in the instantiating module's scope, so an untrusted generic could reach a
trusted module's extern and the call half held it to the meet of every governing module — which
over-rejected a trusted module's generic wrapper when an untrusted module instantiated it first,
SR-019. Both are gone: the untrusted generic's call does not resolve, T062, and the trusted wrapper
is accepted from any module.)

### R009 — Messaging, spawn or capability operation in outer-ring code

The outer-ring module has no host import for `send`, `ask`, `spawn` or a capability operation
(`.restrict()`, `.split()`, `.draw()`, `mint`), so outer-ring code cannot use them. Move the code
that messages, spawns or operates on a capability into an inner-ring module. Outer-ring code is FFI
surface: it cannot own a capability (R001), and no call crosses the ring boundary (R004), so it
cannot reach that code by a call either.

**Scope:** the check runs on the lowered program just before Wasm emission, on every function that
lowering places in the outer ring, as R007 does. It reports each operation once per function, at
the function's declaration. Earlier checks refuse most of these shapes first. R014 refuses an actor
declared in an outer-ring module, so an operation on an outer-ring actor's state never reaches this
check from source. R001 refuses a capability operation whose result is bound to a variable. What
reaches R009 from source today: a message (`send` or `ask`) from an outer-ring function to an
inner-ring actor it is handed an `ActorRef` to, and a capability operation whose result is never
bound and that needs no actor, such as `mint FileAccess for f;` in a function that holds the
minting authority. R009 refuses any other such statement that reaches emission. Before R009 and
R014, these shapes passed every checker and crashed the compiler at emission (SR-033).

### R014 — Actor declared in an outer-ring module

The actor runtime hosts only the inner-ring module, so an actor declared in a `#[ring(outer)]`
module could never run. Declare the actor in an inner-ring module. An outer-ring module is FFI
surface: it holds functions, such as a tool's `tool_main`, and not actors.

**Scope:** the check runs during type checking, on every actor declared in an outer-ring module,
and reports each one at its declaration. `wasm::emit` places an outer-ring actor's init and
handlers in the outer module, and every actor runtime path bootstraps the inner module alone, so
before R014 such an actor compiled and then failed at bootstrap with a missing handler export
(SR-036). An outer-ring module that declares no actor is unaffected, and so is an inner-ring actor
beside it.

### R010 — Non-capability spawn argument

`spawn::<Actor>(...)` requires capability-typed arguments. Pass a value declared with `cap type T` rather than a primitive or record.

### R011 — Non-capability fuel argument

The fuel argument to `spawn` must be a `Fuel`-typed capability. Pass an owned `Fuel` cap (often a state field) rather than a primitive.

### R012 — Non-cap source or destination at restrict/split

`cap_restrict` and `cap_split` must consume and produce capability-typed values. Check the AIR pipeline if you see this — it usually indicates an upstream type-check bug.

### R800–R807 — Runtime feedback (re-emitted as compile diagnostics)

These codes are emitted by the CLI when a runtime error is translated into the
diagnostic envelope (so the agent loop sees a uniform shape).

| Code | Title |
|------|-------|
| R800 | Runtime error (catch-all / CLI invocation error) |
| R801 | Fuel exhausted |
| R802 | Missing Wasm export |
| R803 | Tool trapped during execution |
| R804 | Tool module missing `tool_main` entry point |
| R806 | Capability table error |
| R807 | Wasm validation or instantiation error |
| R810 | Certificate file unreadable, not a regular file, or over 1 MB |
| R811 | Certificate JSON parse failure |
| R812 | Certificate schema version unsupported by gate (v3 only) |
| R813 | Source fingerprint mismatch |
| R814 | WASM inner-module fingerprint mismatch |
| R815 | WASM outer-module fingerprint mismatch or missing |
| R816 | Effect set mismatch between certificate and runtime |
| R820 | Certificate provenance did not validate |
| R821 | Shipped WASM module could not be bound to the certificate's source |
| R822 | Capability grants do not match the tool entry's parameters |
| R823 | Request stopped by the server at a limit (`sigil-mcp`'s time or heap limit for a request worker) |
| R824 | Request's worker process ended without an answer (`sigil-mcp`: a stack overflow, an abort, a kill) |
| R825 | Grant request refused by the operator's grant ceiling (`sigil-mcp`: a grant outside the ceiling, or any grant on a server started without one) |

---

## Z3 capability proofs (C)

### C001 — Capability forgery

Capabilities cannot be constructed from record literals. They must come from `init` parameters, `spawn` results, `cap_split`, or `cap_restrict`.

### C002 — Capability provenance violation

Z3 detected a capability variable that may have originated from an illegitimate source (forged record, unverified value). Trace the cap's source back to an init parameter, spawn result, or attenuation site.

### C003 — Capability authority escalation

A restricted capability (via `cap_restrict`) was passed where full authority is required. Pass the unrestricted capability, or restructure the callee to accept the restricted authority set.

### C004 — Capability verifier solver timeout

Z3 returned UNKNOWN — could neither prove nor refute the property within configured limits. Simplify the cap flow, or increase solver limits if you control the build.

### C005 — SMT query outside the decidable fragment (internal)

The runtime fragment guard rejected a solver query before it reached Z3 (quantifier, disallowed op/sort, uninterpreted function, off-width bitvector, mixed theories, or oversized formula). Every query is compiler-constructed, so this is a compiler bug — please report it. The program is conservatively rejected, never accepted unverified.

### C013 — Capability without a recognised full-authority origin put into an aliasable slot

A capability may be put into a slot that other code can reach — a `Slot<Cap>` parameter, an actor-state slot, a copied, passed, stored or captured slot — only if its origin is one this gate recognises as full authority: a non-closure parameter, `mint`, an actor-state read, or a DIRECT call result, directly or through `let`, `draw` or `split`. A closure-call result (`CallIndirect`) and an FFI result (`ExternCall`) are NOT recognised: their arguments cross no full-mask sink, so passing a full capability through a closure and putting the result is C013. Anything else may only be put into a slot created by `slot_new` in the same function and used nowhere else but `slot_put`/`slot_take` there. Both authority checkers key a slot's contents on the taking function's own variable, so a put through an alias would be invisible to the take's authority meet. To narrow authority, put the full-authority capability and call `.restrict(...)` on the value returned by `slot_take` at the point of use. Unlike C001–C005 this check is structural and runs on every build, solver or not.

The predicate is "no recognised full-authority origin", which is WIDER than "restricted", so this fires on programs containing no `.restrict` at all. The result of ANY `slot_take`, full or restricted, fails it — the gate does not track a slot's contents across functions — so taking a capability out of an aliasable slot and putting the very same capability straight back is C013, as are a refill cycle (take, draw a unit, put the budget back), moving a capability from one state slot to another, and relaying a full capability out of one slot into another slot that aliases. The same take-and-put-back through a CONFINED `slot_new` local compiles, because there the variable-keyed authority meet is exact. See `docs/RESIDUAL_RISKS.md` SR-020 for the measured accept/reject set.

### C014 — Cap-typed actor-state field assigned a capability without a recognised full-authority origin

Every read of a cap-typed actor-state field counts as FULL authority — in the slot escape gate (C013's actor-state-read origin), in the Z3 prover (a state-read capability variable gets the full mask) and in the Lean verifier — so the field may only be assigned a capability whose origin is one those checkers can trust: a non-closure parameter, `mint`, an actor-state read or a direct call result, directly or through `let`, `draw` or `split`. A `.restrict` result, a `slot_take` result, a closure-call or FFI result, or a field load may not be stored in state, in `init` or anywhere else. That includes a `restrict_deadline(..)` result, even one stored into a field already typed at the narrower deadline: the call lowers to the same restriction node as `.restrict`, so the gate cannot tell a deadline narrowing from an authority narrowing — an over-rejection, fail closed. Before this gate `init(f: Fuel) { fuel = f.restrict(burn); }` compiled and every handler then read `fuel` as full, so `use_full(fuel.draw(10))` handed a restricted capability to a full-authority sink (SR-021). Like C013 this check is structural and runs on every build, solver or not.

Assign the bare `init` parameter (`fuel = f;`, or a `draw`/`split` off it) and call `.restrict(...)` on the value read from the field at the point of use; keep a narrowed capability in a local, never in state. The idiomatic empty-`init` positional population (`init(f: Fuel) {}`) carries no store and is unaffected; a handler write to a cap field is already T123 (non-`mut`) or C011 (`mut`) in the type checker, and C014 covers that store too rather than relying on the order.

---

## FFI / foreign types (F)

_No F-codes are currently emitted. F001 (`Ptr<T>` outside extern context) is reserved but not wired — see the reservation in `crates/sigil-compiler/src/diagnostics/codes.rs`._

---

## Source-limit / forge gates (S)

### S001 — Source exceeds maximum byte size

Reduce the source size, split it into smaller modules, or invoke compilation through `compile_named_module` (no built-in size limit) instead of `compile_tool_with_limits`.

### S002 — Tool module missing `tool_main`, or `tool_main` is not the forge entry ABI

Export `pub fn tool_main(input_ptr: i64, input_len: i64) -> i64` (the inputs may be `i32`). Parameters after the two inputs must be capability types, each granted by the host with `sigil forge --grant-cap <Type>`; any other parameter, another return type, or fewer parameters is a signature the forge cannot call, and is refused instead of being called with made-up arguments. See `lang-ref.md` for the entry-point ABI.

### S003 — Source must not be empty

Provide source text — at minimum a `module <name>;` declaration.

### S004 — Too many modules in compilation unit

A single compilation accepts at most 256 modules. Split the workload across multiple compiles, or consolidate small modules.

### S005 — Source byte cap exceeded

Total source bytes across all modules must be at most 5 MB. Trim unused code, split into separate compilations, or factor large constants into out-of-band data.

### S006 — Function count cap exceeded

A single compilation accepts at most 10,000 functions across all modules. Split modules or factor common logic.

### S007 — Nesting depth cap exceeded (expression, block, or type)

An expression, block, or type nests deeper than the parser's recursion limit (128). Refactor deeply nested constructs into intermediate `let` bindings.

### S009 — Taint analysis work budget exceeded

The taint analysis of one function took more steps than its work budget, which the message states: deep loop nests, many branches over wide records or many-candidate pointers, or very long names multiply its work. Split the function, or move inner loops and branches into helper functions.

### S010 — Taint analysis compilation work budget exceeded

The taint analysis of one compilation took more steps than its work budget, which the message states: every function's walks and the analysis of the call graph count together, and no further function is analysed once it runs out. Split the program into separate compilations.

---

## Internal compiler errors (I)

### I001 — Internal compiler invariant violation

This is a compiler bug: an internal representation violated a required invariant, such as AST/resolved-module correspondence or AIR control-flow integrity. Please file an issue with a minimal reproducer.

---

## Generating this file

This document is hand-maintained today. The registry test
[`registry_is_well_formed`](../crates/sigil-compiler/src/diagnostics/registry.rs)
guarantees every entry in the in-memory table has a non-empty title and hint
and a well-formed code. A future task will add a `cargo xtask docs:errors` job
that regenerates this file from the registry directly.
