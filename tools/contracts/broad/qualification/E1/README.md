# E1 · Canonical run-length encoding

The [original packet](../E1.json) specifies sequences of at most 512 bytes.
Both implementations use the same [reference](rle.contract.json). A pair
occupies three bytes, the low and high bytes of the unsigned 16-bit count
followed by the value. Every nonempty call reserves three bytes per input
byte. Empty input returns the empty slice without allocating or charging.

[Machine](machine.source) remembers the current byte and pending count.
[Scan](scan.source) compares adjacent bytes and remembers the first index of
the pending run. Both call the imported `runs::emit` at a change and after
the final loop test. The proof relates those distinct local layouts to the
same position, pending length and output cursor. The invariant bounds the
number of emitted bytes by three times the number of processed bytes outside
the pending run. For n bytes and r runs the cooperative budget is n + r.

[Reference.lean.in](Reference.lean.in) proves that all lengths are positive,
bounded by 512 and represented by two bytes. Adjacent pairs differ in value.
Reading the entire wire representation reproduces the original input. A
separate induction uses the exact generated `Broad.Branch` constructors for
each source and builds a `Broad.Run` witness for every input, including
the packed result, output length and price. It proves both the funded result
and the insufficient-budget condition. The all-input roots also include
`Broad.Linked`, `Broad.Valid` and `Broad.Accurate`. These are modeled path
claims. The ordered byte-write conditions remain in the generated
`Broad.subject` proof. The connection from actual guest memory to the list
interpretation still relies on the documented trusted extraction and review.

The [wrong variant](wrong.source) merges separated runs. On input 1,2,1
it emits (2,1),(1,2). The [boundary variant](boundary.source) changes only
the imported high byte of the count. A 256-byte run becomes a zero-length
pair. The caller after `module tool;` stays byte-for-byte identical. Its
review fails, a fresh binding cannot reuse the old evidence and both fresh
negative proposals leave path obligations unproved. Separate ordinary
executions demonstrate the wrong outputs. The runtime sweep includes 48
inputs per correct source, zeroes, repeated values, lengths 255 through 257,
511 and 512 and alternating or maximal-length output. It tests each
nonzero price with one unit too little as well.

Both initial guest proof attempts passed on the frozen checker. The scan
statement was 42,686 bytes and the state-machine statement 49,567 bytes.
Local CLI calls took 2.806 and 3.169 seconds. Their first successes were
about 49 and 53 seconds after opening. Authoring and checking the extra Lean
lemmas took additional iterations to resolve induction, arithmetic and
elaboration errors. No checker or trusted API changes were made.
