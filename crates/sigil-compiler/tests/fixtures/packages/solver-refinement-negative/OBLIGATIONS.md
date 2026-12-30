# Solver refinement negative fixture

This test-only package is not a library candidate. Its literal `Index { value: 42 }` contradicts
the compiler-checked refinement `value > 100`.

- A solver-enabled package check must reject it with `T210` (Z3, cross-checked by the native
  decider).
- A solver-off package check must reject it with `T210` too (the native decider, since DBC-1b),
  before emitting Wasm, a package certificate, JSON certificate data, or an OK verdict; the
  structural compiler API refuses it the same way. `R817` still gates a solver-off certificate's
  unproved half, capability flow, on `run` and `forge`.
- Changing `42` to `101` is the deliberate accept-side mutation.
