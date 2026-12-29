import CompilationIdentity.Join

namespace CompilationIdentity
open Fallible
open LambdaSigil.Combined V9.OccurrenceDataflowInvocation V9.OccurrenceKernel

private def inspect (m : Semantic.SemanticProgram) (o : Order) (site : UInt32) : IO Unit := do
  let some f := Semantic.functionById? m (rootId o) | throw (IO.userError "missing entry")
  let pc := f.firstInstruction.toNat
  let start := Entry.startAt pc m
  let result := Semantic.runPrefix m 6 start
  let [event] := result.events.filter (·.kind == .output) | throw (IO.userError "output count")
  unless pc == (if o == .libraryFirst then 32 else 30) &&
      Entry.finishes (rootId o) pc m 5 && event.site == site &&
      event.occurrence == .pub && (Semantic.releaseEvents result.events).isEmpty &&
      Semantic.runPrefix m 17 start == result do
    throw (IO.userError "wrong raw execution")

-- This IO test supplies no axioms. The generated proofs retain the
-- successful raw verification as an explicit, executable premise.
def exercise (key : String) (p : Policy) (r : Snapshot) : IO Unit := do
  let o := p.order
  let other := if o == .libraryFirst then Order.toolFirst else Order.libraryFirst
  let wire ← IO.FS.readBinFile (key ++ ".v9")
  let wasm ← IO.FS.readBinFile (key ++ ".wasm")
  let cert ← IO.FS.readBinFile (key ++ ".json")
  unless wire == p.wire.toByteArray && wasm == r.inner.toByteArray &&
      cert == p.certificate.toUTF8 && check p r r do
    throw (IO.userError s!"wrong subject {key}")
  let some program := V9.decode wire | throw (IO.userError "missing program")
  let some a := analyze? program | throw (IO.userError "missing analysis")
  inspect (Semantic.semanticProgramOf program.base) o (if o == .libraryFirst then 467 else 459)
  inspect (rawSemanticProgram program a) o (if o == .libraryFirst then 767 else 763)

  -- Mutate both copies so that failure cannot be attributed to freshness.
  let alternate := if o == .libraryFirst then "z.sigil" else "A.sigil"
  let changed := r.sources.map fun (name,text) =>
    (if name == label o then alternate else name,text)
  let edits := [
    {r with sources := changed}, {r with sources := r.sources.reverse},
    {r with solver := false}, {r with host := []}, {r with entry := entryIndex other},
    {r with compiler := ResultOrigin.compiler}, {r with certificate := ""},
    {r with outer := some []}, {r with inner := []}, {r with effects := ["Alloc","NetIO"]},
    {r with typed := []}, {r with desugared := []}, {r with stages := []},
    {r with owner := []}, {r with csir := wire.data.toList.reverse}]
  for bad in edits do
    if check p r bad || check p bad bad then throw (IO.userError "accepted substitution")
  if verify other p.host wire || verify o [] wire then throw (IO.userError "unbound raw check")

  -- Keep the guest and all typed projections fixed. The first flow now
  -- violates the raw verifier even with a newly selected wire.
  let damaged := wire.set! 13 3
  let s := {r with csir := damaged.data.toList}
  let q := {p with wire := damaged.data.toList}
  unless (V9.decode damaged).isSome && V9.OccurrenceKernel.verifyBytes damaged != 0 &&
      functionCheck q s && !verify o q.host damaged && !check q s s do
    throw (IO.userError "missing security refusal")
  IO.println s!"Joined {key} root {rootId o} export {r.entry} steps 6/6 substitutions {edits.length * 2}"

def original (key : String) (o : Order) (r : Snapshot) (p : Policy) : IO Unit := do
  let bytes ← IO.FS.readBinFile (key ++ ".old")
  let s := {r with csir := bytes.data.toList, stages := image o .actual,
                   inner := ResultWasm.encode o .actual}
  let q := {p with wire := s.csir}
  unless verify o p.host bytes && !functionCheck q s && !check q s s do
    throw (IO.userError "missing functional refusal")
  IO.println s!"Rejected {key} ordinary guest despite valid raw verification"

end CompilationIdentity
