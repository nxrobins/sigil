import ExpressionWasm.Joint
import Expressions.Controls

namespace ExpressionWasm
open Expressions.Air
open BufferCore (State World Heap Event Regs Phase put finish Legal Protected Exit word base
  invalid assign Bin Sections Ty Word Failed start)
open BufferWasm (Val Locals Stack Store Result memory locals initialLocals install kind value
  initial_locals initial_store local_read bit)

set_option maxRecDepth 16384
set_option maxHeartbeats 8000000

open Expressions (bound)
open ExpressionTyped (duration fee steps cap instanceAt terminal limit stabilized)

namespace Controls
open BufferWasm (expected Request)
open Expressions.Air.Tests (require)

-- Linear-time executable version of the block-sum definition.
def count (p : Program) (l : Layout) : Nat → State → Nat
  | 0,_ => 0
  | n+1,s => ticks p l s + count p l n (tick p false s)

theorem count_exact (t xs b n k) :
    time t xs b k + count (reference t).meter (layout t) n (trace t xs b k) =
      time t xs b (k+n) := by
  induction n generalizing k with
  | zero => rfl
  | succ n ih =>
    rw [count,←next_state,←Nat.add_assoc,←time,ih,Nat.add_right_comm k 1 n,Nat.add_assoc]

def changes (t : Guest) (c : ExpressionTyped.Capture) (raw : Functional.Wasm.Bytes) : IO Unit := do
  require (check t c raw && valid (body t) && verify (reference t).meter (layout t) (body t))
    "original module"
  let mut parsed := 0
  let mut typed := 0
  for (x,i) in raw.zipIdx do
    let edit := raw.set i (x ^^^ 1)
    match parse edit with
    | some m =>
      require (m != body t) "accepted module change"
      parsed := parsed+1
      if valid m then typed := typed+1
    | none => pure ()
  require ((parse (raw ++ [0])).isNone && (parse raw.dropLast).isNone) "framing"
  let q := expected
  let wrong : List Request := [
    {q with selection := []}, {q with outer := raw}, {q with field := "eval"},
    {q with field := "memory"}, {q with field := "BUMP_PTR"}, {q with custom := []},
    {q with hosts := q.hosts.reverse}, {q with hosts := q.hosts.dropLast}]
  for request in wrong do
    require ((launch t raw request #[] 1).isNone) "request"
  require ((launch t raw q (Array.replicate 4097 0) 1).isNone &&
           (launch t raw q (Array.replicate 4096 0) 0).isSome) "input size"
  IO.println s!"Rejected {raw.length} byte edits including {parsed} parsed and {typed} typed."

def trial (t : Guest) (xs : Array UInt8) (due : Nat) : IO Nat := do
  let mut previous := 0
  for b in [:due+2] do
    let k := duration t xs b
    let n := count (reference t).meter (layout t) k (start xs b)
    require (n ≤ offset t 0 + scale t * min due b && n ≤ maximum t &&
      (if b ≤ due then previous < n else previous == n)) "schedule"
    previous := n
    let v := run t xs b (n-1)
    require (match v with | .live .. => true | _ => false) "early halt"
    let w := step v
    let lastAir := trace t xs b k
    require (w.store.log == lastAir.world.log && w.store.credit == b-due &&
      w.store.bump == lastAir.world.heap.top && observe w == readBack lastAir) "terminal store"
    if b < due then
      require (match w with | .halt .exhausted _ => true | _ => false) "short"
    else
      require (observe w == some (spec t xs)) "output"
  return due+2

def tests (p q : ExpressionTyped.Capture) (u v : Functional.Wasm.Bytes) : IO Unit := do
  changes .interpreter p u
  changes .compiler q v
  require (!check .interpreter p v && !check .compiler q u &&
    !check .interpreter q u && !check .compiler p v) "swapped subjects"
  let mut total := 0
  for r in casesToCheck do
    total := total + (← trial .interpreter r.xs r.a)
    total := total + (← trial .compiler r.xs r.b)
  IO.println s!"Checked {total} first halts and preceding live steps against both guests."

end Controls

end ExpressionWasm
