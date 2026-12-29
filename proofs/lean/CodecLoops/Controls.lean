import CodecLoops.Evidence
import Codec.Controls

namespace Codec.Loops
open Air

set_option maxRecDepth 8192
set_option maxHeartbeats 2000000

namespace Checks

def require (ok : Bool) (label : String) : IO Unit :=
  unless ok do throw (IO.userError label)

-- Use remainder cases independently of the formulas in Trace.lean.
def lengths : IO Unit := do
  let mut n := 0
  for i in [:4097] do
    let q := i / 3
    let r := i - q*3
    let calls := 4*q + (if r = 0 then 0 else r+1)
    require (cost .block i == calls+q+1 && cost .stream i == calls+i+1) "debits"
    let tails := match r with
      | 0 => (5,4)
      | 1 => (4,9)
      | _ => (5,13)
    require (clock .block i == 3+q*2+tails.1 &&
      clock .stream i == 1+q*12+tails.2) "clock"
    n := n+1
  IO.println s!"Checked both cost and block formulas at {n} lengths."

def compare (t : Kind) (payload : Bytes) (budgets : List Nat) : IO Nat := do
  let xs := payload.toArray
  let p := entry t.tool
  let fee := cost t xs.size
  let elapsed := clock t xs.size
  let runWith := fun b k => fast (real t.tool) false p.meter k (begin xs b)
  let expected := format payload
  let log := history t xs
  let before := runWith fee (elapsed-1)
  require (before.phase == .live 9 && readResult before == none) "early exposure"
  let mut count := 0
  for b in budgets do
    let s := runWith b elapsed
    let u := fast (spec t.tool) true p elapsed (begin xs b)
    require (s.phase == u.phase && s.world == u.world) "metering"
    let trace := if fee ≤ b then log else .refused :: strip (fee-b) log
    require (s.world.log == trace && s.world.input == xs &&
      s.world.credit == b-fee && s.world.output == image (delta xs) trace) "prefix"
    if fee ≤ b then
      require (s.phase == .done (packed xs expected.length) &&
        readResult s == some expected && s.world.output == some (filled expected expected.length))
        "funded"
    else
      require (s.phase == .exhausted && readResult s == none) "unpaid"
      if b+1 == fee then
        require (s.world.output ==
          some (filled (expected.take (writtenShort xs.size)) expected.length)) "partial buffer"
    count := count+1
  return count

def tests : IO Unit := do
  lengths
  let mut n := 0
  for t in [Kind.block,.stream] do
    for i in [:10] do
      let xs := (List.range i).map (fun j => Fin.ofNat 256 (255+j*37))
      n := n + (← compare t xs (List.range (cost t i+2)))
    let fee := cost t 256
    n := n + (← compare t (List.finRange 256) [0,1,fee-1,fee,fee+1])
  IO.println s!"Matched {n} paired executions with exact histories and initialized bytes."

end Checks

end Codec.Loops
