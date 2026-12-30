import ExpressionInterpreter.Joint
import Expressions.Controls

namespace ExpressionInterpreter
open Expressions Expressions.Air
open BufferCore (State World Heap Event Regs Phase start assign finish Legal Protected Exit word base)
open ExpressionCompiler (region region_append region_preserve region_write extract live
  finishWord value lt ge plus previous less equal collect collected_literal fromRight
  shr BadHead classify broken step_drop next_token no_fault denied_heap replayHeap)

set_option maxRecDepth 8192
set_option maxHeartbeats 2500000

namespace Checks

def encodeInput (bs : Bytes) := (bs.map UInt8.ofBitVec).toArray

def checkedRun (bs : Bytes) (cost : Nat) (valid : Bool) : IO Unit := do
  let xs := encodeInput bs
  let n := cutoff xs
  Tests.require (bytes xs == bs && fee bs == cost && cost > 0) "incorrect input or cost"
  let raw := interpret bs
  Tests.require (if valid then raw != bad && validatesPair bs (compile bs) else raw == bad) "wrong answer"
  let paid := trace .interpreter xs cost n
  Tests.require (readBack paid == some raw && paid.world.fuel == 0) "exact charge"
  for b in [0,cost-1,cost+1] do
    let run := trace .interpreter xs b n
    let early := runAt reader true n (start xs b)
    Tests.require (early.phase == run.phase && early.world.log == run.world.log &&
      early.world.fuel == run.world.fuel) "schedule"
    if b < cost then
      let paidPrefix := BufferCore.strip (cost-b) paid.world.log
      Tests.require (run.phase == .refused && run.world.fuel == 0 &&
        (readBack run).isNone && run.world.log == .refused :: paidPrefix &&
        BufferCore.spent paidPrefix == b) "refusal prefix"
      let restored := replayHeap xs paidPrefix
      Tests.require (restored.top == run.world.heap.top && restored.floor == run.world.heap.floor)
        "allocation changed"
      for p in [ptr xs:restored.top] do
        Tests.require (restored.cells p == run.world.heap.cells p) "write mismatch"
    else
      Tests.require (readBack run == some raw && run.world.fuel == b-cost &&
        run.world.log == paid.world.log) "surplus"

def tests : IO Unit := do
  for t in casesToCheck do
    Tests.require (fee (bytes t.xs) == t.a) "previous fee"
    checkedRun (bytes t.xs) t.a ((parse (bytes t.xs)).isSome)
  let x := (Token.lit 0).bytes
  let y := (Token.lit (BitVec.ofNat 64 (2^63))).bytes
  for n in [:256] do
    let b := BitVec.ofNat 8 n
    checkedRun [b] 1 false
    checkedRun (x ++ [b]) (if n == 0 then 11 else if n < 3 then 40 else 20)
      (n == 1 || n == 2)
    let cost := if n == 0 then 21 else if n < 3 then 40 else if n > 8 then 39
                else if n == 5 || n == 6 then 59 else 77
    checkedRun (x ++ y ++ [b]) cost (n ≥ 3 && n ≤ 8)
  for n in [:8] do
    checkedRun (x ++ y ++ [3,0] ++ List.replicate n 255) 49 false
  IO.println "Checked 800 interpreter cases and 3200 budgets, including all tags at heights 0, 1 and 2."
  let valid := witness 4087 []
  let rejected := witness 4086 [9]
  Tests.require (valid.length == 4096 && fee valid == 77692 && interpret valid == line minimum)
    "valid maximum"
  Tests.require (rejected.length == 4096 && fee rejected == 77654 &&
    interpret rejected == bad) "malformed maximum"
  -- A leading addition underflows immediately. Both runs finish at
  -- the exact cost and answer, so only the domain guard can separate them.
  let edge := encodeInput (3 :: valid.drop 1)
  let over := encodeInput (3 :: valid)
  let overRun := trace .interpreter over 1 5
  Tests.require (edge.size == 4096 && confirms .interpreter edge 1 5 &&
    over.size == 4097 && overRun.world.fuel == 0 && readBack overRun == some bad &&
    spec .interpreter over == bad && !confirms .interpreter over 1 5) "domain guard"
  IO.println "Checked both cost maxima and the input limit."

end Checks

end ExpressionInterpreter
