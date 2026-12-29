import ExpressionCompiler.Evidence
import Expressions.Controls

namespace ExpressionCompiler
open Expressions Expressions.Air
open BufferCore (State World Heap Event Regs Phase start assign finish Legal Protected Exit word base)

set_option maxRecDepth 8192
set_option maxHeartbeats 2500000

namespace Checks

def encodeInput (bs : Bytes) := (bs.map UInt8.ofBitVec).toArray

def checkedRun (bs : Bytes) (cost : Nat) (valid : Bool) : IO Unit := do
  let xs := encodeInput bs
  let n := cutoff xs
  Tests.require (bytes xs == bs && fee bs == cost && cost > 0) "incorrect input or cost"
  let raw := compile bs
  Tests.require (if valid then validatesPair bs raw else raw == bad) "wrong answer"
  let paid := trace .compiler xs cost n
  Tests.require (readBack paid == some raw && paid.world.fuel == 0) "exact charge"
  for b in [0,cost-1,cost+1] do
    let run := trace .compiler xs b n
    let early := runAt writer true n (start xs b)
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
    Tests.require (fee (bytes t.xs) == t.b) "previous fee"
    checkedRun (bytes t.xs) t.b ((parse (bytes t.xs)).isSome)
  let x := (Token.lit 0).bytes
  let y := (Token.lit (BitVec.ofNat 64 (2^63))).bytes
  for n in [:256] do
    let b := BitVec.ofNat 8 n
    checkedRun [b] 1 false
    checkedRun (x ++ [b]) (if n == 1 || n == 2 then 22 else 21) (n == 1 || n == 2)
    checkedRun (x ++ y ++ [b]) (if n > 0 && n ≤ 8 then 42 else 41) (n ≥ 3 && n ≤ 8)
  for n in [:8] do
    checkedRun (x ++ y ++ [3,0] ++ List.replicate n 255) 42 false
  IO.println "Checked 800 input cases and 3200 budget cases, including all tags at heights 0, 1 and 2."
  let valid := (List.replicate 409 x).flatten ++ List.replicate 408 3 ++ List.replicate 7 1
  Tests.require (valid.length == 4096 && fee valid == 8596 && (parse valid).isSome)
    "valid maximum"
  Tests.require ((stack 455).length == 4096 && fee (stack 455) == 9102 &&
    compile (stack 455) == bad) "malformed maximum"
  -- A leading addition underflows immediately. Both runs finish at
  -- the exact cost and answer, so only the domain guard can separate them.
  let edge := encodeInput (3 :: valid.drop 1)
  let over := encodeInput (3 :: valid)
  let overRun := trace .compiler over 1 5
  Tests.require (edge.size == 4096 && confirms .compiler edge 1 5 &&
    over.size == 4097 && overRun.world.fuel == 0 && readBack overRun == some bad &&
    spec .compiler over == bad && !confirms .compiler over 1 5) "domain guard"
  IO.println "Checked both cost maxima and the input limit."

end Checks

end ExpressionCompiler
