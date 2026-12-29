import StreamBudget.Review

namespace StreamBudget.Controls
open StreamLine
open StreamLine.Controls (bytes describeEvent)

def policy (style mode : Nat) : Policy :=
  ⟨7,11,if mode = 9 then none else some 7,some 11,if style = 2 then 4096 else 4⟩

def choices (style t : Nat) : Choice :=
  if style = 0 then {} else if style = 1 then ⟨t%4,t%2,t%3⟩ else ⟨4095,0,0⟩

open Event in
def proposal (style mode : Nat) (source : Bytes) : List Event :=
  let get := Op.read 7 4
  let put := Op.write 11 [13,10]
  let askRead := Examples.boot ++ [ask 1 get]
  let posted := askRead ++ [commit 1 get source]
  let askWrite := posted ++ [reply 1 true,ask 2 put]
  match mode with
  | 0 => session (policy style mode) (choices style) (2*source.length+4) source
  | 1 => askRead ++ [cancel,delay 1,commit 1 get source,reply 1 true]
  | 2 => posted ++ [cancel,reply 1 true]
  | 3 => posted ++ [reply 1 false]
  | 4 => askWrite ++ [commit 2 put [13],delay 2,reply 2 false]
  | 5 => askWrite ++ [cancel,commit 2 put [13],reply 2 true]
  | 6 => askRead
  | 7 => askRead ++ [reply 1 false]
  | 8 => askWrite
  | _ => []

def tag : Result → Nat
  | .normal (.stop .ok) => 0
  | .exhausted => 1
  | .normal (.stop .cancelled) => 2
  | .normal (.stop (.failed _)) => 3
  | .normal (.stop .denied) => 5
  | _ => 4

def describe (c : Call) :=
  [c.ticket,c.before,if c.sample.answer.isSome then 0 else 1,c.sample.paid] ++
    bytes c.chunk ++ bytes (c.sample.answer.getD [])

def row (id : Nat) (r : Receipt) :=
  let es := r.log.events
  let v := view es
  [id,tag r.result,r.log.left,requests es] ++ bytes v.received ++ bytes v.written ++
    [r.log.calls.length] ++ r.log.calls.flatMap describe ++ [es.length] ++ es.flatMap describeEvent

def mutate (i : Image) (p : Policy) (b : Nat) (r : Receipt) : IO Nat := do
  let es := r.log.events
  let some expected := review i .wasm p b es | throw (IO.userError "review")
  let ctx := bind i .wasm p b
  unless expected == Record.mk ctx r && check i .wasm p b es expected do
    throw (IO.userError "rejected original")
  let edits := [{ctx with layout := .early},{ctx with engine := .air},
    {ctx with policy.input := 8},{ctx with policy.output := 12},
    {ctx with policy.readGrant := some 8},{ctx with policy.writeGrant := none},
    {ctx with policy.capacity := 1},{ctx with budget := b+1}]
  for c in edits do
    if expected.subject == c then throw (IO.userError "changed context")
  let ys := (view es).written
  let done := tag r.result == 0
  unless accepts i .wasm p b es expected ys == done do throw (IO.userError "output")
  if accepts i .wasm p b es expected (ys ++ [10]) then throw (IO.userError "extra LF")
  let base := [{r with log.left := r.log.left + 1},{r with log.exhausted := !r.log.exhausted},
    {r with log.events := es ++ [.cancel]},
    {r with result := if r.result == .exhausted then .normal (.stop .ok) else .exhausted}]
  let mut count := base.length + edits.length + (if done then 1 else 2)
  for edit in base do
    if expected.report == edit then throw (IO.userError "changed receipt")
  for c in r.log.calls, j in List.range r.log.calls.length do
    let z := c.sample
    let alt := [{c with before := c.before+1},{c with ticket := c.ticket+1},
      {c with chunk := 0::c.chunk},{c with sample.paid := z.paid+1},
      {c with sample.remaining := z.remaining+1},{c with sample.attempts := z.attempts+1},
      {c with sample.answer := some (10::z.answer.getD [])}]
    for x in alt do
      if expected.report == {r with log.calls := r.log.calls.set j x} then
        throw (IO.userError "changed guest observation")
    count := count + alt.length
  if r.log.exhausted then
    if verify i .wasm p b (es ++ [.cancel]) {r with log.events := es ++ [.cancel]} then
      throw (IO.userError "continued after exhaustion")
    count := count+1
  return count

open Examples Event in
def invalid : IO Nat := do
  let p := Examples.policy
  let i := Evidence.line
  let bad := [get ++ [ask 2 (.write 11 [13])],first ++ [ask 3 (.close 7)],
    boot ++ turn {} 1 (.read 7 4) [65] ++ turn {} 2 (.write 11 [65]) [65] ++ [ask 3 (.close 7)],
    first ++ [reply 2 true],get ++ [ask 2 send,cancel,ask 3 (.read 7 4)],
    get ++ [ask 2 send,commit 2 send [10]],get ++ [ask 2 (.write 7 [13,10])],
    get ++ [ask 2 send,commit 2 send []],get ++ [ask 2 send,reply 2 true],
    get ++ [commit 2 send [13]],full ++ [ask 6 (.read 7 4)]]
  for es in bad do
    if (review i .air p 64 es).isSome then throw (IO.userError "invalid protocol")
  for img in [Evidence.mutant .normal,Evidence.mutant .early] do
    if (review img .wasm p 64 full).isSome then throw (IO.userError "invalid image")
  for q in [{p with readGrant := none},{p with writeGrant := some 7},
      {p with output := 7,writeGrant := some 7},{p with capacity := 0}] do
    if (review i .air q 64 boot).isSome then throw (IO.userError "invalid grants")
  if (review i .air p (2^64) []).isSome then throw (IO.userError "oversized budget")
  let some r := review i .air p 64 full | throw (IO.userError "missing success")
  if accepts i .air p 64 full r [13] then throw (IO.userError "missing LF")
  if check i .air p 64 first r then throw (IO.userError "stale history")
  return bad.length+9

def histories : IO Unit := do
  let mut index := 0
  let mut changes := 0
  let mut callsMade := 0
  let mut cuts := 0
  for line in ← IO.FS.lines "plans.tsv" do
    let style::mode::b::data := (line.splitOn "\t").map String.toNat!
      | throw (IO.userError "plan")
    let xs := data.map Nat.toUInt8
    let p := policy style mode
    let es := proposal style mode xs
    let some actual := inspect Evidence.line .wasm p b es | throw (IO.userError "proposal")
    for img in [Evidence.line,Evidence.advance] do
      for engine in [Engine.air,Engine.wasm] do
        unless inspect img engine p b es == some actual do throw (IO.userError "layouts")
    unless actual.log == ledger b (cut b es) && paid actual.log.calls + actual.log.left == b do
      throw (IO.userError "balance")
    if xs.length ≤ 10 then
      changes := changes + (← mutate Evidence.line p b actual)
      if index % 13 == 0 || mode != 0 then
        for k in List.range (actual.log.events.length+1) do
          let pre := actual.log.events.take k
          let some observed := inspect Evidence.advance .air p b pre | throw (IO.userError "cut")
          unless observed.log == ledger b pre do throw (IO.userError "prefix ledger")
          cuts := cuts + 1
    callsMade := callsMade + actual.log.calls.length
    IO.println (row index actual)
    index := index+1
  IO.println [index,callsMade,changes,cuts,← invalid]

end StreamBudget.Controls
