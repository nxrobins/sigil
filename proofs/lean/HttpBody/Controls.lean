import HttpBody.Probe

namespace HttpBody.Controls
open HttpHost HttpWatch HttpExchange
open HttpHost.Controls (input tag policy resource target)
open HttpWatch.Probe (admission emit)
open HttpExchange.Probe (parser fmt)
open KeyValue (Bytes)

def reply (kind : Nat) : Read :=
  ⟨if kind = 1 then [] else [255,0,1],
    match kind with | 2 | 3 => .failed | 4 => .pending | _ => .eof⟩

def tail (kind : Nat) : List Tick :=
  (if kind = 1 then [] else [Tick.pull (.data 4 [0,1])]) ++
  match kind with
  | 2 => [.pull (.fault 2)]
  | 3 => [.pull .bufferError]
  | 4 => []
  | _ => [.pull (.zero 1)]

def wrap (e : Event) := Tick.outer (.signal e)

def history (j : Job) (hops kind mode : Nat) : List Tick :=
  let before := j.actions.take (2*hops+1)
  let begin := (full j fmt 0 (before.map beforeReturn)).map Tick.outer
  let part := if kind = 1 then Tick.pull (.interrupted 4) else Tick.pull (.data 3 [255])
  let first := begin ++ [part,wrap (.caller .dropTx)] ++
    (List.replicate hops Message.hop).map (wrap ∘ caller)
  let close := wrap (.caller .dropRx)
  let expire := wrap (.caller .expire)
  let report := fun live =>
    match finish (reply kind) with
    | none => [wrap (beforeReturn .dropGuard),wrap (beforeReturn .dropSender)]
    | some answer => [wrap (.worker (.post (.done answer)) (some live))]
  let take := match finish (reply kind) with
    | none => wrap (.caller .disconnect)
    | some a => wrap (caller (.done a))
  match mode with
  | 1 => first ++ [expire,close] ++ tail kind ++ report false
  | 2 => first ++ [expire] ++ tail kind ++ report true ++ [close]
  | 3 => first ++ [expire,close]
  | 5 => []
  | _ => first ++ tail kind ++ report true ++ [take,close]

def scenario (b : HttpBody.Package) (k : Kind) (redirects kind mode : Nat) : Option (List Int) := do
  let data := input k 0
  let i : KeyValue.Input := ⟨data ++ [0,0,0],data.length,true⟩
  let c := call k i 0 (Int32.ofNat data.length)
  let v : Peer := fun n _ => if n < redirects then
      .response 307 (some target.absolute) ⟨[9],.eof⟩ else .response 200 none (reply kind)
  let g := policy 0
  let r := resource (if mode = 4 then 30 else 0)
  let a := admission 0 (mode != 5)
  let abort := kind == 4
  let .pass q := prepare parser g c | none
  let j := subject parser g v q abort
  let xs := history j (redirects+1) kind mode
  let outer := xs.filterMap project
  let e ← resolve a j (outer.filterMap erase)
  let t ← scan j fmt {} outer
  let cursor ← trace xs
  let vs := HttpWatch.Listing.blocks e.mode
  let ws := HttpExchange.Listing.path j t
  let rs := blocks cursor
  let test := verify b parser g c v r a abort fmt
  let ans ← test xs vs ws rs
  guard (ans.2 = (serve parser g c v (a.schedule ans.1) r).visible ∧
    received xs = cursor.bytes ∧ HttpWatch.Controls.policyChecks ans)
  guard ((test xs vs.dropLast ws rs).isNone ∧ (test xs vs (ws ++ [105]) rs).isNone)
  guard ((test xs vs ws (rs ++ [24])).isNone ∧ (test (.pull (.zero 1) :: xs) vs ws rs).isNone)
  if mode ≠ 5 then
    guard ((test xs vs ws rs.dropLast).isNone)
    if mode ≠ 3 then
      guard ((test (xs ++ [.pull (.interrupted 1)]) vs ws rs).isNone)
      guard ((test (xs.filter fun x => match x with | .pull _ => false | _ => true) vs ws rs).isNone)
  if 0 ≤ ans.2.code then guard (returned ans.2 = received xs ∧ diagnostic ans.2 = none)
  return [tag k,↑redirects,↑kind,↑mode,↑t.requests.length,↑ans.1,ans.2.code,
    ↑ans.2.after.bump,↑rs.length,↑cursor.bytes.length] ++ cursor.bytes.map (fun x => Int.ofNat x.toNat)

def refusals : Option Nat := do
  let b : Read := ⟨[1,2],.eof⟩
  let intro : Op := .start b
  let part := Op.input (.data 2 [1,2])
  let zero := Op.input (.zero 1)
  let post := Op.post (.pass [1,2])
  let good := [intro,part,zero,post]
  guard (HttpBody.check 2 .idle good = some (.closed b))
  let cases := [[part],[zero],[intro,intro],[intro,zero],[intro,part,post],
    [intro,part,.input .exhausted],[intro,.input (.data 3 [2,1])],
    [intro,.input (.data 0 [1])],[intro,.input (.data 1 [1,2])],
    [intro,.input (.data 4 [1])],[intro,.input (.data 2 [])],
    [intro,.input (.interrupted 0)],[intro,.input (.interrupted 4)],
    [intro,part,.input (.zero 0)],[intro,part,.input (.zero 2)],
    [intro,part,.input (.fault 1)],[intro,part,.input .bufferError],
    [intro,part,.release],[intro,part,zero,.post (.deny (-502))],
    [intro,part,zero,.post (.pass [1])],good ++ [part],good ++ [zero],
    [.start ⟨[1,2,3,4],.failed⟩],[intro,part,.input (.data 1 [3])]]
  guard (cases.all fun xs => (HttpBody.check 2 .idle xs).isNone)
  let full := [Op.start ⟨[1,2,3],.eof⟩, .input (.data 3 [1,2,3])]
  guard ((HttpBody.check 2 .idle (full ++ [.input .exhausted,.post (.deny (-413))])).isSome)
  let bad := [Pull.interrupted 1,.zero 1,.fault 1,.data 1 [4],.zero 0]
  guard (bad.all fun p => (HttpBody.check 2 .idle (full ++ [.input p])).isNone)
  return cases.length + bad.length

def controls (b : HttpBody.Package) : IO Unit := do
  HttpBody.Probe.runCases
  for k in [Kind.get,.post,.hdrs,.secret] do
    for n in (if k = .get ∨ k = .post then [0,1,5] else [0]) do
      for kind in List.range 5 do
        for mode in List.range 6 do
          let some row := scenario b k n kind mode
            | throw (IO.userError s!"failed {tag k} {n} {kind} {mode}")
          emit row
  let some count := refusals | throw (IO.userError "refusal check")
  let mut edits := 0
  for row in b.reader, i in List.range b.reader.length do
    for alt in [row ++ [1],if row = [] then [0] else []] do
      if HttpBody.linked {b with reader := b.reader.set i alt} then throw (IO.userError "graph")
      edits := edits+1
  if HttpBody.linked {b with parent := {b.parent with fetch := []}} ||
      HttpBody.linked {b with cap := b.cap+1} || HttpBody.linked {b with cap := b.cap-1} then
    throw (IO.userError "binding")
  emit [↑count,↑edits,3]

end HttpBody.Controls
