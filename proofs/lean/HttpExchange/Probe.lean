import HttpExchange.Prefix

namespace HttpExchange.Probe
open HttpHost HttpWatch
open HttpHost.Controls (target)
open HttpWatch.Probe (emit)

def relative : Url := {HttpHost.Controls.initial with absolute := "http://api.invalid:808/relative?q=1"}
def port : Url := {target with absolute := "https://next.invalid:8443/"}
def localFile : Url := ⟨"file:///fixture","file",none⟩

def parse (s : String) : Option Url :=
  if s = "http://api.invalid:808" ∨ s = HttpHost.Controls.initial.absolute then some HttpHost.Controls.initial
  else if s = target.absolute ∨ s = "HTTPS://NEXT.INVALID:443" then some target
  else if s = port.absolute then some port
  else if s = relative.absolute then some relative
  else if s = localFile.absolute then some localFile else none

def parser : Parser := ⟨parse,fun base text =>
  if text = "/relative?q=1" ∧ (base = HttpHost.Controls.initial.absolute ∨ base = relative.absolute)
  then some relative else parse text⟩

def grants (flag : Nat) : Grants :=
  let both := [Method.get,.post]
  let first := if flag = 11 then [] else [("api.invalid",both)]
  first ++ match flag with
  | 1 => [("next.invalid",[.get])]
  | 2 => [("next.invalid",[.post])]
  | 3 => []
  | 8 => [("*.next.invalid",both)]
  | 9 => [("next.invalid",[]),("else.invalid",both)]
  | 18 => [("*",both)]
  | 19 => [("*.invalid",both)]
  | _ => [("next.invalid",both)]

def location (flag i : Nat) : Option String :=
  match flag with
  | 4 | 12 => none
  | 5 => some "http://["
  | 6 => some localFile.absolute
  | 7 => some "/relative?q=1"
  | 13 => some "HTTPS://NEXT.INVALID:443"
  | 15 => some HttpHost.Controls.initial.absolute
  | 16 => some port.absolute
  | 17 => some (if i % 2 = 1 then HttpHost.Controls.initial.absolute else target.absolute)
  | _ => some target.absolute

def peer (status limit flag : Nat) : Peer := fun i _ =>
  if i < limit then .response status (location flag i) ⟨[],.eof⟩
  else if flag = 10 then .failed
  else if flag = 20 then .pending
  else .response (if flag = 14 then 418 else 200) none ⟨[0,255,1],.eof⟩

def payload (kind : Nat) : KeyValue.Bytes := if kind = 0 ∨ kind = 3 then [] else [255,0]
def fields (kind : Nat) : Fields :=
  if kind ≥ 2 then [("x","dummy"),("y","fixture")] else []

def describe (q : Request) : Int :=
  let dest := if q.url = HttpHost.Controls.initial then 1 else if q.url = target then 2
    else if q.url = relative then 3 else if q.url = port then 4 else -99
  let m := if q.method = .get ∧ q.body = [] then 0
           else if q.method = .post ∧ q.body = [255,0] then 1 else -99
  100*dest + 10*m + (if q.fields = [] then 0 else if q.fields = fields 2 then 1 else -99)

def fmt : Format := fun i q => [UInt8.ofNat i,0,255] ++ q.body

def exampleRow (kind status limit flag : Nat) : Option (List Int × List Nat) := do
  let h : List Int := [↑kind,↑status,↑limit,↑flag]
  let m := if kind = 0 ∨ kind = 3 then Method.get else .post
  let g := grants flag
  match validate g m (-400) (-400) (parser.parse "http://api.invalid:808") with
  | .deny e => return (h ++ [e,0],[])
  | .pass url =>
    let q := Request.mk url m (payload kind) (fields kind)
    let j : Job := ⟨parser,g,peer status limit flag,q,false⟩
    let s ← scan j fmt {} (full j fmt 0 (j.actions.map beforeReturn))
    let w := j.work
    guard (s.requests = w.requests ∧ s.live = none)
    let done ← w.done
    let code ← match done with
      | .pass bs => if bs = [0,255,1] then some (200 : Int) else none
      | .deny e => some e
    let beats := if w.read.isSome then w.beats - 1 else w.beats
    return (h ++ [code,↑beats] ++ s.requests.map describe, Listing.path j s)

def test (kind status limit flag : Nat) : IO Unit := do
  let some (row,vs) := exampleRow kind status limit flag | throw (IO.userError "probe")
  emit row
  emit (vs.map Int.ofNat)

def controls : IO Unit := do
  for m in [0,1,2] do
    for s in List.range 100 do
      for f in List.range 4 do test m (300+s) 1 f
    for s in [300,301,302,303,307,308,399] do
      for n in [0,1,2,5,6] do
        for f in List.range 16 do test m s n (f+4)
  -- The public GET guest always passes an empty field list.
  test 3 307 0 0
  test 3 307 1 0

end HttpExchange.Probe
