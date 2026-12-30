import HttpHost.Origin

namespace HttpHost.Controls
open KeyValue (Bytes Input Resource)

def raw (s : String) := s.toUTF8.data.toList
def initial : Url := ⟨"http://api.invalid:808/","http",some "api.invalid"⟩
def target : Url := ⟨"https://next.invalid/","https",some "next.invalid"⟩

def parser (j : Nat) : Parser :=
  ⟨fun x => if x = "http://api.invalid:808" then some initial else none,
   fun _ _ => match j with
   | 2 => none
   | 3 => some ⟨"file:///fixture","file",none⟩
   | 4 => some {target with host := none}
   | _ => some target⟩

def policy (j : Nat) : Policy :=
  let first : Grants := if j = 8 then [] else [("api.invalid",[.get,.post])]
  let second : Grants := match j with
    | 5 => []
    | 6 => [("next.invalid",[.get])]
    | 7 => [("next.invalid",[.post])]
    | _ => [("next.invalid",[.get,.post])]
  let values := match j with
    | 9 => []
    | 10 => [("tag",[255])]
    | _ => [("tag",raw "test"),("tag",raw "other")]
  ⟨first ++ second,values⟩

def input (k : Kind) (j : Nat) : Bytes :=
  let header := match j with
    | 11 => " \r\n "
    | 12 => "bad"
    | 13 => "x:{{secret:tag"
    | _ => "x:{{secret:tag}}"
  raw "http://api.invalid:808" ++ (if k = .get then [] else [255,0]) ++
    (if k = .hdrs ∨ k = .secret then raw header else [])

def peer (status redirects j : Nat) : Peer := fun i _ =>
  if j = 14 then .pending else if j = 15 then .failed else
  .response (if i < redirects then status else 200)
    (if j = 1 then none else some (match j with
      | 2 => "http://["
      | 3 => "file:///fixture"
      | _ => target.absolute))
    ⟨[0,255,1],if j = 16 then .failed else if j = 17 then .pending else .eof⟩

def schedule (j : Nat) : Schedule :=
  ⟨if j = 18 then 64 else 63,j != 19,if 20 ≤ j ∧ j ≤ 27 then j-20 else 7⟩

def resource (j : Nat) : Resource :=
  ⟨16777216,j != 28,j != 29,j != 30⟩

def tag : Kind → Int
  | .get => 0 | .post => 1 | .hdrs => 2 | .secret => 3

def describe (q : Request) : List Int :=
  [if q.url = initial then 0 else if q.url = target then 1 else 2,
   if q.method = .get then 0 else 1,
   if q.body = [] then 0 else if q.body = [255,0] then 2 else -1,
   if q.fields = [] then 0 else if q.fields = [("x","test")] then 1
   else if q.fields = [("x","{{secret:tag}}")] then 2
   else if q.fields = [("x","{{secret:tag")] then 3 else -1]

def record (out : Receipt) : List Int :=
  let x := out.visible
  let data := if x.code < 0 then [] else returned x
  let rest := match out.work with
    | none => [-1,0,0]
    | some w => [↑w.beats,if w.read.isSome then 1 else 0,↑w.requests.length] ++
        w.requests.flatMap describe
  [x.code,↑x.after.bump,↑x.after.memory.length,↑data.length] ++
    data.map (fun b => Int.ofNat b.toNat) ++ rest

def checkCase (t : Suite) (k : Kind) (status redirects j : Nat) : IO Unit := do
  let xs := input k j
  let i : Input := ⟨xs ++ (if j = 28 then [] else [0,0,0]),xs.length,true⟩
  let some out := invoke (t.image k) k i 0 (Int32.ofNat xs.length) (parser j) (policy j)
    (peer status redirects j) (schedule j) (resource j) | throw (IO.userError "image")
  let row := [tag k,↑status,↑redirects,↑j] ++ record out
  IO.println ("[" ++ String.intercalate "," (row.map toString) ++ "]")

def observations (t : Suite) : IO Unit := do
  for k in [Kind.get,.post,.hdrs,.secret] do
    for status in List.range 100 do
      if ![1,7,99].contains status then
        for j in [0,1,5,6,7,11] do checkCase t k (300+status) 1 j
    for status in [100,200,299,301,307,399,400,404,429,500,599] do
      for hops in [1,5,6] do
        for j in List.range 31 do checkCase t k status hops j

end HttpHost.Controls
